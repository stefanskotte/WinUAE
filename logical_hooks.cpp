/*
 * Test hooks for the Logical diagnostic ROM test harness.
 * See include/logical_hooks.h for the environment variables.
 */

#include "sysconfig.h"
#include "sysdeps.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <string>
#include <vector>

#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <arpa/inet.h>

#include "options.h"
#include "events.h"
#include "custom.h"
#include "cia.h"
#include "memory.h"
#include "newcpu.h"
#include "logical_hooks.h"
#include "uae.h"
#include "inputdevice.h"
#include "inputdevice.h"

uae_u32 logical_chip_alias_mask = 0xffffffff;
bool logical_ciaa_ta_dead = false;
bool logical_cia_dead = false;
bool logical_paula_in = false;
int logical_chip_stuck_bit = -1;
bool logical_romport = false;

static int chip_stuck_val;
static bool beam_freeze, paula_dead;
static bool beam_latched[2];
static uae_u16 beam_value[2];
static FILE *led_log, *ttl_log, *ttl_timing, *pwrled_log;

/* ---- frame base: every frame the hooks read or write counts from the reset ----
 *
 * Frame numbers in LOGICAL_TTL_IN / LOGICAL_PAULA_IN schedules, in the TTL
 * timing log, the LED log and the stderr diagnostics are VBlank frames since
 * the run's first hard reset (frame 0 starts there, beam at line 0).
 *
 * The hooks keep their own counter instead of reading vsync_counter, because
 * WinUAE zeroes vsync_counter in every custom_reset(), and that includes the
 * 68k RESET instruction (cpureset() -> custom_reset_cpu(false, false) in
 * cycle-exact mode), which resets peripherals only: it must not move a key
 * schedule. So:
 *  - the first hard reset of the run anchors frame 0;
 *  - a soft reset (RESET instruction) never re-anchors;
 *  - a later hard reset (only a user/GUI reset can cause one; no test does)
 *    does not re-anchor either: a run is one timeline, so schedules and logs
 *    stay monotonic and the tests' ttl_until() cuts stay valid. A later hard
 *    reset rewinds WinUAE's cycle counter, so a character or burst in flight
 *    at that moment is dropped (see logical_reset()).
 * Every reset is reported on stderr with the frame and line it happened at.
 *
 * The CPU itself starts 0-32767 colour clocks after a hard reset (WinUAE's
 * "random delay before CPU starts", newcpu.cpp), from uaerand(): seeded from
 * the wall clock unless the config sets rndseed. That delay, not the reset
 * frame, is what made identical runs differ; test/a1200.uae fixes rndseed.
 * The delay is reported on stderr too (logical_cpu_start()). */
static uae_u32 lh_frames;		/* VBlank frames since the anchor */
static bool lh_anchored;

static inline unsigned lh_frame(void)
{
	return lh_frames;
}

/* ---- TTL decoder: 9600 8N1 on CIA-B PA0, timestamps in CPU clocks ---- */

/* A1200: 68EC020 clock = 4 x colour clock; get_cycles() counts CYCLE_UNIT per
 * colour clock. */
#define TTL_BAUD 9600.0
static double ttl_cpu_hz;	/* CPU clocks per second */
static double ttl_bit;		/* CPU clocks per bit */
static int ttl_level = 1;	/* current line level (input = pulled-up idle) */
static bool ttl_in_frame;
static double ttl_t0;		/* start-bit falling edge */
static int ttl_nsamp;
static int ttl_bits[10];	/* start, d0..d7, stop (mid-bit samples) */
static std::vector<double> ttl_edges;
static bool ttl_decode;		/* LOGICAL_TTL_LOG or LOGICAL_TTL_TCP */
static void tcp_out(uae_u8 b);

static double cpu_now(void)
{
	return (double)get_cycles() * 4.0 / CYCLE_UNIT;
}

static void ttl_finish(void)
{
	int byte = 0;
	for (int i = 0; i < 8; i++)
		byte |= ttl_bits[1 + i] << i;
	int framing_ok = ttl_bits[0] == 0 && ttl_bits[9] == 1;
	double lo = 0, hi = 0;
	bool any = false;
	for (size_t i = 1; i < ttl_edges.size(); i++) {
		double d = ttl_edges[i] - ttl_edges[i - 1];
		int n = (int)(d / ttl_bit + 0.5);
		if (n < 1)
			n = 1;
		double us = d / n / ttl_cpu_hz * 1e6;
		if (!any || us < lo)
			lo = us;
		if (!any || us > hi)
			hi = us;
		any = true;
	}
	tcp_out((uae_u8)byte);
	if (!ttl_log) {
		ttl_in_frame = false;
		ttl_edges.clear();
		return;
	}
	fputc(byte, ttl_log);
	fflush(ttl_log);
	if (ttl_timing) {
		fprintf(ttl_timing, "%.2f %.2f framing_ok=%d frame=%u\n", lo, hi, framing_ok,
			lh_frame());
		fflush(ttl_timing);
	}
	ttl_in_frame = false;
	ttl_edges.clear();
}

/* Take every mid-bit sample that falls before time t (line held at ttl_level). */
static void ttl_advance(double t)
{
	while (ttl_in_frame) {
		double s = ttl_t0 + (ttl_nsamp + 0.5) * ttl_bit;
		if (s >= t)
			break;
		ttl_bits[ttl_nsamp++] = ttl_level;
		if (ttl_nsamp == 10)
			ttl_finish();
	}
}

void logical_ciab_pa_write(uae_u8 pra, uae_u8 dra)
{
	if (!ttl_decode)
		return;
	int level = (dra & 1) ? (pra & 1) : 1;
	if (level == ttl_level)
		return;
	double t = cpu_now();
	ttl_advance(t);
	ttl_level = level;
	if (ttl_in_frame) {
		ttl_edges.push_back(t);
	} else if (level == 0) {
		ttl_in_frame = true;
		ttl_t0 = t;
		ttl_nsamp = 0;
		ttl_edges.clear();
		ttl_edges.push_back(t);
	}
}

static void tcp_poll(void);

static bool hooks_active(void);
static void rx_drop_in_flight(void);

void logical_reset(bool hardreset)
{
#ifdef WIFIROM_MODEL
	if (logical_wifirom)
		kickmem_bank.baseaddr_direct_r = NULL;
#endif
	unsigned f = lh_frame();
	int line = vpos;
	if (hardreset && !lh_anchored) {
		lh_anchored = true;
		lh_frames = 0;
		if (hooks_active())
			fprintf(stderr, "logical_hooks: hard reset at emulator frame %u line %d: frame 0 from here\n",
				f, line);
		return;
	}
	if (hooks_active())
		fprintf(stderr, "logical_hooks: %s reset at frame %u line %d (frame base kept)\n",
			hardreset ? "hard" : "soft (RESET instruction)", f, line);
	if (hardreset)
		rx_drop_in_flight();
}

void logical_cpu_start(int delay_cck)
{
	if (hooks_active())
		fprintf(stderr, "logical_hooks: CPU starts %d colour clocks after the reset (frame %u line %d)\n",
			delay_cck, lh_frame(), vpos);
}

/* ---- LOGICAL_INPUT: scheduled keyboard and mouse input ----
 * "F:lmb,F:kXX,..." (frames from the reset, as everywhere): lmb holds the left
 * mouse button (CIA-A PRA bit 6 low) for 5 frames; kXX presses the raw Amiga
 * key $XX and releases it 3 frames later. For programs without a console
 * (Logica 2.0 from the floppy). */
struct in_event { unsigned frame; int key; };	/* key -1 = left mouse button */
static std::vector<in_event> in_events;
bool logical_lmb;
static unsigned lmb_until;

static void input_load(const char *s)
{
	while (*s) {
		unsigned f;
		char what[16];
		int n = 0;
		if (sscanf(s, "%u:%15[^,]%n", &f, what, &n) < 2)
			break;
		if (!strcmp(what, "lmb"))
			in_events.push_back({ f, -1 });
		else if (what[0] == 'k')
			in_events.push_back({ f, (int)strtol(what + 1, NULL, 16) });
		s += n;
		if (*s == ',')
			s++;
	}
	fprintf(stderr, "logical_hooks: LOGICAL_INPUT: %zu events\n", in_events.size());
}

static void input_frame(unsigned f)
{
	if (logical_lmb && f >= lmb_until)
		logical_lmb = false;
	for (auto &e : in_events) {
		if (e.key == -1 && e.frame == f) {
			logical_lmb = true;
			lmb_until = f + 5;
		} else if (e.key >= 0 && e.frame == f) {
			inputdevice_do_keyboard(e.key, 1);
		} else if (e.key >= 0 && e.frame + 3 == f) {
			inputdevice_do_keyboard(e.key, 0);
		}
	}
}

#ifdef WIFIROM_MODEL
/* ---- wifirom adapter model ----
 *   WIFIROM_FLASH=<flash.bin>[,<flash2.bin>]  one adapter (16-bit), or a 32-bit pair (high, low)
 *   WIFIROM_SCRIPT="<frame> <action> [arg];..."  frames since start (50 per second on PAL):
 *     reset <ms>   hold the machine in reset for ms (CPU halted, then a keyboard reset), as
 *                  Ctrl+Amiga+Amiga held that long; 500 is a tap (the keyboard's minimum)
 *     crash        halt the CPU, as a double bus fault: no ROM reads until the next reset
 *     shot <path>  save the display as a PNG
 *     role <A|B>:<16|hi|lo>  write that adapter's role to its flash, as `swd.sh role` does over SWD
 *     restart <n|menu>  the link's RESTART: restart the running machine into image n, or into the banner
 *     chipreset    reset the chips only, as the main board pulling /RST does (the 68000 runs on)
 *     key <hex>    press the Amiga key with that raw code (e.g. 4e = right, 44 = Return), release 2 frames on
 * The model's clock is the frame count (20 ms a frame), monotonic across resets. */
bool logical_wifirom;
struct wf_event { unsigned frame; std::string action, arg; };
static std::vector<wf_event> wf_events;
static unsigned wf_frame, wf_release_at, wf_key_up_at;
static int wf_key = -1;
extern bool screenshot_save(int monid, const TCHAR *path);

static void wifirom_script(const char *s)
{
	std::string all(s);
	size_t p = 0;
	while (p < all.size()) {
		size_t e = all.find(';', p);
		std::string item = all.substr(p, e == std::string::npos ? std::string::npos : e - p);
		p = e == std::string::npos ? all.size() : e + 1;
		char act[32] = "", arg[512] = "";
		unsigned f;
		if (sscanf(item.c_str(), " %u %31s %511s", &f, act, arg) >= 2)
			wf_events.push_back({f, act, arg});
	}
}

static void wifirom_vsync(void)
{
	wf_frame++;
	wifirom_sim_frame((unsigned long long)wf_frame * 20000ULL);
	if (wf_release_at && wf_frame >= wf_release_at) {
		wf_release_at = 0;
		fprintf(stderr, "wifirom-script: frame %u: reset released\n", wf_frame);
		uae_reset(0, 1);
	}
	if (wf_key >= 0 && wf_frame >= wf_key_up_at) {
		inputdevice_do_keyboard(wf_key, 0);
		wf_key = -1;
	}
	for (const wf_event &ev : wf_events) {
		if (ev.frame != wf_frame)
			continue;
		fprintf(stderr, "wifirom-script: frame %u: %s %s\n", wf_frame, ev.action.c_str(), ev.arg.c_str());
		if (ev.action == "reset") {
			cpu_halt(CPU_HALT_DOUBLE_FAULT);	/* held in reset: no bus cycles */
			wf_release_at = wf_frame + (unsigned)(atoi(ev.arg.c_str()) + 19) / 20;
		} else if (ev.action == "crash") {
			cpu_halt(CPU_HALT_DOUBLE_FAULT);
		} else if (ev.action == "key") {
			wf_key = (int)strtol(ev.arg.c_str(), NULL, 16);
			wf_key_up_at = wf_frame + 2;
			inputdevice_do_keyboard(wf_key, 1);
		} else if (ev.action == "role") {
			int k = ev.arg[0] == 'B' ? 1 : 0;
			std::string r = ev.arg.substr(2);
			wifirom_sim_set_role(k, r == "hi" ? 1 : r == "lo" ? 2 : 0);
		} else if (ev.action == "restart") {	/* the link's RESTART: image n, or "menu" for the banner */
			int ok = wifirom_sim_restart(ev.arg == "menu" ? -1 : atoi(ev.arg.c_str()));
			if (!ok)
				fprintf(stderr, "wifirom-script: restart refused\n");
		} else if (ev.action == "chipreset") {	/* the main board pulling /RST: chips reset, the 68000 runs on */
			cpureset();
		} else if (ev.action == "shot") {
			screenshot_save(0, ev.arg.c_str());
		}
	}
}
#endif

void logical_vsync(void)
{
#ifdef WIFIROM_MODEL
	if (logical_wifirom)
		wifirom_vsync();
#endif
	lh_frames++;
	if (!in_events.empty())
		input_frame(lh_frame());
	/* flush a final character whose stop bit has no following edge */
	if (ttl_decode && ttl_in_frame)
		ttl_advance(cpu_now());
	tcp_poll();
}

/* ---- TTL encoder: LOGICAL_TTL_IN drives POUT (CIA-B PA1) + ACK (FLAG) ---- */

struct rx_burst {
	unsigned frame;
	int line;
	int hold;			/* -1: bytes; 0: line held low from here; 1: released */
	std::vector<uae_u8> bytes;
};
static std::vector<rx_burst> rx_bursts;
static size_t rx_next;			/* next burst to start */
static bool rx_enabled, rx_stuck_low;
static int rx_level = 1;		/* line level after the last processed bit boundary */
static bool rx_active;
static double rx_t0;			/* start of the current burst (CPU clocks) */
static std::vector<int> rx_bits;	/* bit levels of the current burst */
static size_t rx_pos;			/* next bit boundary to process */
static int rx_held = -1;		/* 0: the line is held low (LOW line), -1: free */

static void rx_begin(size_t i, double t0)
{
	if (rx_bursts[i].hold >= 0) {
		/* LOW / HIGH: hold the line low from now on, or release it */
		if (rx_bursts[i].hold == 0 && rx_held < 0 && rx_level)
			cia_parallelack();
		rx_held = rx_bursts[i].hold ? -1 : 0;
		if (rx_held < 0)
			rx_level = 1;
		else
			rx_level = 0;
		return;
	}
	rx_bits.clear();
	for (uae_u8 b : rx_bursts[i].bytes) {
		rx_bits.push_back(0);
		for (int k = 0; k < 8; k++)
			rx_bits.push_back((b >> k) & 1);
		rx_bits.push_back(1);
	}
	rx_t0 = t0;
	rx_pos = 0;
	rx_active = true;
}

/* Apply every bit boundary up to time t: FLAG on each falling edge. */
static void rx_process(double t)
{
	while (rx_active) {
		double tb = rx_t0 + rx_pos * ttl_bit;
		if (tb > t)
			break;
		int level = rx_pos < rx_bits.size() ? rx_bits[rx_pos] : 1;
		if (rx_held == 0)
			level = 0;	/* (bytes under a held-low line are lost) */
		if (rx_level && !level)
			cia_parallelack();
		rx_level = level;
		if (rx_pos++ < rx_bits.size())
			continue;
		rx_active = false;	/* burst done; a late next one follows on */
		while (!rx_active && rx_next < rx_bursts.size() &&
		       rx_bursts[rx_next].frame < lh_frame())
			rx_begin(rx_next++, tb);
	}
}

static int rx_line_level(void)
{
	if (rx_stuck_low)
		return 0;
	rx_process(cpu_now());
	if (rx_held == 0)
		return 0;
	if (!rx_active)
		return 1;
	double t = cpu_now();
	if (t < rx_t0)
		return 1;
	size_t i = (size_t)((t - rx_t0) / ttl_bit);
	return i < rx_bits.size() ? rx_bits[i] : 1;
}

uae_u8 logical_ciab_pa_read(uae_u8 v, uae_u8 dra)
{
	if (!rx_enabled || (dra & 2))
		return v;
	return (v & ~2) | (rx_line_level() << 1);
}

void logical_ciaa_icr_read(void)
{
	if (rx_enabled && !rx_stuck_low)
		rx_process(cpu_now());
}

static void pin_hsync(void);
static void tcp_read(void);

void logical_hsync(void)
{
	if (logical_paula_in)
		pin_hsync();
	tcp_read();
	if (!rx_enabled || rx_stuck_low)
		return;
	rx_process(cpu_now());
	if (!rx_active && rx_next < rx_bursts.size()) {
		const rx_burst &b = rx_bursts[rx_next];
		/* hsync runs before the frame count++ on the frame's first line, so
		 * frame F line L is reached when lh_frame() == F and vpos >= L */
		if (b.frame < lh_frame() || (b.frame == lh_frame() && vpos >= b.line))
			rx_begin(rx_next++, cpu_now());	/* a LOW/HIGH line: the next one */
	}
}

static bool load_bursts(const char *path, std::vector<rx_burst> &out, bool holds);

static void rx_load(const char *path)
{
	if (load_bursts(path, rx_bursts, true))
		rx_enabled = true;
}

static bool load_bursts(const char *path, std::vector<rx_burst> &out, bool holds)
{
	FILE *f = fopen(path, "r");
	if (!f) {
		fprintf(stderr, "logical_hooks: cannot open %s\n", path);
		return false;
	}
	char buf[4096];
	int n = 0;
	while (fgets(buf, sizeof buf, f)) {
		n++;
		char *c = strchr(buf, '#');
		if (c)
			*c = 0;
		char *p = buf;
		while (*p == ' ' || *p == '\t')
			p++;
		if (!*p || *p == '\n' || *p == '\r')
			continue;
		rx_burst b;
		b.hold = -1;
		char *e;
		b.frame = (unsigned)strtoul(p, &e, 10);
		b.line = 0;
		if (e == p) {
			fprintf(stderr, "logical_hooks: %s:%d: bad frame\n", path, n);
			continue;
		}
		p = e;
		if (*p == ':') {
			b.line = (int)strtol(p + 1, &e, 10);
			p = e;
		}
		while (*p == ' ' || *p == '\t')
			p++;
		if (holds && (!strncmp(p, "LOW", 3) || !strncmp(p, "HIGH", 4))) {
			b.hold = p[0] == 'L' ? 0 : 1;
			out.push_back(b);
			continue;
		}
		int hi = -1;
		for (; *p; p++) {
			int d;
			if (*p >= '0' && *p <= '9')
				d = *p - '0';
			else if (*p >= 'a' && *p <= 'f')
				d = *p - 'a' + 10;
			else if (*p >= 'A' && *p <= 'F')
				d = *p - 'A' + 10;
			else
				continue;
			if (hi < 0) {
				hi = d;
			} else {
				b.bytes.push_back((uae_u8)(hi * 16 + d));
				hi = -1;
			}
		}
		if (!b.bytes.empty())
			out.push_back(b);
	}
	fclose(f);
	return true;
}

/* ---- Paula RXD encoder: LOGICAL_PAULA_IN ---- */

static std::vector<rx_burst> pin_bursts;
static size_t pin_next;			/* next burst to start */
static size_t pin_cur;			/* the burst being received */
static bool pin_active;
static double pin_t0;			/* start of the current burst (CPU clocks) */
static size_t pin_pos;			/* next byte of the current burst */
static uae_u16 pin_data = 0x0100;	/* receive buffer (stop bit in bit 8) */
static bool pin_ovrun;
static unsigned pin_overruns;

extern uae_u16 serper;			/* od-unix/serial.cpp: the last SERPER write */
static bool loop_on;			/* LOGICAL_PAULA_LOOPBACK */
static unsigned pin_wrongrate;

/* Bit time (CPU clocks) at the current SERPER: (SERPER & $7FFF) + 1 colour
 * clocks; a character is 10 bits (8N1), 11 with SERPER bit 15 (LONG). */
static double ser_char_time(void)
{
	return ((serper & 0x7fff) + 1) * 4.0 * ((serper & 0x8000) ? 11 : 10);
}

/* SERPER within 3 % of 370 (9600 baud on a PAL colour clock)? */
static bool ser_at_9600(void)
{
	int p = serper & 0x7fff;
	return !(serper & 0x8000) && p >= 359 && p <= 381;
}

static void pin_land(uae_u8 b, const char *src)
{
	if (intreq & 0x0800) {
		pin_ovrun = true;
		pin_overruns++;
		fprintf(stderr, "logical_hooks: %s overrun (%u): $%02x replaces $%02x, frame %u\n",
			src, pin_overruns, b, pin_data & 0xff, lh_frame());
	} else {
		pin_ovrun = false;
	}
	pin_data = 0x0100 | b;
	INTREQ_INT(11, 0);
}

/* A LOGICAL_PAULA_IN byte: the terminal sends at 9600; at another SERPER
 * Paula would receive garbage, so the byte is lost (and logged). */
static void pin_deliver(uae_u8 b)
{
	if (!ser_at_9600()) {
		pin_wrongrate++;
		fprintf(stderr, "logical_hooks: PAULA_IN at SERPER $%04x (%u): $%02x lost, frame %u\n",
			serper, pin_wrongrate, b, lh_frame());
		return;
	}
	pin_land(b, "PAULA_IN");
}

/* ---- Paula loopback plug: LOGICAL_PAULA_LOOPBACK (TXD -> RXD) ---- */

static double tx_shift_end;		/* the byte being shifted out ends (CPU clocks) */
static bool tx_buf_full;		/* SERDAT written, not yet in the shift register */
static uae_u16 tx_buf;
static std::vector<std::pair<double, uae_u8> > loop_q;	/* bytes on their way back */

static void tx_shift(double t0, uae_u16 w)
{
	double e = t0 + ser_char_time();
	loop_q.push_back(std::make_pair(e, (uae_u8)w));
	tx_shift_end = e;
}

/* Move the buffer into the shift register when it empties; land every looped
 * byte whose stop bit has ended by time t. */
static void loop_process(double t)
{
	if (!loop_on)
		return;
	while (tx_buf_full && t >= tx_shift_end) {
		tx_buf_full = false;
		tx_shift(tx_shift_end, tx_buf);
	}
	size_t n = 0;
	while (n < loop_q.size() && loop_q[n].first <= t)
		pin_land(loop_q[n++].second, "PAULA_LOOPBACK");
	if (n)
		loop_q.erase(loop_q.begin(), loop_q.begin() + n);
}

void logical_serdat_write(uae_u16 w)
{
	if (!loop_on)
		return;
	double t = cpu_now();
	loop_process(t);
	if (!tx_buf_full && t >= tx_shift_end) {
		tx_shift(t, w);
	} else {
		tx_buf = w;		/* (a write over a full buffer replaces it) */
		tx_buf_full = true;
	}
}

static void pin_start(size_t i, double t0)
{
	pin_cur = i;
	pin_t0 = t0;
	pin_pos = 0;
	pin_active = true;
}

/* Land every byte whose stop bit has ended by time t. */
static void pin_process(double t)
{
	while (pin_active) {
		double te = pin_t0 + (pin_pos + 1) * 10 * ttl_bit;
		if (te > t)
			break;
		pin_deliver(pin_bursts[pin_cur].bytes[pin_pos]);
		if (++pin_pos < pin_bursts[pin_cur].bytes.size())
			continue;
		pin_active = false;	/* burst done; a late next one follows on */
		if (pin_next < pin_bursts.size() && pin_bursts[pin_next].frame < lh_frame())
			pin_start(pin_next++, te);
	}
}

uae_u16 logical_paula_serdatr(void)
{
	double t = cpu_now();
	pin_process(t);
	loop_process(t);
	uae_u16 v = (pin_data & 0x03ff) | 0x0800;		/* RXD idle high */
	if (!loop_on || !tx_buf_full)
		v |= 0x2000;					/* TBE */
	if (!loop_on || (!tx_buf_full && t >= tx_shift_end))
		v |= 0x1000;					/* TSRE */
	if (intreq & 0x0800) {
		v |= 0x4000;
		if (pin_ovrun)
			v |= 0x8000;
	}
	return logical_serdatr(v);
}

static void pin_hsync(void)
{
	pin_process(cpu_now());
	loop_process(cpu_now());
	if (!pin_active && pin_next < pin_bursts.size()) {
		const rx_burst &b = pin_bursts[pin_next];
		if (b.frame < lh_frame() || (b.frame == lh_frame() && vpos >= b.line))
			pin_start(pin_next++, cpu_now());
	}
}

/* ---- Live TCP console: LOGICAL_TTL_TCP ---- */

static int tcp_listen = -1, tcp_client = -1;
static std::vector<uae_u8> tcp_pending;	/* decoded bytes not yet sent */
#define TCP_BACKLOG_MAX (1 << 20)

static void tcp_flush(void)
{
	while (tcp_client >= 0 && !tcp_pending.empty()) {
		ssize_t n = send(tcp_client, tcp_pending.data(), tcp_pending.size(), 0);
		if (n > 0) {
			tcp_pending.erase(tcp_pending.begin(), tcp_pending.begin() + n);
		} else if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR)) {
			break;
		} else {
			close(tcp_client);
			tcp_client = -1;
		}
	}
}

/* A byte decoded from BUSY: to the client (kept while none is connected,
 * up to 1 MB, so a client that connects late still sees the boot). */
static void tcp_out(uae_u8 b)
{
	if (tcp_listen < 0)
		return;
	if (tcp_pending.size() < TCP_BACKLOG_MAX)
		tcp_pending.push_back(b);
	tcp_flush();
}

/* Bytes from the client: one burst, queued behind any pending one, sent
 * from now on as LOGICAL_TTL_IN bytes are. */
static void tcp_in(const uae_u8 *p, size_t n)
{
	rx_burst b;
	b.frame = lh_frame();
	b.line = 0;
	b.hold = -1;
	b.bytes.assign(p, p + n);
	size_t i = rx_next;
	while (i < rx_bursts.size() && rx_bursts[i].frame <= lh_frame())
		i++;
	rx_bursts.insert(rx_bursts.begin() + i, b);
}

static void tcp_nonblock(int fd)
{
	fcntl(fd, F_SETFL, fcntl(fd, F_GETFL, 0) | O_NONBLOCK);
#ifdef SO_NOSIGPIPE
	int one = 1;
	setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
#endif
}

/* Every 4th raster line (~0.26 ms): the client's keys. A key starts on the
 * line it is read, so keys land at any point of the frame, as from a real
 * terminal (polling once per frame would start every key at the frame top). */
static void tcp_read(void)
{
	static int lines;
	if (tcp_client < 0 || ++lines < 4)
		return;
	lines = 0;
	uae_u8 buf[256];
	for (;;) {
		ssize_t n = recv(tcp_client, buf, sizeof buf, 0);
		if (n > 0) {
			tcp_in(buf, (size_t)n);
			continue;
		}
		if (n == 0 || (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) {
			close(tcp_client);
			tcp_client = -1;
		}
		break;
	}
}

/* Once per frame: accept a client (a new one replaces the old), send
 * pending output. */
static void tcp_poll(void)
{
	if (tcp_listen < 0)
		return;
	int fd = accept(tcp_listen, NULL, NULL);
	if (fd >= 0) {
		if (tcp_client >= 0)
			close(tcp_client);
		tcp_nonblock(fd);
		tcp_client = fd;
	}
	tcp_flush();
}

static void tcp_open(const char *s)
{
	int port = atoi(s);
	int fd = socket(AF_INET, SOCK_STREAM, 0);
	if (port <= 0 || port > 65535 || fd < 0) {
		fprintf(stderr, "logical_hooks: bad LOGICAL_TTL_TCP=%s\n", s);
		if (fd >= 0)
			close(fd);
		return;
	}
	int one = 1;
	setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
	struct sockaddr_in a;
	memset(&a, 0, sizeof a);
	a.sin_family = AF_INET;
	a.sin_port = htons((uint16_t)port);
	a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
	if (bind(fd, (struct sockaddr *)&a, sizeof a) < 0 || listen(fd, 1) < 0) {
		fprintf(stderr, "logical_hooks: LOGICAL_TTL_TCP: cannot listen on 127.0.0.1:%d\n", port);
		close(fd);
		return;
	}
	tcp_nonblock(fd);
	tcp_listen = fd;
	ttl_decode = true;
	rx_enabled = true;
}

/* ---- LED log ---- */

void logical_ciaa_prb_write(uae_u8 prb, uae_u8 drb)
{
	if (!led_log || drb != 0xff)
		return;
	fprintf(led_log, "%u %02x\n", lh_frame(), prb);
	fflush(led_log);
}

/* Power LED: v = CIA-A port A as seen on the pins (inputs read high). */
void logical_ciaa_pra_out(uae_u8 v)
{
	static int last = -1;
	int on = !(v & 2);
	if (!pwrled_log || on == last)
		return;
	last = on;
	fprintf(pwrled_log, "%u %s\n", lh_frame(), on ? "on" : "off");
	fflush(pwrled_log);
}

/* ---- ROM port console decoder: LOGICAL_ROMPORT_LOG ---- */

#define ROMPORT_WIN	0x7D000		/* $FFD000 - $F80000 (L21_ROMPORT) */
#define ROMPORT_SIZE	0x800
#define ROMPORT_DATA	256		/* first data slot ($FFD400) */

static FILE *romport_log;
static bool romport_armed;

void logical_romport_read(uae_u32 ofs)
{
	ofs &= ~3u;	/* the 32-bit EPROM pair sees the longword address */
	if (ofs - ROMPORT_WIN >= ROMPORT_SIZE)
		return;
	uae_u32 slot = (ofs - ROMPORT_WIN) >> 2;
	if (slot == 0) {
		romport_armed = true;
		return;
	}
	if (romport_armed && slot >= ROMPORT_DATA) {
		fputc(slot - ROMPORT_DATA, romport_log);
		fflush(romport_log);
	}
	romport_armed = false;
}

/* ---- faults ---- */

uae_u32 logical_chip_stuck(uaecptr addr, uae_u32 v, int size)
{
	/* Byte lane of address a on the 32-bit bus: lane (a & 3) carries data
	 * bits 31-24, 23-16, 15-8, 7-0 for lanes 0..3. */
	for (int i = 0; i < size; i++) {
		int lane = (addr + i) & 3;
		int lsb = (3 - lane) * 8;
		int b = logical_chip_stuck_bit - lsb;
		if (b < 0 || b > 7)
			continue;
		uae_u32 m = 1u << ((size - 1 - i) * 8 + b);
		v = chip_stuck_val ? (v | m) : (v & ~m);
	}
	return v;
}

uae_u16 logical_beam_read(int reg, uae_u16 v)
{
	if (!beam_freeze)
		return v;
	if (!beam_latched[reg]) {
		beam_latched[reg] = true;
		beam_value[reg] = v;
	}
	return beam_value[reg];
}

uae_u16 logical_serdatr(uae_u16 v)
{
	return paula_dead ? (v & ~0x3000) : v;
}

bool logical_serdat_blocked(void)
{
	return paula_dead;
}

/* Any hook that logs or schedules by frame is on. */
static bool hooks_active(void)
{
	return ttl_decode || rx_enabled || logical_paula_in || led_log || pwrled_log;
}

/* A later hard reset rewinds the cycle counter (newcpu.cpp set_cycles): the
 * CPU-clock timestamps of a character, burst or looped byte in flight mean
 * nothing after it, so drop them. Bursts not yet started keep their frames. */
static void rx_drop_in_flight(void)
{
	ttl_in_frame = false;
	ttl_edges.clear();
	rx_active = false;
	pin_active = false;
	loop_q.clear();
	tx_buf_full = false;
	tx_shift_end = 0;
}

/* ---- configuration (once, at emulator start) ---- */

static FILE *open_log(const char *path)
{
	FILE *f = fopen(path, "wb");
	if (!f)
		fprintf(stderr, "logical_hooks: cannot open %s\n", path);
	return f;
}

/* LOGICAL_FAULT_FAST_GLITCH=addr:mask[:pc] (hex): a CPU data read (long or
 * word, memory_get_long/word) of the long at addr returns its value xor mask
 * (a word read gets its half). With pc, only reads by the instruction at pc:
 * a one-off glitch that a second read by other code does not see. */
bool logical_glitch_on;
static uae_u32 glitch_addr, glitch_mask, glitch_pc;
static bool glitch_any_pc;

uae_u32 logical_glitch_read(uaecptr addr, uae_u32 v, int size)
{
	if ((addr & ~3u) != glitch_addr || (addr & (size - 1)))
		return v;
	if (!glitch_any_pc && regs.instruction_pc != glitch_pc)
		return v;
	if (size == 4)
		return v ^ glitch_mask;
	return v ^ ((addr & 2 ? glitch_mask : glitch_mask >> 16) & 0xffff);
}

static void logical_hooks_init(void)
{
	const char *s;

	ttl_cpu_hz = 4.0 * 3546895.0;	/* PAL A1200 */
	ttl_bit = ttl_cpu_hz / TTL_BAUD;

	if ((s = getenv("LOGICAL_TTL_LOG")) && *s) {
		ttl_log = open_log(s);
		if (ttl_log)
			ttl_timing = open_log((std::string(s) + ".timing").c_str());
		ttl_decode = ttl_log != NULL;
	}
	if ((s = getenv("LOGICAL_PWRLED_LOG")) && *s)
		pwrled_log = open_log(s);
	if ((s = getenv("LOGICAL_LED_LOG")) && *s)
		led_log = open_log(s);
	if ((s = getenv("LOGICAL_FAULT_CHIP_STUCK")) && *s) {
		int b, v;
		if (sscanf(s, "%d:%d", &b, &v) == 2 && b >= 0 && b <= 31 && (v == 0 || v == 1)) {
			logical_chip_stuck_bit = b;
			chip_stuck_val = v;
		} else {
			fprintf(stderr, "logical_hooks: bad LOGICAL_FAULT_CHIP_STUCK=%s\n", s);
		}
	}
	if ((s = getenv("LOGICAL_FAULT_FAST_GLITCH")) && *s) {
		unsigned a, m, pc;
		int n = sscanf(s, "%x:%x:%x", &a, &m, &pc);
		if (n >= 2 && !(a & 3) && m) {
			glitch_addr = a;
			glitch_mask = m;
			glitch_pc = n == 3 ? pc : 0;
			glitch_any_pc = n == 2;
			logical_glitch_on = true;
		} else {
			fprintf(stderr, "logical_hooks: bad LOGICAL_FAULT_FAST_GLITCH=%s\n", s);
		}
	}
	if ((s = getenv("LOGICAL_FAULT_CHIP_ALIAS")) && *s) {
		int n = atoi(s);
		if (n >= 2 && n <= 20)
			logical_chip_alias_mask = ~(1u << n);
		else
			fprintf(stderr, "logical_hooks: bad LOGICAL_FAULT_CHIP_ALIAS=%s\n", s);
	}
	if ((s = getenv("LOGICAL_FAULT_BEAM_FREEZE")) && atoi(s))
		beam_freeze = true;
	if ((s = getenv("LOGICAL_FAULT_PAULA_DEAD")) && atoi(s))
		paula_dead = true;
	if ((s = getenv("LOGICAL_TTL_IN")) && *s)
		rx_load(s);
	if ((s = getenv("LOGICAL_TTL_TCP")) && *s)
		tcp_open(s);
	if ((s = getenv("LOGICAL_FAULT_CIAA_TA_DEAD")) && atoi(s))
		logical_ciaa_ta_dead = true;
	if ((s = getenv("LOGICAL_FAULT_CIA_DEAD")) && atoi(s))
		logical_cia_dead = true;
	if ((s = getenv("LOGICAL_INPUT")) && *s)
		input_load(s);
	if ((s = getenv("LOGICAL_PAULA_IN")) && *s)
		logical_paula_in = load_bursts(s, pin_bursts, false);
	if ((s = getenv("LOGICAL_PAULA_LOOPBACK")) && atoi(s)) {
		loop_on = true;
		logical_paula_in = true;	/* the modelled SERDATR */
	}
	if ((s = getenv("LOGICAL_ROMPORT_LOG")) && *s) {
		romport_log = open_log(s);
		logical_romport = romport_log != NULL;
	}
#ifdef WIFIROM_MODEL
	if ((s = getenv("WIFIROM_FLASH")) && *s) {
		logical_wifirom = wifirom_sim_init(s) > 0;
		/* every Kickstart access must reach the model: no direct pointer into the ROM buffer */
		if (logical_wifirom)
			kickmem_bank.flags &= ~ABFLAG_DIRECTACCESS;
		if ((s = getenv("WIFIROM_SCRIPT")) && *s)
			wifirom_script(s);
	}
#endif
	if ((s = getenv("LOGICAL_FAULT_ACK_LOW")) && atoi(s)) {
		rx_enabled = true;
		rx_stuck_low = true;
		rx_level = 0;
	}
}

static struct logical_hooks_initialiser {
	logical_hooks_initialiser() { logical_hooks_init(); }
} logical_hooks_initialiser_instance;
