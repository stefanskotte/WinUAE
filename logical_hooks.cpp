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

#include "options.h"
#include "events.h"
#include "custom.h"
#include "logical_hooks.h"

uae_u32 logical_chip_alias_mask = 0xffffffff;
int logical_chip_stuck_bit = -1;

static int chip_stuck_val;
static bool beam_freeze, paula_dead;
static bool beam_latched[2];
static uae_u16 beam_value[2];
static FILE *led_log, *ttl_log, *ttl_timing;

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
	fputc(byte, ttl_log);
	fflush(ttl_log);
	if (ttl_timing) {
		fprintf(ttl_timing, "%.2f %.2f framing_ok=%d\n", lo, hi, framing_ok);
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
	if (!ttl_log)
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

void logical_vsync(void)
{
	/* flush a final character whose stop bit has no following edge */
	if (ttl_log && ttl_in_frame)
		ttl_advance(cpu_now());
}

/* ---- LED log ---- */

void logical_ciaa_prb_write(uae_u8 prb, uae_u8 drb)
{
	if (!led_log || drb != 0xff)
		return;
	fprintf(led_log, "%u %02x\n", (unsigned)vsync_counter, prb);
	fflush(led_log);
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

/* ---- configuration (once, at emulator start) ---- */

static FILE *open_log(const char *path)
{
	FILE *f = fopen(path, "wb");
	if (!f)
		fprintf(stderr, "logical_hooks: cannot open %s\n", path);
	return f;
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
	}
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
}

static struct logical_hooks_initialiser {
	logical_hooks_initialiser() { logical_hooks_init(); }
} logical_hooks_initialiser_instance;
