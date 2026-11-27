/*
 * Test hooks for the Logical diagnostic ROM test harness.
 *
 * All configuration comes from environment variables read once at emulator
 * start (static initialiser in logical_hooks.cpp):
 *
 *   LOGICAL_TTL_LOG=<path>          decode CIA-B PA0 bit-bang serial (9600 8N1)
 *                                   into <path>; per-char timing in <path>.timing
 *                                   ("bit_us_min bit_us_max framing_ok=N frame=F",
 *                                   F = frame when the character ended)
 *   LOGICAL_PWRLED_LOG=<path>       log the power LED (CIA-A PA1, active
 *                                   low) when it changes: "<frame> on|off"
 *   LOGICAL_LED_LOG=<path>          log CIA-A PRB writes (DDRB=$FF) as
 *                                   "<frame> <hex byte>"
 *   LOGICAL_FAULT_CHIP_STUCK=b:v    chip RAM data bus bit b (0-31) reads as v
 *   LOGICAL_FAULT_CHIP_ALIAS=n      chip RAM address bit n (2-20) forced to 0
 *   LOGICAL_FAULT_BEAM_FREEZE=1     VPOSR/VHPOSR return their first-read value
 *   LOGICAL_FAULT_PAULA_DEAD=1      SERDATR TBE/TSRE read 0, SERDAT ignored
 *   LOGICAL_TTL_IN=<path>           TTL encoder: drive parallel POUT (CIA-B PA1,
 *                                   read as a level when DDRA bit 1 is 0) and
 *                                   ACK (CIA-A FLAG, falling edges) - one line,
 *                                   as a cable with pins 10 and 12 tied - as
 *                                   9600 8N1. File lines: "FRAME[:LINE] HEX..."
 *                                   = from VBlank frame FRAME (since the reset),
 *                                   raster line LINE (default 0), send those
 *                                   bytes back to back. HEX = byte pairs, with or
 *                                   without spaces; '#' starts a comment. A line
 *                                   whose time has passed starts when the
 *                                   previous one ends. The line idles high.
 *                                   "FRAME[:LINE] LOW" holds the line low from
 *                                   then on (a terminal BREAK, an unpowered
 *                                   adapter); "FRAME[:LINE] HIGH" releases it.
 *   LOGICAL_TTL_TCP=<port>          live console: listen on 127.0.0.1:<port>; bytes
 *                                   decoded from CIA-B PA0 (as LOGICAL_TTL_LOG,
 *                                   which may also be set) go to the connected
 *                                   client (kept, up to 1 MB, while none is
 *                                   connected); bytes from the client are queued
 *                                   and driven onto POUT/ACK as LOGICAL_TTL_IN
 *                                   bytes are (both may be set). One client at a
 *                                   time; a new connection replaces the old one.
 *                                   Keys are read every 4th raster line and start
 *                                   on that line; connections accepted per frame
 *   LOGICAL_FAULT_ACK_LOW=1         the POUT/ACK line is held low from reset
 *                                   (overrides LOGICAL_TTL_IN; no FLAG edge)
 *   LOGICAL_FAULT_CIAA_TA_DEAD=1    CIA-A timer A never counts (E clock or CNT):
 *                                   its counter keeps the loaded value, it never
 *                                   underflows (no ICR TA flag, no one-shot stop)
 *   LOGICAL_FAULT_CIA_DEAD=1        CIA-A and CIA-B are dead: every register reads
 *                                   $FF, writes are ignored (so the overlay stays
 *                                   on, no CIA interrupt is ever enabled)
 *   LOGICAL_PAULA_IN=<path>         Paula RXD encoder: same file format as
 *                                   LOGICAL_TTL_IN (no LOW/HIGH), bytes received
 *                                   by Paula at 9600 8N1 (each lands 10 bit times
 *                                   after its start). With it, SERDATR is modelled
 *                                   as on a real Paula: RBF = INTREQ bit 11 (a read
 *                                   changes nothing; clearing INTREQ RBF takes the
 *                                   byte), OVRUN when a byte lands while RBF is
 *                                   still set (the new byte replaces the old one;
 *                                   "logical_hooks: PAULA_IN overrun" on stderr),
 *                                   TBE/TSRE always set (with LOGICAL_PAULA_LOOPBACK
 *                                   the modelled transmitter's). Bytes land only
 *                                   while SERPER is within 3 % of 370 (9600 on PAL);
 *                                   otherwise they are lost ("PAULA_IN at SERPER"
 *                                   on stderr). SERDATR's value comes from this
 *                                   model; the TCP port's own receive path is not
 *                                   gated (it may still raise INTREQ RBF if a TCP
 *                                   client sends: run.sh's nc -d never does)
 *   LOGICAL_PAULA_LOOPBACK=1        a DB25 loopback plug (TXD -> RXD): every SERDAT
 *                                   byte comes back on RXD when its stop bit has
 *                                   been sent at the current SERPER rate; the
 *                                   transmitter is modelled (TBE clear while the
 *                                   buffer waits for the shift register, TSRE
 *                                   while shifting). Uses the LOGICAL_PAULA_IN
 *                                   SERDATR model (both may be set); its overruns
 *                                   are logged as "PAULA_LOOPBACK overrun"
 *   LOGICAL_ROMPORT_LOG=<path>      ROM port console decoder (the ROM-socket
 *                                   board, output half): watches Kickstart ROM
 *                                   reads as the EPROM pair's address lines see
 *                                   them (longword address, A2 up) in the 2 KB
 *                                   window at $FFD000. A read of slot 0 ($FFD000)
 *                                   arms; the next window read, if it is a data
 *                                   slot ($FFD400 + 4 * byte), writes that byte
 *                                   to <path>. Any other window read disarms;
 *                                   reads outside the window are ignored (code
 *                                   fetches between the two reads). An ascending
 *                                   scan of the ROM (Logica's checksum) arms at
 *                                   slot 0 and slot 1 disarms: it sends no byte
 * *                                   (logica21/hooks.i L21_ROMPORT)
 *
 * Frames: every FRAME above (schedules, frame= in the timing log, the LED
 * log, stderr messages) counts VBlank frames from the run's first hard reset,
 * not WinUAE's vsync_counter (which a 68k RESET instruction also zeroes).
 * Soft resets and later hard resets keep that base; each reset and the CPU's
 * start delay after the hard reset are reported on stderr while any of
 * LOGICAL_TTL_LOG/TTL_IN/TTL_TCP/LED_LOG/PAULA_IN/PAULA_LOOPBACK is set.
 * The CPU start delay is random (0-32767 colour clocks) unless the config
 * sets rndseed: set it for reproducible runs.
 *
 * With no variables set every hook is a no-op.
 */
#ifndef UAE_LOGICAL_HOOKS_H
#define UAE_LOGICAL_HOOKS_H

#include "uae/types.h"

extern uae_u32 logical_chip_alias_mask;	/* ANDed into chip addresses */
extern bool logical_ciaa_ta_dead;		/* LOGICAL_FAULT_CIAA_TA_DEAD */
extern bool logical_cia_dead;			/* LOGICAL_FAULT_CIA_DEAD */
extern bool logical_paula_in;			/* LOGICAL_PAULA_IN set */
uae_u16 logical_paula_serdatr(void);		/* SERDATR with LOGICAL_PAULA_IN */
void logical_serdat_write(uae_u16 w);		/* a SERDAT write (loopback model) */
static inline bool logical_ciaa_ta_dead_num(int num)	/* num: 0 = CIA-A */
{
	return num == 0 && logical_ciaa_ta_dead;
}
extern bool logical_glitch_on;		/* LOGICAL_FAULT_FAST_GLITCH set */
uae_u32 logical_glitch_read(uaecptr addr, uae_u32 v, int size);
extern int logical_chip_stuck_bit;	/* -1 = no stuck-bit fault */

uae_u32 logical_chip_stuck(uaecptr addr, uae_u32 v, int size);

/* Chip RAM address after the alias fault (apply before the bank mask). */
static inline uaecptr logical_chip_addr(uaecptr addr)
{
	return addr & logical_chip_alias_mask;
}

/* Chip RAM read data after the stuck-bit fault. size = 1, 2 or 4 bytes. */
static inline uae_u32 logical_chip_read(uaecptr addr, uae_u32 v, int size)
{
	if (logical_chip_stuck_bit < 0)
		return v;
	return logical_chip_stuck(addr, v, size);
}

void logical_ciab_pa_write(uae_u8 pra, uae_u8 dra);	/* after CIA-B PRA/DDRA write */
void logical_ciaa_pra_out(uae_u8 v);
void logical_ciaa_prb_write(uae_u8 prb, uae_u8 drb);	/* after CIA-A PRB write */
void logical_vsync(void);				/* once per frame */
extern bool logical_lmb;			/* LOGICAL_INPUT: left mouse button held */
uae_u16 logical_beam_read(int reg, uae_u16 v);		/* reg 0 = VPOSR, 1 = VHPOSR */
uae_u16 logical_serdatr(uae_u16 v);
uae_u8 logical_ciab_pa_read(uae_u8 v, uae_u8 dra);	/* CIA-B PRA read value */
void logical_ciaa_icr_read(void);			/* before a CIA-A ICR read */
void logical_hsync(void);				/* once per raster line */
bool logical_serdat_blocked(void);
void logical_reset(bool hardreset);			/* start of custom_reset() */
void logical_cpu_start(int delay_cck);			/* CPU starts after a hard reset */

extern bool logical_romport;				/* LOGICAL_ROMPORT_LOG set */
void logical_romport_read(uae_u32 ofs);
/* A Kickstart ROM read at offset ofs (address & kickmem mask). */
static inline void logical_rom_read(uae_u32 ofs)
{
	if (logical_romport)
		logical_romport_read(ofs);
}

#ifdef WIFIROM_MODEL
/* The wifirom adapter model (wifirom repo, firmware/sim): with WIFIROM_FLASH set, every Kickstart read
 * is answered by the adapter firmware's own code, run against a flash image. See logical_hooks.cpp. */
extern bool logical_wifirom;
extern "C" {
int wifirom_sim_init(const char *files);
uae_u32 wifirom_sim_read(uae_u32 ofs, int size);
void wifirom_sim_frame(unsigned long long us);
void wifirom_sim_set_role(int k, int role);
int wifirom_sim_restart(int i);
}
#endif

#endif /* UAE_LOGICAL_HOOKS_H */
