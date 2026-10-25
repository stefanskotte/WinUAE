/*
 * Test hooks for the Logical diagnostic ROM test harness.
 *
 * All configuration comes from environment variables read once at emulator
 * start (static initialiser in logical_hooks.cpp):
 *
 *   LOGICAL_TTL_LOG=<path>          decode CIA-B PA0 bit-bang serial (9600 8N1)
 *                                   into <path>; per-char timing in <path>.timing
 *   LOGICAL_LED_LOG=<path>          log CIA-A PRB writes (DDRB=$FF) as
 *                                   "<frame> <hex byte>"
 *   LOGICAL_FAULT_CHIP_STUCK=b:v    chip RAM data bus bit b (0-31) reads as v
 *   LOGICAL_FAULT_CHIP_ALIAS=n      chip RAM address bit n (2-20) forced to 0
 *   LOGICAL_FAULT_BEAM_FREEZE=1     VPOSR/VHPOSR return their first-read value
 *   LOGICAL_FAULT_PAULA_DEAD=1      SERDATR TBE/TSRE read 0, SERDAT ignored
 *
 * With no variables set every hook is a no-op.
 */
#ifndef UAE_LOGICAL_HOOKS_H
#define UAE_LOGICAL_HOOKS_H

#include "uae/types.h"

extern uae_u32 logical_chip_alias_mask;	/* ANDed into chip addresses */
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
void logical_ciaa_prb_write(uae_u8 prb, uae_u8 drb);	/* after CIA-A PRB write */
void logical_vsync(void);				/* once per frame */
uae_u16 logical_beam_read(int reg, uae_u16 v);		/* reg 0 = VPOSR, 1 = VHPOSR */
uae_u16 logical_serdatr(uae_u16 v);
bool logical_serdat_blocked(void);

#endif /* UAE_LOGICAL_HOOKS_H */
