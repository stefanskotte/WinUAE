 /*
  * UAE - The Un*x Amiga Emulator
  *
  * Blitter emulation
  *
  * (c) 1995 Bernd Schmidt
  */

#ifndef UAE_BLITTER_H
#define UAE_BLITTER_H

#include "uae/types.h"

struct bltinfo {
    int blitzero;
    uae_u16 bltadat, bltbdat, bltcdat, bltddat;
    uae_u16 bltaold, bltahold, bltbold, bltbhold, bltafwm, bltalwm;
    uae_u16 bltahold2, bltbhold2, bltchold2;
    int vblitsize, hblitsize;
    uae_s16 bltamod, bltbmod, bltcmod, bltdmod;
    uae_s16 bltamod_next, bltbmod_next, bltcmod_next, bltdmod_next;
    uae_u32 bltapt, bltbpt, bltcpt, bltdpt;
    uae_u32 bltapt_prev, bltbpt_prev, bltcpt_prev, bltdpt_prev;
    uae_u16 bltsize;
    uae_u16 bltcon0, bltcon1;
    int got_cycle;
    uae_s32 nasty_cnt, wait_nasty;
    int blitter_nasty;
    bool blit_interrupt;
    bool blit_interrupt_trigger;
    int blit_main, blit_pending, blit_count_done;
    int blit_stuck;
    int blit_queued;
    evt_t finishcycle_dmacon, finishcycle_copper;
    evt_t blt_ch_cycles[4];
    evt_t blt_mod_cycles[4], blt_change_cycles;
    uae_u16 bltddatl;
    uae_u32 bltdptl;
};

extern struct bltinfo blt_info;

extern bool blitter_delayed_update;
extern bool blitter_cycle_exact;

extern void maybe_blit(int);
extern void reset_blit(int);
extern int blitnasty(void);
extern void build_blitfilltable(void);
extern void do_blitter(int, uaecptr);
extern void decide_blitter(int hpos);
extern void blitter_done_notify(void);
extern void blitter_slowdown(int, int, int, int);
extern void blitter_check_start(void);
extern void blitter_reset(void);
extern void blitter_debugdump(void);
extern void restore_blitter_start(void);
extern void blitter_hsync(void);

#ifdef ALICE_COSIM
/* Alice co-simulation accessors (blitter.cpp, the custom.cpp hook's blitter block; blitter_cosim_get/_load take the
   registry struct and are declared in custom.cpp, which includes alice_cosim.h) */
extern bool blitter_cosim_irq;
void blitter_cosim_calc_mods(void);
/* ralice-hdl plan 2e-2: bltdata block not off (blitfc is its field); this CCK's D write cleared at do_cck() entry; D-C4
   counters (blit starts on the cycle-exact path, D writes) since start-up */
extern bool bltdata_cosim_hdl;
void bltdata_cosim_cck_entry(void);
extern uint64_t blitter_cosim_blits, blitter_cosim_bltd;
/* ralice-hdl plan 2e-2 Task 5: blit_main and blit_queued as blitter_reset() found them (ALICE_COSIM_TRACE_RESET) */
extern int blitter_cosim_reset_main, blitter_cosim_reset_queued;
/* ralice-hdl plan 2f-2 D2: the pin-trace taps (custom.cpp), next to the debugger's DMA record calls (arguments as theirs),
   in blit_chipmem_agnus_wput() (the D write) and in blitter_interrupt() */
void alice_pintrace_dma_read(uae_u16 reg, uae_u32 addr, int type, int extra);
void alice_pintrace_dma_write(uae_u16 reg, uae_u32 v, uae_u32 addr, int type, int extra);
void alice_pintrace_dma_read_value(uae_u32 v);
void alice_pintrace_dma_read_value_wide(uae_u64 v, bool quad);
void alice_pintrace_blit_write(uae_u32 addr, uae_u16 w);
void alice_pintrace_irq(void);
#endif

void blitter_loadbdat(uae_u16 v);
void blitter_loadcdat(uae_u16 v);

void process_blitter(struct rgabuf *rga);
void generate_blitter(void);

typedef void blitter_func(uaecptr, uaecptr, uaecptr, uaecptr, struct bltinfo *);

#define BLITTER_MAX_WORDS 2048

extern blitter_func *const blitfunc_dofast[256];
extern blitter_func *const blitfunc_dofast_desc[256];
extern uae_u32 blit_masktable[BLITTER_MAX_WORDS];

#endif /* UAE_BLITTER_H */
