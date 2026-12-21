/* ff_bridge.c — VERGC_FF=1: the first-fit collector driven through the
 *               verified wrappers of GC.Impl.FFRt and GC.Impl.FFGen
 *               (design doc §18.31, route D).
 *
 * VERGC_FF (read once at start-up):
 *   0, unset or empty (default) — alloc_gen.c's path, unchanged: akhil's
 *     composed entry points (minor_collect, full_gc, modify_field,
 *     initialize_field, allocate, minor_alloc).
 *   1 — every operation on the major heap and the nursery that the bridge
 *     performs is one of the verified wrappers, each from crepg to crepg
 *     (GC.Impl.FFGen.crepg: the code's state represents the top model's
 *     configuration after the events so far), so that the run of the
 *     program is a run of the top model and CodeEnd.ff_gen_end applies:
 *       start-up             init_rt, on the calloc'd (zero) heap
 *       major allocation     alloc_rt, every field Val_unit
 *       young allocation     yallocg, every field Val_unit (bytecode's slow
 *                            path; the inline fast paths are unchanged)
 *       caml_modify,
 *       caml_initialize      writeg on the field's block (grow_rt and a
 *                            retry when the table is full)
 *       minor collection     minor_rt, the young roots written back in place
 *       full collection      minor_rt, then full_rt on the major roots
 *     incremental: start_rt, sliceg, sweep_rt, phase_rt (D5).
 *     Weak references, ephemerons and
 *     finalisers are refused at creation (vergc_no_weak,
 *     vergc_no_finalisers): FFGen's model has none.
 *   anything else — 0, with one warning.
 *
 * alloc_gen.c keeps everything else: the heaps' allocation, the nursery
 * window of native code, root gathering (caml_do_roots), pacing, the
 * statistics.  Its hooks are single branches on vergc_ff.
 *
 * What this file owes, trusted (design doc §18.31 "What stays trusted"):
 *   - the start state: init_rt requires a zero heap; ensure_heap calloc's
 *     it and, in this mode, writes nothing into it before init_rt;
 *   - the field's block: writeg is given the block holding the field and
 *     the field's index.  caml_modify gives only the field's address, so
 *     the block is found through the block map below (trusted glue, as
 *     pgc-pinc's pages_block_of is; VERGC_CHECK_HEAP=1 checks every lookup
 *     against the block's header);
 *   - no write to a no-scan block: the runtime never calls caml_modify,
 *     caml_initialize (vergc_modify, vergc_initialize) on a field of a
 *     block whose tag is No_scan_tag or more, so the block map need not
 *     know the no-scan blocks minor_rt promotes, and does not record them
 *     (VERGC_CHECK_HEAP=1: such a write, or a lookup that finds no recorded
 *     block, is fatal);
 *   - the program's events are the ones the wrappers are given: raw stores
 *     of values that are not young into a new block (stock's rule; the
 *     model sees the Fill Val_unit), and the runtime's own header writes
 *     (intern.c re-tiling a block it allocated, Obj.set_tag), as in every
 *     verified mode;
 *   - the roots: the young roots given to minor_rt are the program's roots
 *     that are nursery blocks (offsets, in caml_do_roots' order), plus the
 *     young targets of the slots outside both heaps that caml_modify
 *     remembered in caml_ref_table; the major roots given to full_rt are
 *     the roots that are blocks of the major heap after the minor
 *     collection (Gl.mr_ok);
 *   - a failed minor_rt or full_rt (the model's OutOfRoom) is fatal, as a
 *     failed promotion is on the default path;
 *   - termination of full_rt's loops (§18.13 item 6).
 * The heap's invariant, the remembered set's soundness and the
 * representation are the wrappers' postconditions. */

#include "GC_Gen_Impl.h"
#include "internal/GC_Gen_Impl.h"
#include "internal/GC_Gen_Base_GC_Spec_GC_Lib_Header_GC_Lib_Address.h"
#include "krmlinit.h"
#include "GC_Spec_ZeroAddr.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <time.h>

#ifndef CAML_INTERNALS
#define CAML_INTERNALS
#endif
#include "../caml/misc.h"
#include "../caml/mlvalues.h"
#include "../caml/signals.h"     /* caml_request_minor_gc */
#include "../caml/eventlog.h"    /* CAML_EV_COUNTER */

#include "ff_bridge.h"

extern gen_heap_t gc_gen_heap;          /* alloc_gen.c */
extern uint64_t   minor_base_addr;      /* GC_Gen_Base */
extern size_t     queue_size_sz;        /* krmlinit.c */
extern uint64_t   max_young_wosize_u64; /* GC_Gen_Base: the spec's 128 */

int vergc_ff = 0;

/* --- The mode --- */

static int ff_mode_read = 0;

static int env_on(const char *name) {
    const char *v = getenv(name);
    return v != NULL && *v != '\0' && strcmp(v, "0") != 0;
}

static void ff_read_mode_once(void) {
    if (ff_mode_read) return;
    ff_mode_read = 1;
    const char *v = getenv("VERGC_FF");
    if (v == NULL || *v == '\0' || strcmp(v, "0") == 0) return;
    if (strcmp(v, "1") == 0) { vergc_ff = 1; return; }
    fprintf(stderr, "verified gen GC: unknown VERGC_FF=%s, using 0 (want 0 or 1)\n", v);
}

void vergc_ff_read_mode(int incremental) {
    (void)incremental;   /* both modes run with VERGC_FF=1 (D4 stw, D5 incremental) */
    ff_read_mode_once();
}

/* Weak references, ephemerons and finalisers (runtime/weak.c,
 * runtime/finalise.c call these at creation): refused with VERGC_FF=1 and
 * with VERGC_ALLOC=pages, whose models have none (the pages message is
 * pages-promotion-runtime's); nothing changes otherwise. */
void vergc_no_weak(void) {
    ff_read_mode_once();
    if (vergc_ff)
        caml_fatal_error("verified gen GC: weak references and ephemerons are "
                         "not supported with VERGC_FF=1");
    if (vergc_pages_requested())
        caml_fatal_error("verified gen GC: weak references and ephemerons are "
                         "not supported");
}

void vergc_no_finalisers(void) {
    ff_read_mode_once();
    if (vergc_ff)
        caml_fatal_error("verified gen GC: finalisers are not supported with VERGC_FF=1");
    if (vergc_pages_requested())
        caml_fatal_error("verified gen GC: finalisers are not supported");
}

/* --- The state the wrappers are given --- */

#define FF_TBL0 1024                    /* the remembered table's first capacity */

static int       ff_heap_check = 0;     /* VERGC_CHECK_HEAP */
static int       ff_stats = 0;          /* VERGC_MAJOR_STATS: vergc-ff-minor */
static uint64_t  fm_n, fm_select, fm_minor_rt, fm_writeback, fm_record, fm_fsz, fm_blocks, fm_tn, fm_noscan;

/* The state the wrappers are given, kept whole: gh a copy of gc_gen_heap
 * (vergc_ff_sync_heap after alloc_gen.c changes it: start-up, and native
 * code's nursery window, narrowed during a collection and restored after),
 * tb/tcap the remembered table (grow_rt's result), tn its count.  The
 * barrier passes its address (writegr); the other wrappers, called far less
 * often, take it by value.  VERGC_CHECK_HEAP=1 checks gh against
 * gc_gen_heap at every write. */
static GC_Impl_FFGen_gcs ff_c;

/* Fix B (the barrier, below): mode 0's ref_table threshold. */
static size_t ff_rt_threshold;          /* minor_heap_wsz / 8 */
static int    ff_rt_crossed = 0;        /* the request made */

void vergc_ff_sync_heap(void) { ff_c.gh = gc_gen_heap; }

static void ff_check_sync(void) {
    if (memcmp(&ff_c.gh, &gc_gen_heap, sizeof gc_gen_heap) != 0)
        caml_fatal_error("verified gen GC: VERGC_FF heap check: the state's heap record "
                         "is not gc_gen_heap");
}

/* --- The block map (trusted glue) ---
 *
 * writeg asks for the block holding a field; caml_modify gives the field's
 * address.  Major blocks never move, and a field is only written while its
 * block is live, so it is enough to know, for every block the program can
 * write to, where it starts:
 *   bm   one bit per heap word, set at a block's header;
 *   bot  for each card of 64 words (one word of bm), the header of the
 *        block that covers the card's first word.
 * Recording a block (header index h, wz fields) sets bit h, clears bits
 * h+1 .. h+wz, and sets bot of every card whose first word is in
 * h+1 .. h+wz.  Every block the program can write to is recorded when it
 * appears (alloc_rt; each scannable block minor_rt promotes, read off the
 * forwarding array), and two live blocks never overlap, so, for a live
 * recorded block, its bit is set, the bits of its fields are clear and its
 * cards point to it, as long as it lives: only recording a block whose
 * header or fields lie in its range changes them.  Bits left by dead blocks
 * lie in free space, in a block recorded since, which cleared them, or in a
 * promoted no-scan block, which is not recorded (the program never writes
 * one: a lookup of its fields could be misled by such bits, and never
 * happens).  So the field at word f of a recorded block is in the block
 * whose header is the last set bit at or below f - 1 in f's card, or, if
 * there is none, bot of that card.
 *
 * One exception, the runtime's own: intern.c (unmarshalling) takes one
 * block from caml_alloc_shr and writes the headers of the values it
 * rebuilds inside it, back to back from the block's own header.  The map
 * knows only the outer block, whose first value now has its header; a
 * field past that value is found by walking the headers forward from it,
 * and each value passed is recorded, so the walk is done once per value. */
static uint64_t *ff_bm;
static uint64_t *ff_bot;
static uint64_t  ff_heap_words;

static inline uint64_t ff_word_index(uint64_t a) { return (a - zero_addr) / 8; }

static void bm_record_hdr(uint64_t h, uint64_t wz) {
    uint64_t lo = h + 1, hi = h + wz;          /* the fields, inclusive */
    if (hi >= ff_heap_words)
        caml_fatal_error("verified gen GC: VERGC_FF block map: block at word %lu "
                         "(wosize %lu) passes the heap's end", (unsigned long)h,
                         (unsigned long)wz);
    ff_bm[h >> 6] |= 1ULL << (h & 63);
    /* clear bits lo .. hi */
    uint64_t k0 = lo >> 6, k1 = hi >> 6;
    if (k0 == k1) {
        uint64_t m = (hi & 63) == 63 ? ~0ULL : ((1ULL << ((hi & 63) + 1)) - 1);
        m &= ~((1ULL << (lo & 63)) - 1);
        ff_bm[k0] &= ~m;
    } else {
        ff_bm[k0] &= (1ULL << (lo & 63)) - 1;
        for (uint64_t k = k0 + 1; k < k1; k++) ff_bm[k] = 0;
        uint64_t m = (hi & 63) == 63 ? ~0ULL : ((1ULL << ((hi & 63) + 1)) - 1);
        ff_bm[k1] &= ~m;
    }
    /* the cards whose first word is a field */
    for (uint64_t k = (lo + 63) >> 6; k <= k1; k++) ff_bot[k] = h;
}

/* The header index of the block holding the field at word f. */
static inline uint64_t bm_find(uint64_t f) {
    uint64_t g = f - 1;
    uint64_t k = g >> 6;
    uint64_t m = (g & 63) == 63 ? ~0ULL : ((1ULL << ((g & 63) + 1)) - 1);
    uint64_t bits = ff_bm[k] & m;
    return bits ? (k << 6) + 63 - (uint64_t)__builtin_clzll(bits) : ff_bot[k];
}

static uint64_t ff_block_of(uint64_t a) {
    uint64_t f = ff_word_index(a);
    uint64_t h = bm_find(f);
    for (;;) {
        uint64_t hd = *(const uint64_t *)(uintptr_t)(zero_addr + 8 * h);
        uint64_t wz = hd >> 10;
        if (h < f && f <= h + wz) return zero_addr + 8 * h + 8;
        /* intern.c's values, back to back inside one allocated block */
        if (wz == 0 || h >= f)
            caml_fatal_error("verified gen GC: VERGC_FF: no block holds the major field "
                             "%#lx (header word %lu: %#lx)", (unsigned long)a,
                             (unsigned long)h, (unsigned long)hd);
        h = h + wz + 1;
        if (h >= f)
            caml_fatal_error("verified gen GC: VERGC_FF: no block holds the major field "
                             "%#lx", (unsigned long)a);
        bm_record_hdr(h, *(const uint64_t *)(uintptr_t)(zero_addr + 8 * h) >> 10);
    }
}

/* VERGC_CHECK_HEAP=1: the block found is a recorded block (its header's
 * bit is set) that holds the field (its header is not free, nor Infix_tag,
 * and the field is one of its fields), and it is not a no-scan block (the
 * trusted rule that lets ff_record_promoted skip them). */
static uint64_t stat_check_fields = 0;

static void ff_check_field(uint64_t a, uint64_t obj) {
    uint64_t hd = *(const uint64_t *)(uintptr_t)(obj - 8);
    uint64_t wz = hd >> 10;
    uint64_t h = ff_word_index(obj) - 1;
    if (!((ff_bm[h >> 6] >> (h & 63)) & 1))
        caml_fatal_error("verified gen GC: VERGC_FF heap check: field %#lx: the lookup "
                         "found no recorded block (block %#lx header %#lx)",
                         (unsigned long)a, (unsigned long)obj, (unsigned long)hd);
    if (Tag_hd(hd) >= No_scan_tag)
        caml_fatal_error("verified gen GC: VERGC_FF heap check: write to field %#lx of a "
                         "no-scan block %#lx (header %#lx)", (unsigned long)a,
                         (unsigned long)obj, (unsigned long)hd);
    if (((hd >> 8) & 3) == 2 || a < obj || a >= obj + wz * 8 || (a - obj) % 8 != 0 ||
        Tag_hd(hd) == Infix_tag)
        caml_fatal_error("verified gen GC: VERGC_FF heap check: field %#lx, block %#lx "
                         "header %#lx", (unsigned long)a, (unsigned long)obj,
                         (unsigned long)hd);
    stat_check_fields++;
}

/* The blocks the minor collection just promoted, recorded, and their words
 * counted (alloc_gen.c's promoted_words, in the same pass): each entry of
 * the forwarding array below fsz (the nursery, or native code's window, in
 * words; minor_rt zeroed that much) is the major copy of the nursery block
 * at that index; an entry whose header is Infix_tag is an interior pointer
 * into a closure recorded under its parent.  A no-scan copy is counted but
 * not recorded: the program never writes one (trusted; checked by
 * VERGC_CHECK_HEAP=1 at every write).  Run right after minor_rt,
 * before anything sweeps, so the copies' headers are intact. */
static uint64_t ff_record_promoted(const uint64_t *fa) {
    size_t n = GC_Impl_Pages_TopMinor_fsz;
    uint64_t words = 0;
    for (size_t i = 1; i < n; i++) {
        uint64_t fwd = fa[i];
        if (fwd == 0) continue;
        header_t hd = *(const header_t *)(uintptr_t)(fwd - 8);
        if (Tag_hd(hd) == Infix_tag) continue;
        words += Whsize_hd(hd);
        if (Tag_hd(hd) >= No_scan_tag) { fm_noscan += (uint64_t)ff_stats; continue; }
        bm_record_hdr(ff_word_index(fwd) - 1, Wosize_hd(hd));
        fm_blocks += (uint64_t)ff_stats;
    }
    return words;
}

/* VERGC_MAJOR_STATS=1: vergc_ff_minor's phases, lap by lap -- the young
 * roots' selection, minor_rt, their write-back, ff_record_promoted -- with
 * the forwarding entries minor_rt zeroed (fsz) and the blocks recorded.
 * Printed as vergc-ff-minor: the count, each phase's mean in
 * microseconds, then fsz, the blocks recorded, the remembered table's
 * entries and the no-scan blocks promoted (not recorded), a collection. */
static inline uint64_t ff_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static void print_ff_stats(void) {
    fprintf(stderr, "vergc-ff: table_cap=%lu checked_fields=%lu\n",
            (unsigned long)ff_c.tcap, (unsigned long)stat_check_fields);
    double n = fm_n ? (double)fm_n : 1.0;
    fprintf(stderr, "vergc-ff-minor: n=%lu select=%.1f minor_rt=%.1f writeback=%.1f "
            "record=%.1f fsz=%.0f blocks=%.0f table=%.0f noscan=%.0f\n", (unsigned long)fm_n,
            (double)fm_select / n / 1000.0, (double)fm_minor_rt / n / 1000.0,
            (double)fm_writeback / n / 1000.0, (double)fm_record / n / 1000.0,
            (double)fm_fsz / n, (double)fm_blocks / n, (double)fm_tn / n,
            (double)fm_noscan / n);
}

/* --- Start-up --- */

/* After ensure_heap has set up gc_gen_heap (the major heap calloc'd and
 * untouched, the nursery, the mark cells) and krmlinit_globals: the table,
 * the block map, then init_rt (proved; its precondition, a zero heap, is
 * the trusted part). */
void vergc_ff_init(void) {
    ff_heap_check = env_on("VERGC_CHECK_HEAP");
    ff_c.tcap = FF_TBL0;
    ff_c.tb = (uint64_t *)calloc(ff_c.tcap, sizeof(uint64_t));
    ff_c.tn = (size_t *)calloc(1, sizeof(size_t));
    ff_rt_threshold = (size_t)(Caml_state->_minor_heap_wsz / 8);
    vergc_ff_sync_heap();
    ff_heap_words = (heap_size_u64 - zero_addr) / 8;
    size_t cards = (size_t)(ff_heap_words / 64 + 1);
    ff_bm = (uint64_t *)calloc(cards, sizeof(uint64_t));
    ff_bot = (uint64_t *)calloc(cards, sizeof(uint64_t));
    if (!ff_c.tb || !ff_c.tn || !ff_bm || !ff_bot)
        caml_fatal_error("verified gen GC: cannot allocate the VERGC_FF state");
    /* GC.Gen.Base.max_young_wosize is abstract (GC.Gen.Base.fsti): the
     * proofs use only n >= 1 and (n + 1) * 8 <= minor_heap_size, and the
     * extracted global holds the spec's 128.  yallocg refuses a larger
     * young block, and OCaml's young blocks go up to Max_young_wosize (256),
     * so, as minor_heap_size_u64 is, it is set from the runtime (trusted,
     * like the nursery's size): ensure_heap keeps the nursery, and native
     * code's window (VERGC_WINDOW_MIN), at least (Max_young_wosize + 1) * 8
     * bytes. */
    if ((uint64_t)(Max_young_wosize + 1) * 8 > minor_heap_size_u64)
        caml_fatal_error("verified gen GC: VERGC_FF: nursery smaller than Max_young_wosize");
    max_young_wosize_u64 = (uint64_t)Max_young_wosize;
    GC_Impl_FFRt_init_rt(ff_c);
    ff_stats = env_on("VERGC_MAJOR_STATS");
    if (ff_stats) atexit(print_ff_stats);
}

/* --- Allocation --- */

/* A major allocation: alloc_rt, every field Val_unit; 0 when no room. */
uint64_t vergc_ff_alloc(uint64_t wosize, uint64_t tag) {
    uint64_t o = GC_Impl_FFRt_alloc_rt(ff_c, wosize, tag, (uint64_t)Val_unit);
    if (o != 0) bm_record_hdr(ff_word_index(o) - 1, wosize);
    return o;
}

/* A young allocation (bytecode's slow path, room checked by the caller):
 * yallocg, every field Val_unit; the offset of the first field. */
static uint64_t ff_unit_fill[Max_young_wosize];
static int      ff_unit_fill_ready = 0;

uint64_t vergc_ff_yalloc(uint64_t wosize, uint64_t tag) {
    if (!ff_unit_fill_ready) {
        for (size_t i = 0; i < (size_t)Max_young_wosize; i++) ff_unit_fill[i] = (uint64_t)Val_unit;
        ff_unit_fill_ready = 1;
    }
    return GC_Impl_FFGen_yallocg(ff_c, wosize, tag, ff_unit_fill);
}

/* --- The barrier --- */

/* The table is full: one twice its size (grow_rt copies it; the old one is
 * the bridge's again). */
static void ff_grow_table(void) {
    size_t ncap = ff_c.tcap * 2;
    uint64_t *nt = (uint64_t *)malloc(ncap * sizeof(uint64_t));
    uint64_t *old = ff_c.tb;
    if (!nt) caml_fatal_error("verified gen GC: cannot grow the VERGC_FF remembered table");
    GC_Impl_FFGen_gcs c = GC_Impl_FFRt_grow_rt(ff_c, nt, ncap);
    ff_c.tb = c.tb;
    ff_c.tcap = c.tcap;
    free(old);
}

/* The remembered table's threshold, as mode 0 has it (Fix B, §18.31).
 * In mode 0, caml_modify fills caml_ref_table: 4.14's realloc_generic_table
 * allocates it at the first entry with size minor_heap_wsz / 8 and limit
 * = threshold; the entry made when it already holds size entries finds
 * limit == threshold, requests a minor collection and sets limit = end.
 * This runtime replaces caml_empty_minor_heap, so 4.14's clear_table
 * (limit = threshold) never runs: alloc_gen.c resets only ptr after a
 * minor collection, limit stays past the threshold, and every later fill
 * grows the table without a request.  So mode 0 requests once per run, at
 * the first time the table, since the last minor collection, holds more
 * than minor_heap_wsz / 8 slots.  The same here, with FFGen's table (tn
 * counts it from the last minor collection, minor_run resets it): once
 * per run, when tn first exceeds minor_heap_wsz / 8 (_minor_heap_wsz is
 * set once, before vergc_ff_init).  Only when the program will next poll
 * does the collection run; the table keeps growing until then (grow_rt).
 * ff_rt_threshold and ff_rt_crossed are declared with ff_c. */

static void ff_rt_cross(void) {
    ff_rt_crossed = 1;
    CAML_EV_COUNTER (EV_C_REQUEST_MINOR_REALLOC_REF_TABLE, 1);
    caml_gc_message (0x08, "ref_table threshold crossed\n");
    caml_request_minor_gc ();
}

/* caml_modify / caml_initialize of a major field: writegr, given the
 * state's address (the old value darkened while marking, the value stored,
 * the slot remembered in the state's table when the block is scannable,
 * the value young and the old one not).  writegr does nothing and returns
 * false only when the table is full: then it grows and writegr runs
 * again.  caml_ref_table is not used
 * for a major slot: returns 0. */
int vergc_ff_write(value *fp, value val) {
    uint64_t a = (uint64_t)(uintptr_t)fp;
    uint64_t obj = ff_block_of(a);
    if (__builtin_expect(ff_heap_check, 0)) { ff_check_field(a, obj); ff_check_sync(); }
    while (!GC_Impl_FFGen_writegr(&ff_c, obj, (a - obj) / 8, (uint64_t)val))
        ff_grow_table();
    if (!ff_rt_crossed && *ff_c.tn > ff_rt_threshold) ff_rt_cross();
    return 0;
}

/* --- Collections --- */

/* The young roots of one collection (offsets, in caml_do_roots' order)
 * and their slots; the major roots of a full collection. */
static uint64_t *py_vals;
static value   **py_locs;
static size_t    py_cap;
static uint64_t *pm_vals;
static size_t    pm_cap;

static void py_reserve(size_t n) {
    if (n <= py_cap) return;
    size_t cap = py_cap == 0 ? 1024 : py_cap;
    while (cap < n) cap *= 2;
    py_vals = (uint64_t *)realloc(py_vals, cap * sizeof(uint64_t));
    py_locs = (value **)realloc(py_locs, cap * sizeof(value *));
    if (!py_vals || !py_locs) caml_fatal_error("verified gen GC: cannot grow the young roots");
    py_cap = cap;
}

/* The minor collection, the roots gathered by alloc_gen.c (nursery blocks as
 * offsets; every slot known: caml_do_roots' and caml_ref_table's): minor_rt
 * on the young ones, written back to their slots in order, and the blocks
 * it promoted recorded in the block map and counted (*promoted, in words).
 * minor_rt zeroes the forwarding array itself (TopMinor.zero_fwd; alloc_gen.c
 * does not, in this mode).  False is the model's OutOfRoom. */
bool vergc_ff_minor(const uint64_t *roots, value *const *locs, size_t n,
                    uint64_t *fa, uint64_t *q, uint64_t *promoted) {
    size_t k0 = 0;
    uint64_t t0 = ff_stats ? ff_now_ns() : 0, t1 = 0, t2 = 0, t3 = 0;
    py_reserve(n + 1);
    for (size_t i = 0; i < n; i++) {
        if (roots[i] < minor_heap_size_u64) {
            if (locs[i] == NULL)
                caml_fatal_error("verified gen GC: VERGC_FF: a young root with no slot");
            py_vals[k0] = roots[i];
            py_locs[k0] = locs[i];
            k0++;
        }
    }
    if (ff_stats) { t1 = ff_now_ns(); fm_tn += *ff_c.tn; }
    bool ok = GC_Impl_FFRt_minor_rt(ff_c, fa, q, py_vals, k0);
    if (!ok) return ok;
    if (ff_stats) t2 = ff_now_ns();
    for (size_t i = 0; i < k0; i++) *py_locs[i] = (value)(uintptr_t)py_vals[i];
    if (ff_stats) t3 = ff_now_ns();
    *promoted = ff_record_promoted(fa);
    if (ff_stats) {
        uint64_t t4 = ff_now_ns();
        fm_n++;
        fm_select += t1 - t0; fm_minor_rt += t2 - t1;
        fm_writeback += t3 - t2; fm_record += t4 - t3;
        fm_fsz += GC_Impl_Pages_TopMinor_fsz;
    }
    return ok;
}

/* A whole collection (stw), the roots gathered: the minor collection
 * (vergc_ff_minor, which counts the words promoted), then full_rt on the
 * empty nursery and the major roots (every root that is now a block of the
 * major heap): its own minor collection of the empty nursery, start,
 * marking and the sweep to their ends. */
/* The major roots, read through their locations after the minor collection
 * (a young root's slot now holds its promoted copy): the roots that are
 * major blocks (Gl.mr_ok); the others (immediates, static data) are not the
 * collector's. */
static size_t ff_major_roots(value *const *locs, size_t n) {
    if (pm_cap < n + 1) {
        pm_cap = n + 1;
        pm_vals = (uint64_t *)realloc(pm_vals, pm_cap * sizeof(uint64_t));
        if (!pm_vals) caml_fatal_error("verified gen GC: cannot grow the major roots");
    }
    size_t km = 0;
    for (size_t i = 0; i < n; i++) {
        if (locs[i] == NULL)
            caml_fatal_error("verified gen GC: VERGC_FF: a root without its location");
        uint64_t v = (uint64_t)*locs[i];
        if (v >= zero_addr + 8 && v < heap_size_u64 && v % 8 == 0) pm_vals[km++] = v;
    }
    return km;
}

/* start_rt (finish = 0) or full_rt (finish = 1) on the major roots, the
 * nursery empty (a minor collection has just run, and counted what it
 * promoted: nothing reads the forwarding array afterwards).  Both begin with
 * a minor collection of the empty nursery. */
size_t vergc_ff_last_roots = 0;

static bool ff_start(value *const *locs, size_t n, uint64_t *fa, uint64_t *q, int finish) {
    size_t km = ff_major_roots(locs, n);
    vergc_ff_last_roots = km;
    uint64_t no_young = 0;
    return finish
        ? GC_Impl_FFRt_full_rt(ff_c, fa, q, &no_young, 0, pm_vals, km)
        : GC_Impl_FFRt_start_rt(ff_c, fa, q, &no_young, 0, pm_vals, km);
}

/* Incremental (D5): the start of a cycle, right after a minor collection
 * (alloc_gen.c's start_major_cycle), on that collection's roots. */
bool vergc_ff_start(value *const *locs, size_t n, uint64_t *fa, uint64_t *q) {
    return ff_start(locs, n, fa, q, 0);
}

/* Incremental (D5): one slice of `budget` words, as GC.Gen.Impl.major_slice
 * in mode 0: marking, sliceg (the phase becomes Sweeping when the marking
 * ends; the slice still reports not idle); sweeping, sweep_rt.  Returns
 * whether the collector is idle afterwards. */
bool vergc_ff_slice(uint64_t budget) {
    uint64_t k = GC_Impl_FFRt_phase_rt(ff_c);
    if (k == 0) return true;
    if (k >= 2) { (void)GC_Impl_FFGen_sliceg(ff_c, budget); return false; }
    return GC_Impl_FFRt_sweep_rt(ff_c, budget);
}

bool vergc_ff_full(const uint64_t *roots, value *const *locs, size_t n,
                   uint64_t *fa, uint64_t *q, uint64_t *promoted) {
    if (!vergc_ff_minor(roots, locs, n, fa, q, promoted)) return false;
    return ff_start(locs, n, fa, q, 1);
}
