/* alloc_gen.c — Bridge between OCaml 4.14 runtime and the verified
 *               generational GC (Cheney minor + mark-and-sweep major).
 *
 * Provides:
 *   verified_allocate_minor(wosize, tag) — slow path for Alloc_small
 *   verified_allocate(wosize, tag)       — major/shared allocation path
 *   caml_trigger_verified_gc(unit)    — OCaml-callable full GC trigger
 *
 * Uses, from GC_Gen_Impl.c (GC.Gen.Impl, shaped like OCaml 4.14's
 * runtime/major_gc.c):
 *   minor_alloc()   — bump allocation in the minor heap
 *   allocate()      — free-list allocation in the major heap, at the phase
 *   minor_collect() — the minor collection (Cheney BFS + ref_table rewrite),
 *                     at any phase
 *   start_cycle()   — start a major cycle, idle and with the nursery empty:
 *                     darken the roots onto the persistent mark stack; the
 *                     phase becomes Marking (4.14's start_cycle)
 *   major_slice()   — one slice of the cycle (a budget in words): a mark
 *                     slice while marking (Sweeping once nothing is grey),
 *                     a sweep slice while sweeping; returns whether the
 *                     collector is idle again
 *                     (4.14's caml_major_collection_slice)
 *   full_gc()       — a whole collection: minor_collect, start_cycle, then
 *                     major_slice with an unbounded budget until idle (one
 *                     slice marks, one sweeps).  With VERGC_MINOR=ff or
 *                     compare the bridge runs those steps itself
 *                     (do_full_gc_stw), so that the minor collection is the
 *                     one VERGC_MINOR chooses.
 * and, from GC.Impl.FFMinorGen (design doc §18.20):
 *   GC_Impl_FFMinorGen_minor_collect() — our first-fit minor collection
 *                     (GC.Impl.FFMinor: exactly the model's), with akhil's
 *                     minor_collect contract plus first-fit's invariant
 *                     (FFWrite.fshape) before and after
 *
 * Minor collection (VERGC_MINOR, read once at start-up):
 *   akhil (default) — minor_collect
 *   ff              — GC_Impl_FFMinorGen_minor_collect.  Its extra
 *     precondition, first-fit's invariant, is a trusted condition of this
 *     bridge (design doc §18.5): every block in use has a field, and, idle,
 *     no two adjacent free blocks.  VERGC_CHECK_HEAP=1 checks it.
 *   compare         — both, on the same input (akhil's first, then the
 *     input restored and ours), aborting unless the results are the same
 *     (flag, major heap, free-list head, phase record, nursery, roots,
 *     forwarding array); ours is kept.  Testing only: it copies the heap
 *     twice per collection.
 * VERGC_MINOR_STATS=1 prints at exit the minor collections' pauses
 * ("vergc-minor:"): the verified call alone and the whole minor collection.
 *
 * Allocator (VERGC_ALLOC, read once at start-up):
 *   firstfit (default) — everything above.
 *   pages — the page allocator, driven only through the wrappers of
 *     GC.Impl.Pages.TopMark and GC.Impl.Pages.TopRt (design doc §18.22,
 *     §18.23), whose precondition and postcondition are the same
 *     representation (TopMark.crep3: the code's state is the model's
 *     configuration after the events so far), so the page invariant at
 *     every step is proved, not a condition of this bridge.  Both major
 *     modes: stw, and VERGC_MAJOR=incremental (start3, slice3, sweep_rt:
 *     "Pages mode, incremental" below); only VERGC_FF=1 with pages is
 *     refused (refuse_mode_combinations).  The heap is laid out as pages
 *     by init_rt; every major allocation is
 *     alloc_rt (fields filled with Val_unit); caml_modify and
 *     caml_initialize on a major slot are write3, which keeps its own
 *     remembered table (grown by grow_rt when full), so in this mode
 *     caml_ref_table holds only slots outside both heaps; a minor
 *     collection is minor_rt, which returns the rewritten young roots; a
 *     full collection is minor_rt then full_rt (the minor collection on the
 *     empty nursery, start, mark, sweep).  What the bridge still owes
 *     (trusted) is listed at "Pages mode" below.
 *   VERGC_MINOR in pages mode: pages (default) — minor_rt, as above;
 *     akhil — TEST ONLY, UNVERIFIED: akhil's minor_collect with its
 *     `allocate` sent to the page allocator (the build's hooked copy,
 *     pages/hook_allocate.py), the reference the pages collection is
 *     compared with; compare — TEST ONLY: both on the same input, aborting
 *     unless the results are the same; ours is kept.
 *
 * Major mode (VERGC_MAJOR, read once at start-up; VERGC_SWEEP is an alias,
 * VERGC_MAJOR wins when both are set):
 *   stw (default) — every major collection is full_gc: the cycle runs to its
 *     end at once.  It runs where 4.14's incremental cycle would have ended:
 *     the bridge keeps 4.14's pacing sum (P, from the words promoted or
 *     allocated directly, on a model of 4.14's heap size: see "4.14's heap,
 *     modelled" below) and collects once P reaches a whole cycle's work; and,
 *     as a safety net for the fixed heap, once the words in use (what the last
 *     collection marked, plus what was promoted or allocated directly since)
 *     and the room for the next two promotions would not fit in the heap.
 *   incremental   — 4.14's rhythm: the cycle runs in slices, marking and then
 *     sweeping, with the program running in between.  After every minor
 *     collection: at Idle, start_cycle (4.14 starts a cycle at the first slice
 *     after the last one ended, so cycles run back to back; the nursery is
 *     empty there, as start_cycle needs); otherwise one major_slice, whose
 *     budget the pacing computes (see "Pacing" below).  Mid-cycle, memory
 *     pressure makes the slices bigger, it never finishes the cycle.
 *     Finishing a cycle (4.14's
 *     caml_finish_major_cycle: major_slice with an unbounded budget until
 *     idle, finish_cycle_now) happens only where the program needs a
 *     finished cycle or memory now: a full collection (Gc.full_major & co.,
 *     the second step of the allocation failure ladder), a failed major
 *     allocation mid-cycle (finish, retry; then a full collection, retry;
 *     then Out_of_memory), and a minor collection mid-cycle that might not
 *     find room to promote into.
 *
 * The trusted obligations GC.Gen.Impl lists, and how this bridge
 * meets them (see also OCAML_INTEGRATION.md):
 *   - fresh objects are initialised before the next collector call: OCaml's
 *     caml_alloc_shr callers initialise every field (caml_initialize, or raw
 *     stores of values the program holds) before they allocate again, as
 *     stock requires.  While marking the block is black (the allocation
 *     colour), and its fields are only bound once initialised
 *     (GC.Gen.MarkPhase.Alloc);
 *   - field writes go through caml_modify / caml_initialize, whose barrier
 *     fills caml_ref_table, the remembered set handed to every minor
 *     collection, and darkens the old value while marking;
 *   - the minor collection's arguments: the forwarding array is zeroed before
 *     every call (by the bridge; in pages mode with VERGC_MINOR=pages by the
 *     wrappers themselves, TopMinor.zero_fwd), the remembered set is
 *     caml_ref_table (reset after every minor collection, so it never names
 *     a slot in an object that was unreachable when marking ended), its
 *     targets are added to the roots;
 *   - while marking, every white object the program holds is one the marker
 *     will reach: the roots are darkened at once by start_cycle, and the
 *     program only obtains values by allocating (black) or loading fields of
 *     what it holds (OCaml's type safety, as 4.14 relies on);
 *   - gc_gen_heap.phase_ref is written only by the extracted collector; this
 *     file only reads it (vergc_phase, vergc_allocation_color).
 *
 * NULL-base trick (major heap only):
 *   major.data = NULL so that byte offsets become absolute virtual addresses.
 *   Patches to GC_Gen_Impl.c:
 *     1. zero_addr       — non-static, set to heap_base absolute address
 *     2. is_pointer      — lower-bound check (v >= zero_addr + 8)
 *     3. update_all_objects — start at zero_addr instead of 0
 *     4. rescan_heap_impl  — start at zero_addr instead of 0
 *     5. is_valid_fp      — use zero_addr for lower bound
 *
 * Minor heap:
 *   Uses a real data pointer (minor.data = calloc'd buffer).
 *   Minor offsets are 0-based.  The bridge translates between absolute
 *   OCaml pointers and minor offsets at allocation and collection boundaries.
 *
 * Inter-generational pointers:
 *   Uses OCaml's caml_ref_table (populated by caml_modify).  Before minor
 *   collection, the bridge translates ref_table entries from absolute minor
 *   pointers to minor offsets in-place.  minor_collect rewrites those
 *   slots to major addresses (absolute with NULL-base).
 */

#include "GC_Gen_Impl.h"
#include "internal/GC_Gen_Impl.h"
#include "internal/GC_Gen_Base_GC_Spec_GC_Lib_Header_GC_Lib_Address.h"
#include "krmlinit.h"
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
#include "../caml/roots.h"
#include "../caml/minor_gc.h"  /* for struct caml_ref_table */
#include "../caml/domain_state.h"  /* for Caml_state */
#include "../caml/signals.h" /* for caml_update_young_limit */
#include "../caml/address_class.h" /* for In_heap, caml_page_table_add */
#include "../caml/memprof.h" /* for caml_memprof_renew_minor_sample */
#include "../caml/gc.h"      /* for Caml_white, Caml_black */
#include "../caml/major_gc.h" /* for caml_allocated_words, caml_major_window,
                                 caml_dependent_*, caml_extra_heap_resources */
#include "../caml/startup_aux.h" /* for caml_init_heap_wsz */

/* 4.14's pacing parameters, which Gc.set and OCAMLRUNPARAM set as usual:
 * caml_percent_free (space_overhead, `o`) and caml_major_window (`w`). */
extern uintnat caml_percent_free;
extern uintnat caml_major_heap_increment;  /* `i`, 4.14's heap increment (major_gc.c) */

/* --- Patched externs from GC_Gen_Impl.c --- */
#include "GC_Spec_ZeroAddr.h"  /* zero_addr, heap_size_u64 */
#include "profiling_counters.h"
#include "ff_bridge.h"   /* VERGC_FF=1: the FFGen route (ff_bridge.c) */
extern size_t queue_size_sz;

/* --- Globals --- */
/* The collector's record.  Not static: the patched caml_modify and
 * caml_initialize (runtime/memory.c) pass its address to the extracted
 * barrier directly. */
gen_heap_t          gc_gen_heap;
/* Pages mode: the pages collector's state (GC.Impl.Pages.TopMark.pcs),
 * passed by value to every wrapper but the barrier; see "Pages mode" below. */
static GC_Impl_Pages_TopMark_pcs vergc_pc;
/* Its nursery record is gc_gen_heap.minor: after every change to that. */
static inline void pages_sync_nursery(void) { vergc_pc.mh = gc_gen_heap.minor; }
static void pages_init(void);
static void barrier_stats_init(void);   /* VERGC_BARRIER_STATS (measurement) */
static int  pages_room_low(uint64_t bump);
static void pages_room_for_alloc(uint64_t wh);  /* before a direct major allocation */
static int  pages_start_full(void);             /* before a cycle starts */
static void pages_cycle_ended(void);
static void pages_start_cycle(void);            /* incremental: start3 */
static int  pages_major_slice(uint64_t budget); /* incremental: slice3 / sweep_rt */
static uint64_t    *gc_fwd_arr;
static uint64_t    *gc_queue;         /* BFS queue for Cheney promotion (heap-allocated) */
static uint8_t     *minor_base;      /* absolute address of minor heap buffer */
static uint8_t     *nursery_data;    /* the whole nursery, as ensure_heap made it */
static uint64_t     nursery_bytes;   /*   (minor_base and minor_heap_size_u64
                                      *    differ only during a native window) */
static int          heap_initialized = 0;
static uint64_t    *minor_snapshot;   /* do_full_gc, stw (akhil's full_gc): minor heap before full_gc */

/* Inline minor-allocation fast-path state for Alloc_small_aux (memory.h).
 * The fast path reserves bytes by updating the same verified bump counter;
 * collections and heap initialization still go through verified_allocate_minor(). */
uint64_t *vergc_minor_bump_ref;
uint8_t  *vergc_minor_base;
uint64_t  vergc_minor_size;

uintnat vergc_minor_words_current(void) {
    if (!heap_initialized || gc_gen_heap.minor.bump_ref == NULL) return 0;
    return (uintnat)(*gc_gen_heap.minor.bump_ref / sizeof(value));
}

/* Root scanning: parallel arrays for roots and writeback locations */
/* Roots and remembered slots of one minor collection.  They grow as needed
 * (doubling from 256K): a deep stack can hold more pointer slots than any
 * fixed bound (issue #41: Sandmark's stacks and lazylist had 268K-304K stack
 * roots), and a program that stores young values into many major blocks
 * between two minor collections (tests/regression/pr7718: 10,000 arrays of
 * 257 young pointers) has that many remembered slots; a fixed 256K was a
 * fatal error.  The collector takes any root count: start_cycle darkens the
 * roots onto the persistent mark stack and raises its overflow flag when
 * they do not fit, and the mark slices then rescan the heap. */
#define INIT_ROOTS  (1 << 18)
static uint64_t   *root_values;
static value     **root_locs;
static size_t      root_count;
static size_t      root_cap;

static void root_reserve(void) {
    if (root_count < root_cap) return;
    size_t cap = root_cap == 0 ? INIT_ROOTS : root_cap * 2;
    uint64_t *v = (uint64_t *)realloc(root_values, cap * sizeof(uint64_t));
    if (v == NULL) caml_fatal_error("verified gen GC: cannot grow the root buffer");
    root_values = v;
    value **l = (value **)realloc(root_locs, cap * sizeof(value *));
    if (l == NULL) caml_fatal_error("verified gen GC: cannot grow the root buffer");
    root_locs = l;
    root_cap = cap;
}

/* stw: words promoted (the minor collections' exact count) or allocated
 * directly in the major heap (verified_allocate) since the last major
 * collection.  With stw_live, it bounds the words in use: when those would
 * not leave room for two promotions, a full collection runs (do_minor_gc), so
 * that promotion never finds the heap full.  (It used to count each
 * minor collection's whole nursery, not what it promoted, so that a program
 * whose young objects all died still ran a full collection every few minor
 * collections.) */
static uint64_t   stw_since = 0;
static int        in_full_gc = 0;  /* re-entrancy guard */

/* The size 4.14's heap would have, in words (see "4.14's heap, modelled"). */
static uint64_t   model_heap = 0;

/* The mark counter: the words the mark slices blackened since start_cycle
 * (GC.Gen.Impl.gen_heap_t.mark_words; start_cycle zeroes it).  Read when
 * marking ends, for the statistics and the live-words estimate. */
static uint64_t *mark_words_ref;
#define VERGC_SET_MARK_WORDS(p) (mark_words_ref = (p), gc_gen_heap.mark_words = (p))

/* --- Major mode (VERGC_MAJOR), pacing and statistics --- */

static int        major_incremental = 0;    /* VERGC_MAJOR=incremental */

/* Pacing knobs (incremental mode; see "Pacing" below):
 *   VERGC_SLICE_WORDS      — a fixed budget for every automatic slice, in
 *                            place of the computed one (testing: tiny slices).
 *                            0 (default): computed.
 *   VERGC_SLICE_MIN_WORDS  — the least budget of a slice that has work to do
 *                            (default 1: 4.14 has no floor; a slice with no
 *                            work to do is skipped, as 4.14 does none);
 *                            VERGC_SWEEP_MIN_WORDS is an alias. */
static uint64_t   slice_words_fixed = 0;
static uint64_t   slice_min_words = 1;

/* Statistics, printed at exit with VERGC_MAJOR_STATS=1 (alias
 * VERGC_SWEEP_STATS). */
static int        stats_enabled = 0;
static uint64_t   stat_cycles = 0;          /* major cycles started (start_cycle or full_gc) */
static uint64_t   stat_cycles_done = 0;     /* cycles whose sweep reached the end of the heap */
static uint64_t   stat_mark_slices = 0;     /* budgeted major_slice calls that started marking */
static uint64_t   stat_sweep_slices = 0;    /* budgeted major_slice calls that started sweeping */
static uint64_t   stat_marks_spanned = 0;   /* cycles whose marking took more than one slice */
static uint64_t   stat_words_marked = 0;    /* words blackened by the mark slices (the mark counter) */
static uint64_t   stat_words_swept = 0;     /* words the sweep cursor moved over, in slices and finishes */
/* Finishing a cycle early (incremental): a cycle in progress run to its end
 * at once, by reason. */
static uint64_t   stat_finish_full = 0;     /* before a full collection */
static uint64_t   stat_finish_alloc = 0;    /* on a failed major allocation */
static uint64_t   stat_finish_promote = 0;  /* before a minor collection, for room to promote */
static uint64_t   stat_finish_mid_mark = 0; /* of those, finishes that started while marking */
/* Whole collections (stw: every major collection), by reason. */
static uint64_t   stat_full_explicit = 0;   /* Gc.full_major, Gc.major, Gc.compact, policy change */
static uint64_t   stat_full_alloc = 0;      /* a failed major allocation (after finishing) */
static uint64_t   stat_full_paced = 0;      /* stw: 4.14's cycle would have ended (the pacing) */
static uint64_t   stat_full_room = 0;       /* stw: the room safety net */
static uint64_t   stat_full_other = 0;      /* caml_trigger_verified_gc */
static uint64_t   stat_trigger_minor = 0;   /* cycles started after a minor collection (back to back) */
static uint64_t   stat_trigger_alloc = 0;   /* cycles started by direct major allocation at Idle */
static uint64_t   stat_trigger_heap = 0;    /* cycles started by the heap-fraction safety net */
static uint64_t   stat_trigger_explicit = 0;/* cycles started by Gc.major_slice at Idle */
static uint64_t   stat_minor_mid_mark = 0;  /* minor collections while marking */
static uint64_t   stat_minor_mid_sweep = 0; /* minor collections while sweeping */
static uint64_t   stat_minor_idle = 0;      /* minor collections at Idle (incremental) */
static uint64_t   stat_alloc_mid_mark = 0;  /* major allocations while marking */
static uint64_t   stat_alloc_mid_sweep = 0; /* major allocations while sweeping */
static uint64_t   stat_modify_mid_mark = 0; /* barrier calls on major slots while marking */
static uint64_t   stat_barrier_darken = 0;  /* of those, the ones that pushed or raised the overflow flag */
static uint64_t   stat_overflows = 0;       /* times the overflow flag was found newly raised */
static uint64_t   stat_rescans = 0;         /* rescans of the heap started by the mark slices */

/* Pause times (CLOCK_MONOTONIC, measured only with statistics on). */
typedef struct { uint64_t n, total_ns, max_ns; } pause_stat;
static pause_stat pause_minor, pause_start, pause_mark, pause_sweep, pause_finish, pause_full;

/* VERGC_MINOR: which verified minor collection runs (see the top of this
 * file), and its timers, on with VERGC_MINOR_STATS or VERGC_MAJOR_STATS:
 * pause_mcall the verified call alone (every minor collection, the ones of
 * full collections included), pause_minor the whole minor collection (root
 * gathering to write-back; not those of stw full collections, which
 * pause_full counts). */
enum { MINOR_AKHIL = 0, MINOR_FF = 1, MINOR_COMPARE = 2, MINOR_PAGES = 3 };
static int        minor_mode = MINOR_AKHIL;

/* VERGC_ALLOC=pages (see the top of this file and "Pages mode" below). */
static int        alloc_pages = 0;
/* Up only while akhil's minor_collect runs on the pages heap (VERGC_MINOR=
 * akhil|compare in pages mode, TEST ONLY): the hooked `allocate`
 * (pages/hook_allocate.py) then sends promotions to the page allocator. */
int               vergc_akhil_pages_active = 0;
static int        minor_stats = 0;     /* VERGC_MINOR_STATS */
static int        time_minor = 0;      /* minor_stats || stats_enabled */
static pause_stat pause_mcall;
static uint64_t   stat_mcall_promoted = 0;  /* words promoted, all minor collections */
static uint64_t   stat_compares = 0;        /* VERGC_MINOR=compare: collections compared */

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

static inline void pause_add(pause_stat *p, uint64_t ns) {
    p->n++;
    p->total_ns += ns;
    if (ns > p->max_ns) p->max_ns = ns;
}

/* minor_base_addr is defined in the extracted GC_Gen_Base module.
 * We set it at runtime to the actual minor heap buffer address so that
 * the verified to_minor_offset_u64 can translate absolute→offset inline. */
extern uint64_t minor_base_addr;

/* The phases of do_minor_gc_core, timed with statistics on (lap by lap):
 * nursery_begin, root gathering, the forwarding array's zeroing, the
 * collection (minor_collect, or VERGC_FF=1's vergc_ff_minor, whose own split
 * ff_bridge.c prints), promoted_words, the roots' write-back and the
 * remembered set's reset with nursery_end.  Printed as vergc-minor-split:
 * the count, then each phase's mean in microseconds, then the words
 * promoted a collection. */
enum { MS_BEGIN, MS_ROOTS, MS_ZERO, MS_COLLECT, MS_COUNT, MS_WRITEBACK, MS_END, MS_N };
static const char *const ms_names[MS_N] =
    { "begin", "roots", "zero", "collect", "count", "writeback", "end" };
static uint64_t ms_n, ms_ns[MS_N], ms_promoted;
#define MS_LAP(i) do { if (stats_enabled) { uint64_t _u = now_ns(); \
                       ms_ns[i] += _u - ms_t; ms_t = _u; } } while (0)

static void print_minor_split(void) {
    fprintf(stderr, "vergc-minor-split: n=%lu", (unsigned long)ms_n);
    for (int i = 0; i < MS_N; i++)
        fprintf(stderr, " %s=%.1f", ms_names[i],
                ms_n ? (double)ms_ns[i] / (double)ms_n / 1000.0 : 0.0);
    fprintf(stderr, " promoted_words=%.0f\n",
            ms_n ? (double)ms_promoted / (double)ms_n : 0.0);
}

/* --- Major-cycle records and the heap census (VERGC_MAJOR_STATS=1;
 *     design doc §18.31, markbench's major gap) ---
 *
 * vergc-cycle: one line a cycle, at its end: its kind (stw-full, inc, or
 * inc-full: the cycle a full collection starts and finishes), the roots
 * darkened at its start, the words marked, the budgeted mark slices and
 * their budgets, the unbounded mark calls (a finish), and the time in mark
 * slices and sweep slices (a finish's included), in finishing, and (stw)
 * in the full collection; with
 * x*_ms, the time inside mark_slice, sweep_slice_impl and start_cycle,
 * which only a scratch build of the snapshot fills (vergc_mk_* below).
 *
 * vergc-mctx: at exit, by caller of the marking (1 a budgeted slice, 2 an
 * unbounded slice: finishing, or an incremental full collection, 3 a stw
 * full collection): calls, time, words marked, sweep calls and time.  Only
 * a scratch build of the snapshot, instrumented in mark_slice and
 * sweep_slice_impl, counts them; the tree's snapshot never does.
 *
 * vergc-heap (VERGC_HEAP_WALK=N as well): a census of the major heap after
 * every Nth minor collection (after its promotion) and at the end of every
 * cycle: blocks and their words, free blocks and words, the largest free
 * block, the free list's length, and, over the scannable blocks' fields
 * that point into the major heap, how far they point (within 64 bytes,
 * 4 KB, 64 KB, and the mean of log2 of the distance). */
int      vergc_mctx = 0;
int      vergc_xstats = 0;
uint64_t vergc_mk_ns[4], vergc_mk_calls[4], vergc_mk_words[4];
uint64_t vergc_sw_ns[4], vergc_sw_calls[4];
uint64_t vergc_sc_ns, vergc_sc_calls, vergc_sc_roots;

typedef struct {
    uint64_t roots, slices, budget, unbounded;
    uint64_t mark_ns, sweep_ns, finish_ns, full_ns;
    uint64_t xmk0, xsw0, xsc0;
} cycle_rec;
static cycle_rec cyc;
static uint64_t  cyc_n;
static int       cyc_full_inc = 0;    /* the cycle a full collection runs (incremental) */
static int       cyc_in_finish = 0;   /* inside finish_cycle_now */
static uint64_t  heap_walk_every = 0; /* VERGC_HEAP_WALK */
static uint64_t  heap_walk_minors = 0;

static uint64_t sum4(const uint64_t *a) { return a[0] + a[1] + a[2] + a[3]; }

static void cycle_rec_start(uint64_t roots) {
    memset(&cyc, 0, sizeof cyc);
    cyc.roots = roots;
    cyc.xmk0 = sum4(vergc_mk_ns);
    cyc.xsw0 = sum4(vergc_sw_ns);
    cyc.xsc0 = vergc_sc_ns;
}

static void cycle_rec_print(const char *kind, uint64_t marked) {
    if (!vergc_xstats) return;   /* (stats_enabled is off inside a finish) */
    fprintf(stderr, "vergc-cycle: n=%lu kind=%s roots=%lu marked=%lu slices=%lu budget=%lu "
            "unbounded=%lu mark_ms=%.3f sweep_ms=%.3f finish_ms=%.3f full_ms=%.3f "
            "xmark_ms=%.3f xsweep_ms=%.3f xstart_ms=%.3f\n",
            (unsigned long)++cyc_n, kind, (unsigned long)cyc.roots, (unsigned long)marked,
            (unsigned long)cyc.slices, (unsigned long)cyc.budget, (unsigned long)cyc.unbounded,
            cyc.mark_ns / 1e6, cyc.sweep_ns / 1e6, cyc.finish_ns / 1e6, cyc.full_ns / 1e6,
            (sum4(vergc_mk_ns) - cyc.xmk0) / 1e6, (sum4(vergc_sw_ns) - cyc.xsw0) / 1e6,
            (vergc_sc_ns - cyc.xsc0) / 1e6);
}

static void print_mctx(void) {
    if (sum4(vergc_mk_calls) == 0 && sum4(vergc_sw_calls) == 0) return;
    for (int k = 0; k < 4; k++)
        fprintf(stderr, "vergc-mctx: ctx=%d mark_calls=%lu mark_ms=%.3f mark_words=%lu "
                "sweep_calls=%lu sweep_ms=%.3f\n", k, (unsigned long)vergc_mk_calls[k],
                vergc_mk_ns[k] / 1e6, (unsigned long)vergc_mk_words[k],
                (unsigned long)vergc_sw_calls[k], vergc_sw_ns[k] / 1e6);
    fprintf(stderr, "vergc-mctx: start_calls=%lu start_ms=%.3f start_roots=%lu\n",
            (unsigned long)vergc_sc_calls, vergc_sc_ns / 1e6, (unsigned long)vergc_sc_roots);
}

/* The census of the major heap (see above), walked header by header from
 * zero_addr; the free list followed from its head. */
static void heap_census(const char *at) {
    uint64_t blocks = 0, words = 0, fblocks = 0, fwords = 0, maxfree = 0;
    uint64_t ptrs = 0, n64 = 0, n4k = 0, n64k = 0, fwdp = 0;
    /* two-field blocks whose second field points into the major heap (list
     * cells, in markbench): their number, how many point to a lower address,
     * how many have the same stride as their successor (a pattern the
     * hardware prefetcher follows), and how many point within 4 KB */
    uint64_t cells = 0, cdown = 0, csame = 0, cnear = 0, chead = 0;
    double lsum = 0.0;
    uint64_t h = zero_addr;
    while (h + 8 <= heap_size_u64) {
        uint64_t hd = *(const uint64_t *)(uintptr_t)h;
        uint64_t wz = hd >> 10;
        uint64_t col = (hd >> 8) & 3;
        uint64_t next = h + 8 * (wz + 1);
        if (next > heap_size_u64 || next <= h) break;
        if (col == 2) {
            fblocks++; fwords += wz + 1;
            if (wz + 1 > maxfree) maxfree = wz + 1;
        } else {
            blocks++; words += wz + 1;
            if ((hd & 0xff) == 0 && wz == 2) {
                uint64_t t = *(const uint64_t *)(uintptr_t)(h + 16);
                uint64_t o = h + 8;
                if (t >= zero_addr + 8 && t < heap_size_u64 && (t & 7) == 0) {
                    cells++;
                    if (t < o) cdown++;
                    uint64_t dd = t > o ? t - o : o - t;
                    if (dd < 4096) cnear++;
                    uint64_t t2 = *(const uint64_t *)(uintptr_t)(t + 8);
                    if (t2 - t == t - o) csame++;
                    uint64_t hv = *(const uint64_t *)(uintptr_t)o;
                    uint64_t hdd = hv > o ? hv - o : o - hv;
                    if (hdd < 4096) chead++;
                }
            }
            if ((hd & 0xff) < No_scan_tag) {
                for (uint64_t i = 1; i <= wz; i++) {
                    uint64_t fa = h + 8 * i;
                    uint64_t v = *(const uint64_t *)(uintptr_t)fa;
                    if (v < zero_addr + 8 || v >= heap_size_u64 || (v & 7) != 0) continue;
                    uint64_t d = v > fa ? v - fa : fa - v;
                    ptrs++;
                    if (v > fa) fwdp++;
                    if (d < 64) n64++;
                    if (d < 4096) n4k++;
                    if (d < 65536) n64k++;
                    lsum += d ? (double)(63 - __builtin_clzll(d)) : 0.0;
                }
            }
        }
        h = next;
    }
    uint64_t fl = 0, flw = 0;
    uint64_t fp = *gc_gen_heap.fp_ref;
    while (fp >= zero_addr + 8 && fp < heap_size_u64 && (fp & 7) == 0 && fl < 100000000) {
        fl++;
        flw += (*(const uint64_t *)(uintptr_t)(fp - 8) >> 10) + 1;
        fp = *(const uint64_t *)(uintptr_t)fp;
    }
    fprintf(stderr, "vergc-heap: at=%s minor=%lu phase=%lu blocks=%lu words=%lu free_blocks=%lu "
            "free_words=%lu max_free=%lu fl_len=%lu fl_words=%lu ptrs=%lu near64=%.4f "
            "near4k=%.4f near64k=%.4f forward=%.4f log2d=%.2f cells=%lu cdown=%.4f csame=%.4f "
            "cnear=%.4f chead=%.4f\n",
            at, (unsigned long)heap_walk_minors, (unsigned long)gc_gen_heap.phase_ref->ps_kind,
            (unsigned long)blocks, (unsigned long)words, (unsigned long)fblocks,
            (unsigned long)fwords, (unsigned long)maxfree, (unsigned long)fl, (unsigned long)flw,
            (unsigned long)ptrs, ptrs ? (double)n64 / ptrs : 0.0, ptrs ? (double)n4k / ptrs : 0.0,
            ptrs ? (double)n64k / ptrs : 0.0, ptrs ? (double)fwdp / ptrs : 0.0,
            ptrs ? lsum / ptrs : 0.0, (unsigned long)cells,
            cells ? (double)cdown / cells : 0.0, cells ? (double)csame / cells : 0.0,
            cells ? (double)cnear / cells : 0.0, cells ? (double)chead / cells : 0.0);
}

/* --- Heap initialization --- */

static uint64_t env_u64(const char *name, uint64_t dflt, uint64_t min) {
    const char *v = getenv(name);
    if (v == NULL || *v == '\0') return dflt;
    char *end;
    unsigned long long x = strtoull(v, &end, 10);
    if (*end != '\0' || x < min) {
        fprintf(stderr, "verified gen GC: ignoring %s=%s (want an integer >= %llu)\n",
                name, v, (unsigned long long)min);
        return dflt;
    }
    return (uint64_t)x;
}

static void print_pause(const char *name, const pause_stat *p) {
    fprintf(stderr, " %s=%lu/%.1f/%.1f", name, (unsigned long)p->n,
            p->n ? (double)p->total_ns / (double)p->n / 1000.0 : 0.0,
            (double)p->max_ns / 1000.0);
}

static void print_major_stats(void) {
    fprintf(stderr,
        "vergc-major: mode=%s cycles=%lu cycles_done=%lu mark_slices=%lu "
        "sweep_slices=%lu marks_spanned=%lu words_marked=%lu words_swept=%lu "
        "finish_full=%lu finish_alloc=%lu finish_promote=%lu finish_mid_mark=%lu "
        "full_explicit=%lu full_alloc=%lu full_paced=%lu full_room=%lu full_other=%lu "
        "trigger_minor=%lu trigger_alloc=%lu trigger_heap=%lu "
        "trigger_explicit=%lu minor_idle=%lu minor_mid_mark=%lu minor_mid_sweep=%lu alloc_mid_mark=%lu "
        "alloc_mid_sweep=%lu modify_mid_mark=%lu barrier_darken=%lu "
        "overflows=%lu rescans=%lu model_heap=%lu\n",
        major_incremental ? "incremental" : "stw",
        (unsigned long)stat_cycles, (unsigned long)stat_cycles_done,
        (unsigned long)stat_mark_slices, (unsigned long)stat_sweep_slices,
        (unsigned long)stat_marks_spanned,
        (unsigned long)stat_words_marked, (unsigned long)stat_words_swept,
        (unsigned long)stat_finish_full, (unsigned long)stat_finish_alloc,
        (unsigned long)stat_finish_promote, (unsigned long)stat_finish_mid_mark,
        (unsigned long)stat_full_explicit, (unsigned long)stat_full_alloc,
        (unsigned long)stat_full_paced, (unsigned long)stat_full_room,
        (unsigned long)stat_full_other,
        (unsigned long)stat_trigger_minor, (unsigned long)stat_trigger_alloc,
        (unsigned long)stat_trigger_heap, (unsigned long)stat_trigger_explicit,
        (unsigned long)stat_minor_idle, (unsigned long)stat_minor_mid_mark,
        (unsigned long)stat_minor_mid_sweep, (unsigned long)stat_alloc_mid_mark,
        (unsigned long)stat_alloc_mid_sweep, (unsigned long)stat_modify_mid_mark,
        (unsigned long)stat_barrier_darken,
        (unsigned long)stat_overflows, (unsigned long)stat_rescans,
        (unsigned long)model_heap);
    /* Pauses: count/mean/max, in microseconds. */
    fprintf(stderr, "vergc-pauses:");
    print_pause("minor", &pause_minor);
    print_pause("start", &pause_start);
    print_pause("mark", &pause_mark);
    print_pause("sweep", &pause_sweep);
    print_pause("finish", &pause_finish);
    print_pause("full", &pause_full);
    fprintf(stderr, "\n");
}

/* Is the environment variable set to something other than "" or "0"? */
static int env_flag(const char *name) {
    const char *v = getenv(name);
    return v != NULL && *v != '\0' && strcmp(v, "0") != 0;
}

/* VERGC_MAJOR=stw|incremental, read once; VERGC_SWEEP is an alias (the
 * incremental sweep of M2 grew into the incremental major collector), and
 * VERGC_MAJOR wins when both are set.  Anything else is stw, with one
 * warning. */
static void read_major_mode(void) {
    const char *var = "VERGC_MAJOR";
    const char *mode = getenv(var);
    if (mode == NULL || *mode == '\0') { var = "VERGC_SWEEP"; mode = getenv(var); }
    if (mode != NULL && *mode != '\0') {
        if (strcmp(mode, "incremental") == 0)
            major_incremental = 1;
        else if (strcmp(mode, "stw") != 0)
            fprintf(stderr, "verified gen GC: unknown %s=%s, using stw "
                            "(want stw or incremental)\n", var, mode);
    }
    if (major_incremental) {
        slice_words_fixed = env_u64("VERGC_SLICE_WORDS", 0, 0);
        slice_min_words = env_u64("VERGC_SWEEP_MIN_WORDS", slice_min_words, 1);
        slice_min_words = env_u64("VERGC_SLICE_MIN_WORDS", slice_min_words, 1);
    }
    stats_enabled = env_flag("VERGC_MAJOR_STATS") || env_flag("VERGC_SWEEP_STATS");
    if (stats_enabled) {
        atexit(print_major_stats); atexit(print_minor_split); atexit(print_mctx);
        vergc_xstats = 1;
        heap_walk_every = env_u64("VERGC_HEAP_WALK", 0, 0);
    }
}

/* VERGC_MINOR=akhil|ff|compare, read once; unset or empty is akhil, anything
 * else is akhil with one warning.  VERGC_MINOR_STATS=1 prints the minor pauses at exit. */
static void print_minor_stats(void) {
    static const char *names[] = { "akhil", "ff", "compare", "pages" };
    fprintf(stderr, "vergc-minor: mode=%s promoted=%lu compares=%lu",
            names[minor_mode], (unsigned long)stat_mcall_promoted,
            (unsigned long)stat_compares);
    /* count/mean/max, in microseconds */
    print_pause("call", &pause_mcall);
    print_pause("minor", &pause_minor);
    print_pause("full", &pause_full);
    fprintf(stderr, "\n");
}

/* VERGC_ALLOC=firstfit|pages, read once, before VERGC_MINOR; unset or empty
 * is firstfit, anything else is firstfit with one warning.  Both modes run
 * stw or incremental (VERGC_MAJOR). */
static void read_alloc_mode(void) {
    const char *al = getenv("VERGC_ALLOC");
    if (al != NULL && *al != '\0') {
        if (strcmp(al, "pages") == 0) alloc_pages = 1;
        else if (strcmp(al, "firstfit") != 0)
            fprintf(stderr, "verified gen GC: unknown VERGC_ALLOC=%s, using firstfit "
                            "(want firstfit or pages)\n", al);
    }
}

/* VERGC_MINOR: first-fit mode akhil|ff|compare (unset: akhil); pages mode
 * pages|akhil|compare (unset: pages; akhil and compare are test only).
 * Anything else is the mode's default with one warning. */
static void read_minor_mode(void) {
    const char *mode = getenv("VERGC_MINOR");
    if (alloc_pages) minor_mode = MINOR_PAGES;
    if (mode != NULL && *mode != '\0') {
        if (strcmp(mode, "akhil") == 0) minor_mode = MINOR_AKHIL;
        else if (strcmp(mode, "compare") == 0) minor_mode = MINOR_COMPARE;
        else if (alloc_pages && strcmp(mode, "pages") == 0) minor_mode = MINOR_PAGES;
        else if (!alloc_pages && strcmp(mode, "ff") == 0) minor_mode = MINOR_FF;
        else if (alloc_pages)
            fprintf(stderr, "verified gen GC: unknown VERGC_MINOR=%s with VERGC_ALLOC=pages, "
                            "using pages (want pages, or akhil or compare to test)\n", mode);
        else
            fprintf(stderr, "verified gen GC: unknown VERGC_MINOR=%s, using akhil "
                            "(want akhil, ff or compare)\n", mode);
    }
    minor_stats = env_flag("VERGC_MINOR_STATS");
    time_minor = minor_stats || stats_enabled;
    if (minor_stats) atexit(print_minor_stats);
}

/* The flags that cannot be combined, refused at start-up (after VERGC_ALLOC,
 * VERGC_MINOR and VERGC_FF are read): VERGC_FF=1 drives the major heap and
 * the minor collection only through FFRt's wrappers, so it has no pages mode
 * and no VERGC_MINOR choice. */
static void refuse_mode_combinations(void) {
    if (!vergc_ff) return;
    if (alloc_pages)
        caml_fatal_error("verified gen GC: VERGC_ALLOC=pages and VERGC_FF=1 cannot be "
                         "combined (VERGC_FF=1 is first-fit only; unset one of them)");
    const char *mode = getenv("VERGC_MINOR");
    if (mode != NULL && *mode != '\0')
        caml_fatal_error("verified gen GC: VERGC_MINOR=%s cannot be combined with "
                         "VERGC_FF=1 (its minor collection is FFRt's; unset VERGC_MINOR)",
                         mode);
}

/* VERGC_CHECK_HEAP (testing): before every verified minor collection, walk
 * the major heap and abort unless first-fit's invariant, as far as akhil's
 * state does not already give it, holds (heap_check_walk).  With
 * VERGC_MAJOR_STATS too, the walks are counted on stderr at exit. */
static int      heap_check = 0;
static uint64_t heap_check_walks, heap_check_idle;

static void print_heap_check(void) {
    fprintf(stderr, "vergc-heap-check: walks=%lu idle=%lu\n",
            (unsigned long)heap_check_walks, (unsigned long)heap_check_idle);
}

/* VERGC_CHECK_NURSERY (testing): before every verified minor collection,
 * walk the nursery it is given and abort unless minor_wf holds of it (see
 * nursery_check_walk).  With VERGC_MAJOR_STATS too, the walks are counted on
 * stderr at exit (only then, so that the check alone changes no output). */
static int      nursery_check = 0;
static uint64_t check_walks, check_nonempty, check_padded;

static void print_nursery_check(void) {
    fprintf(stderr, "vergc-nursery-check: walks=%lu nonempty=%lu padded=%lu\n",
            (unsigned long)check_walks, (unsigned long)check_nonempty,
            (unsigned long)check_padded);
}

static void ensure_heap(void) {
    if (heap_initialized) return;
    heap_initialized = 1;
    atexit(gc_print_profile);
    read_major_mode();
    read_alloc_mode();
    read_minor_mode();
    nursery_check = env_flag("VERGC_CHECK_NURSERY");
    if (nursery_check && stats_enabled) atexit(print_nursery_check);
    vergc_ff_read_mode(major_incremental);
    heap_check = env_flag("VERGC_CHECK_HEAP");
    if (heap_check && stats_enabled) atexit(print_heap_check);
    refuse_mode_combinations();

    /* --- Major heap --- */
    size_t major_words = 32 * 1024 * 1024;  /* 256 MB / 8 = 32M words */
    const char *env = getenv("MIN_EXPANSION_WORDSIZE");
    if (env) {
        size_t w = (size_t)atoll(env);
        if (w > 0) major_words = w;
    }
    size_t major_bytes = major_words * 8;
    /* 4.14's initial heap (caml_init_major_heap: OCAMLRUNPARAM `h`, at least
     * Heap_chunk_min), never more than ours. */
    model_heap = caml_init_heap_wsz < Heap_chunk_min ? Heap_chunk_min : caml_init_heap_wsz;
    if (model_heap > major_words) model_heap = major_words;

    uint8_t *major_base = (uint8_t *)calloc(1, major_bytes);
    if (!major_base)
        caml_fatal_error("verified gen GC: cannot allocate major heap");

    /* NULL-base trick: GC offsets become absolute addresses */
    zero_addr = (uint64_t)(uintptr_t)major_base;
    heap_size_u64 = (uint64_t)(uintptr_t)(major_base + major_bytes);

    gc_gen_heap.major.data = NULL;
    gc_gen_heap.major.size = major_bytes;

    /* Initialize major free list: one big blue block (first-fit only; in
     * pages mode init_rt lays the heap out as pages, and the first-fit free
     * list is empty: nothing allocates from it). */
    uint64_t initial_fp = 0;
    if (!alloc_pages) {
        uint64_t total_words_u64 = (uint64_t)major_words;
        uint64_t wosize = total_words_u64 - 1;
        uint64_t blue_hdr = (wosize << 10) | (2ULL << 8) | 0ULL;  /* blue, tag 0 */
        if (!vergc_ff) {   /* VERGC_FF=1: init_rt writes it, on a zero heap */
            *(uint64_t *)major_base = blue_hdr;
            *(uint64_t *)(major_base + 8) = 0;  /* free list terminator */
        }
        initial_fp = zero_addr + 8;
    }

    /* fp_ref */
    uint64_t *fp_ref = (uint64_t *)malloc(sizeof(uint64_t));
    if (!fp_ref) caml_fatal_error("verified gen GC: malloc fp_ref");
    *fp_ref = initial_fp;
    gc_gen_heap.fp_ref = fp_ref;

    /* phase_ref: the major collector's phase, which the verified allocator
     * reads to colour a new object (GC.Spec.Phase.allocation_color).  It
     * starts Idle (ps_kind 0).  start_cycle sets it to Marking, the mark
     * slice that finds nothing grey to Sweeping, and the sweep slice that
     * ends the sweep back to Idle; stop-the-world all of that happens inside
     * full_gc, so between collections it is Idle.  Only the extracted
     * collector writes it. */
    phase_state *phase_ref = (phase_state *)calloc(1, sizeof(phase_state));
    if (!phase_ref) caml_fatal_error("verified gen GC: malloc phase_ref");
    phase_ref->ps_kind = 0;  /* Idle */
    gc_gen_heap.phase_ref = phase_ref;

    /* The persistent mark state (GC.Gen.Impl.mark_state): the mark stack,
     * its overflow flag, the partly scanned object and its next field, and
     * the rescan cursor, owned by the collector from here on.  Empty (top ==
     * cap: the stack grows downward), the flag down and the positions 0, as
     * mark_state says at every phase but Marking.  start_cycle darkens the
     * roots onto it (raising the flag if they do not fit: the mark slices
     * then rescan the heap), the write barrier pushes onto it while marking,
     * and the mark slices drain it.  calloc'd, so its pages cost nothing
     * until used. */
    size_t mark_cap = major_bytes / 64;
    if (mark_cap < 4096) mark_cap = 4096;
    const char *cap_env = getenv("VERGC_MARK_STACK");   /* testing: a small stack */
    if (cap_env) {
        size_t c = (size_t)atoll(cap_env);
        if (c > 0) mark_cap = c;
    }
    uint64_t *mark_storage = (uint64_t *)calloc(mark_cap, sizeof(uint64_t));
    size_t *mark_top = (size_t *)malloc(sizeof(size_t));
    bool *mark_overflow = (bool *)calloc(1, sizeof(bool));
    uint64_t *mark_pos = (uint64_t *)calloc(4, sizeof(uint64_t));
    if (!mark_storage || !mark_top || !mark_overflow || !mark_pos)
        caml_fatal_error("verified gen GC: cannot allocate the mark stack");
    *mark_top = mark_cap;
    gc_gen_heap.mark_stack.storage = mark_storage;
    gc_gen_heap.mark_stack.top = mark_top;
    gc_gen_heap.mark_stack.cap = mark_cap;
    gc_gen_heap.mark_overflow = mark_overflow;
    gc_gen_heap.mark_cur = &mark_pos[0];
    gc_gen_heap.mark_field = &mark_pos[1];
    gc_gen_heap.mark_rescan = &mark_pos[2];
    mark_pos[1] = 1;
    VERGC_SET_MARK_WORDS(&mark_pos[3]);

    /* --- Minor heap --- */
    /* Override the verified constant (2048B) with a production-sized minor heap.
     * OCaml default is 256K words = 2MB.  We match that default, overridable
     * via environment variable. */
    size_t minor_words = 256 * 1024;  /* 2 MB / 8 = 256K words (matches OCaml default) */
    const char *minor_env = getenv("MINOR_HEAP_WORDS");
    if (minor_env) {
        size_t w = (size_t)atoll(minor_env);
        if (w > 0) minor_words = w;
    }
    if (minor_words < (size_t)Max_young_wosize + 1)
        minor_words = (size_t)Max_young_wosize + 1;
#ifdef NATIVE_CODE
    /* One word more on native: room for the padding block of
     * native_window_open below the blocks in every case (see there). */
    if (minor_words < (size_t)Max_young_wosize + 2)
        minor_words = (size_t)Max_young_wosize + 2;
#endif
    size_t minor_sz = minor_words * 8;
    minor_heap_size_u64 = (uint64_t)minor_sz;

    /* Re-derive constants that depend on minor_heap_size */
    krmlinit_globals();
    uint8_t *minor_data = (uint8_t *)calloc(1, minor_sz);
    if (!minor_data)
        caml_fatal_error("verified gen GC: cannot allocate minor heap");
    minor_base = minor_data;
    nursery_data = minor_data;
    nursery_bytes = (uint64_t)minor_sz;

    gc_gen_heap.minor.data = minor_data;
    gc_gen_heap.minor.size = minor_sz;

    uint64_t *bump_ref = (uint64_t *)calloc(1, sizeof(uint64_t));
    if (!bump_ref) caml_fatal_error("verified gen GC: malloc bump_ref");
    gc_gen_heap.minor.bump_ref = bump_ref;

    /* Initialize inline fast-path globals for Alloc_small_aux */
    vergc_minor_bump_ref = bump_ref;
    vergc_minor_base     = minor_data;
    vergc_minor_size     = (uint64_t)minor_sz;

    /* Set minor_base_addr so the verified to_minor_offset_u64 can
     * translate absolute minor addresses to offsets inline. */
    minor_base_addr = (uint64_t)(uintptr_t)minor_data;

    /* --- Forwarding array --- */
    gc_fwd_arr = (uint64_t *)calloc((size_t)queue_size_sz, sizeof(uint64_t));
    if (!gc_fwd_arr)
        caml_fatal_error("verified gen GC: cannot allocate fwd array");

    /* --- BFS queue (heap-allocated to avoid stack overflow for large minor heaps) --- */
    gc_queue = (uint64_t *)calloc((size_t)queue_size_sz, sizeof(uint64_t));
    if (!gc_queue)
        caml_fatal_error("verified gen GC: cannot allocate BFS queue");

    /* Register our minor heap with OCaml's domain state so that
     * Is_young() recognizes minor pointers.  Without this, the write
     * barrier in caml_modify / caml_initialize never records
     * major→minor pointers in the ref_table, leaving stale minor
     * addresses in major objects after minor GC. */
    Caml_state->_young_start = (value *)minor_data;
    Caml_state->_young_end   = (value *)(minor_data + minor_sz);
    Caml_state->_young_ptr   = Caml_state->_young_end;
    Caml_state->_young_alloc_start = Caml_state->_young_start;
    Caml_state->_young_alloc_end   = Caml_state->_young_end;

    /* Finish the swap the way stock caml_set_minor_heap_size does (see the
     * tail of that function in runtime/minor_gc.c).  Overwriting young_start /
     * young_end / young_ptr alone is not enough: young_limit and
     * caml_memprof_young_trigger still point into the buffer we are about to
     * free, and both are at a *higher* address than this heap, so
     *
     *   - every allocation sees young_ptr < young_limit and traps into
     *     caml_alloc_small_dispatch, and
     *   - young_ptr < caml_memprof_young_trigger breaks memprof's invariant
     *     "lambda == 0 implies caml_memprof_young_trigger == young_alloc_start",
     *     so a sample is recorded with lambda == 0 and a garbage n_samples.
     *     The callback then reads Alloc_minor(tracker) with tracker == 0.
     *
     * caml_memprof_renew_minor_sample() resets the trigger and calls
     * caml_update_young_limit() for us. */
    Caml_state->_young_alloc_mid = Caml_state->_young_alloc_start
                                   + Wsize_bsize (minor_sz) / 2;
    Caml_state->_young_trigger   = Caml_state->_young_alloc_start;
    Caml_state->_minor_heap_wsz  = Wsize_bsize (minor_sz);
    caml_memprof_renew_minor_sample();

    /* Register our major heap in OCaml's page table so that Is_in_heap()
     * returns true for addresses inside it.  Without this, the write
     * barrier in caml_modify / caml_initialize skips the ref_table update
     * for stores into major-heap objects, leaving inter-generational
     * pointers untracked and causing stale minor addresses after GC. */
    if (caml_page_table_add(In_heap, major_base, major_base + major_bytes) != 0)
        caml_fatal_error("verified gen GC: page table registration failed");

    if (vergc_ff) vergc_ff_init();
    if (alloc_pages) pages_init();

    caml_gc_message(0x20, "Verified gen GC: major=%luMB minor=%luKB\n",
                    (unsigned long)(major_bytes / (1024*1024)),
                    (unsigned long)(minor_sz / 1024));
}

/* --- Address translation helpers --- */

static inline int is_minor_absolute(value v) {
    return (uint64_t)(uintptr_t)v >= (uint64_t)(uintptr_t)minor_base &&
           (uint64_t)(uintptr_t)v < (uint64_t)(uintptr_t)minor_base + minor_heap_size_u64;
}

static inline uint64_t abs_to_minor_offset(value v) {
    return (uint64_t)((uintptr_t)v - (uintptr_t)minor_base);
}

static inline value minor_offset_to_abs(uint64_t off) {
    return (value)((uintptr_t)minor_base + (uintptr_t)off);
}

/* --- The collector's phase --- */

/* phase_ref is the collector's; we only read it.  ps_kind: 0 Idle,
 * 1 Sweeping, 2 Marking (GC.Impl.Allocator.phase_of).  In pages mode the
 * phase is the pages collector's code instead, *vergc_pc.pr, numbered
 * differently: 0 Idle, 1 Marking, 2 Sweeping (CodePages.phase_code;
 * TopRt.phase_rt returns it); phase_ref stays Idle there. */
static inline int vergc_idle(void) {
    return alloc_pages ? *vergc_pc.pr == 0 : gc_gen_heap.phase_ref->ps_kind == 0;
}
static inline int vergc_sweeping(void) {
    return alloc_pages ? *vergc_pc.pr == 2 : gc_gen_heap.phase_ref->ps_kind == 1;
}
static inline int vergc_marking(void) {
    return alloc_pages ? *vergc_pc.pr == 1 : gc_gen_heap.phase_ref->ps_kind == 2;
}

/* The colour the verified allocator gives a block whose header is at `hp`
 * (GC.Spec.Phase.allocation_color, as `allocate` computes it): black while
 * marking, black mid-sweep at or above the cursor, white otherwise.  caml_allocation_color
 * and the patched caml_alloc_shr_aux / caml_obj_truncate use it. */
color_t vergc_allocation_color(void *hp) {
    if (!heap_initialized) return Caml_white;
    uint64_t a = (uint64_t)(uintptr_t)hp;
    if (a < zero_addr || a >= heap_size_u64) return Caml_white;
    /* Pages mode (GC.Impl.Pages.AllocInc.alloc_ph's colour rule): black
     * while marking, white otherwise, mid-sweep included. */
    if (alloc_pages) return vergc_marking() ? Caml_black : Caml_white;
    const phase_state *ph = gc_gen_heap.phase_ref;
    return (ph->ps_kind == 2 || (ph->ps_kind == 1 && a >= ph->ps_cursor))
           ? Caml_black : Caml_white;
}


static inline uint64_t mark_stack_len(void) {
    return (uint64_t)(gc_gen_heap.mark_stack.cap - *gc_gen_heap.mark_stack.top);
}

/* --- Accounting: allocation and occupancy (incremental) --- */
/*
 * All in words (headers included).  `allocated` is what goes into the major
 * heap -- promoted copies and direct major allocations (caml_alloc_shr) --
 * the analogue of 4.14's caml_allocated_words.
 *
 *   pace_words   allocated since the last slice (the slice's work, below);
 *   since_end    allocated since the last cycle ended (or start-up);
 *   in_cycle     allocated since the current cycle started;
 *   occ_end      the words in use when the last cycle ended, estimated as
 *                the words the cycle marked plus the words allocated during
 *                it (black, or white behind the sweep cursor: both survive
 *                its sweep).  An upper bound on what was not free then:
 *                every block that survives a sweep was marked or allocated
 *                during the cycle.
 *
 * So `occ_end + since_end` bounds the words in use now from above, and the
 * heap minus that bounds the free words from below.
 */
static uint64_t   pace_words = 0;
static uint64_t   since_end = 0;
static uint64_t   in_cycle = 0;
static uint64_t   occ_end = 0;
static uint64_t   cycle_marked = 0;     /* words marked by this cycle (0 until marking ends) */
static int        cycle_mark_slices = 0;/* mark slices of this cycle */

static inline uint64_t heap_words(void) { return (heap_size_u64 - zero_addr) / 8; }

/* The words in use now, estimated from above (since_end keeps counting
 * through a cycle: what the cycle frees is not known until it ends). */
static inline uint64_t occupancy_now(void) { return occ_end + since_end; }

static inline void account_alloc(uint64_t words) {
    pace_words += words;
    since_end += words;
    in_cycle += words;
}

/* --- 4.14's heap, modelled --- */
/*
 * 4.14 has no trigger: a cycle starts at the first slice after the last one
 * ended, and how much a cycle may allocate (G below) is a fraction of its
 * heap's size, Caml_state->stat_heap_wsz.  That heap starts small
 * (caml_init_heap_wsz, OCAMLRUNPARAM `h`: 126,976 words by default) and grows
 * only when an allocation finds no room, by max(the request plus
 * space_overhead percent of it, caml_major_heap_increment -- 15% of the heap
 * by default --, Heap_chunk_min) (memory.c, expand_heap; major_gc.c,
 * caml_clip_heap_chunk_wsz).  Ours has the fixed size MIN_EXPANSION_WORDSIZE
 * asks for, often far larger, so 4.14's formulas on our heap's size would
 * collect far less often than 4.14 does, and the result would depend on the
 * size given.  So the bridge keeps `model_heap`, the size 4.14's heap would
 * have: it starts at 4.14's initial size and grows by 4.14's increments
 * whenever the words in use (as each mode estimates them, from above) exceed
 * it; it never shrinks (4.14 shrinks only by compaction, which this
 * collector does not do) and never exceeds our heap.  Both modes pace on it.
 */
static inline double model_pf(void) {
    return caml_percent_free == 0 ? 1.0 : (double)caml_percent_free;
}

/* 4.14's FM, the free memory a cycle starts with: heap * o / (100 + o). */
static inline double model_fm(void) {
    double pf = model_pf();
    double fm = (double)model_heap * pf / (100.0 + pf);
    return fm < 1.0 ? 1.0 : fm;
}

/* 4.14's MW, the marking work of a cycle: heap * 100 / (100 + o). */
static inline double model_mw(void) {
    double mw = (double)model_heap * 100.0 / (100.0 + model_pf());
    return mw < 1.0 ? 1.0 : mw;
}

/* Grow the model to hold `in_use` words, as 4.14's expand_heap would. */
static void model_heap_fit(uint64_t in_use) {
    uint64_t cap = heap_words();
    while (model_heap < in_use && model_heap < cap) {
        uint64_t need = in_use - model_heap;
        uint64_t step = caml_major_heap_increment > 1000
                        ? (uint64_t)caml_major_heap_increment
                        : model_heap / 100 * (uint64_t)caml_major_heap_increment;
        uint64_t over = need + need / 100 * (uint64_t)model_pf();
        if (step < over) step = over;
        if (step < (uint64_t)Heap_chunk_min) step = (uint64_t)Heap_chunk_min;
        model_heap = step > cap - model_heap ? cap : model_heap + step;
    }
}

/* 4.14's P for one slice: the share of a cycle's work that `words` words
 * promoted or allocated directly call for (G = 2 * FM / 3 of them make a
 * whole cycle), at least the share caml_extra_heap_resources (custom blocks'
 * out-of-heap resources, caml_adjust_gc_speed) and caml_dependent_allocated
 * (caml_alloc_dependent_memory) call for.  Consumes those two, as 4.14's
 * slice does. */
static double slice_p(double words, double fm) {
    double pf = model_pf();
    double p = words * 3.0 / 2.0 / fm;
    if (caml_dependent_size > 0) {
        double dp = (double)caml_dependent_allocated * (100.0 + pf)
                    / (double)caml_dependent_size / pf;
        if (p < dp) p = dp;
    }
    if (p < caml_extra_heap_resources) p = caml_extra_heap_resources;
    caml_extra_heap_resources = 0.0;
    caml_dependent_allocated = 0;
    return p;
}

/* --- Pacing (stw): where 4.14's cycle would end --- */
/*
 * Stop-the-world, a cycle is a single full_gc, so 4.14's slices cannot be
 * run; the bridge sums their P instead (one slice at each minor collection,
 * and one for each minor heap's worth of direct major allocation, where 4.14
 * requests one) and collects when the sum reaches what a 4.14 cycle takes:
 * 0.4 * L / MW to mark L live words (4.14's slices mark P * MW / 0.4 words),
 * and 0.6 * U / H to sweep the U words in use of its heap of H words (its
 * slices sweep P * H / 0.6 words, and a free block costs one step).  L is
 * the words the last collection marked; U is as below.
 *
 * The words in use, for the model's growth, are what 4.14 would hold: the
 * live words, what was allocated since, and the garbage the last collection
 * freed at once but 4.14 frees only when its sweep reaches it (none of it
 * before marking ends, then in proportion to the sweep's progress).
 */
static uint64_t   stw_pending = 0;   /* words promoted or allocated directly since the last slice */
static double     stw_p = 0.0;       /* the sum of P since the last collection */
static uint64_t   stw_live = 0;      /* words the last collection marked */
static uint64_t   stw_freed = 0;     /* words the last collection freed */
static int        stw_due = 0;       /* 4.14's cycle would have ended: collect at the next chance */

/* One 4.14 slice, for the words pending plus `extra` (words promoted or
 * allocated directly, not yet in stw_since); returns whether 4.14's cycle
 * would have ended. */
static int stw_slice(uint64_t extra) {
    uint64_t words = stw_pending + extra;
    stw_pending = 0;
    double swept = (stw_p - 0.4 * (double)stw_live / model_mw()) / 0.6;
    if (swept < 0.0) swept = 0.0;
    if (swept > 1.0) swept = 1.0;
    uint64_t in_use = stw_live + stw_since + extra
                      + (uint64_t)((double)stw_freed * (1.0 - swept));
    model_heap_fit(in_use);
    stw_p += slice_p((double)words, model_fm());
    double h = (double)model_heap;
    double used = (double)in_use < h ? (double)in_use : h;
    return stw_p >= 0.4 * (double)stw_live / model_mw() + 0.6 * used / h;
}

/* --- Pacing (incremental): 4.14's caml_major_collection_slice --- */
/*
 * runtime/major_gc.c (4.14) computes, at each slice, the fraction P of the
 * cycle's work to do from the words allocated since the last slice:
 *
 *   FM = free memory at the start of the cycle
 *   G  = 2 * FM / 3                 (what the cycle may allocate)
 *   P  = allocated / G              (capped at 0.3 per slice; the rest is a
 *                                    backlog carried to the next slice)
 *   mark slice:  P * MW / 0.4 words (40% of the cycle marks MW words)
 *   sweep slice: P * SW / 0.6 words (60% of it sweeps SW words)
 *
 * smoothed over caml_major_window slices (a ring of buckets advanced by the
 * minor collections' clock), with a work credit for forced slices
 * (Gc.major_slice).  4.14 takes FM = heap * pf / (100 + pf) (pf =
 * caml_percent_free), MW = heap * 100 / (100 + pf) and SW = heap, at each
 * slice, its heap growing as it needs.  Ours takes FM and MW on the model of
 * 4.14's heap (above), which grows as the words in use (estimated from above)
 * do; FM is also bounded by what our fixed heap had free when the cycle
 * started (heap - words in use, estimated from above, at least heap / 64).
 * SW is the model's size too (4.14's SW is its heap's size).  Both sweeps
 * count a block's words as work, a free block's included, and go at most one
 * block over the budget, so a large free block costs one step: on a heap
 * with much free space the sweep ends before P sums to 0.6, in 4.14 as here.
 * (With our fixed heap's size as SW, the sweep ended several times sooner
 * than 4.14's on a large heap, and cycles ran that much more often.)  A
 * slice whose P is 0 does nothing, as in 4.14.
 */
#define VERGC_MAX_WINDOW 50
static double     ring[VERGC_MAX_WINDOW];
static int        ring_window = 1;
static int        ring_index = 0;
static double     gc_clock = 0.0;
static double     work_credit = 0.0;
static double     p_backlog = 0.0;
static double     cycle_free = 1.0;     /* our heap's free words when the cycle started (estimated from below) */

/* caml_major_window as Gc.set left it, the ring spread over it when it
 * changed (4.14's caml_set_major_window). */
static void sync_window(void) {
    int w = caml_major_window;
    if (w < 1) w = 1;
    if (w > VERGC_MAX_WINDOW) w = VERGC_MAX_WINDOW;
    if (w == ring_window) return;
    double total = 0.0;
    for (int i = 0; i < ring_window; i++) total += ring[i];
    for (int i = 0; i < w; i++) ring[i] = total / w;
    ring_window = w;
    ring_index = 0;
}

/* FM for the current slice: 4.14's, on the model, bounded by what our heap
 * had free when the cycle started. */
static inline double cycle_fm(void) {
    double fm = model_fm();
    return fm > cycle_free ? cycle_free : fm;
}

/* The fraction of the cycle's work that `words` allocated words call for. */
static inline double work_fraction(double words) {
    return words * 3.0 / 2.0 / cycle_fm();
}

/* Fix what the cycle may use of our heap when it starts. */
static void cycle_estimates(void) {
    double h = (double)heap_words();
    double free_lb = h - (double)occupancy_now();
    if (free_lb < h / 64.0) free_lb = h / 64.0;
    cycle_free = free_lb < 1.0 ? 1.0 : free_lb;
}

/* The words of work for a slice whose share of the cycle is `p`; 0: none. */
static uint64_t slice_budget(double p) {
    if (slice_words_fixed != 0) return slice_words_fixed;
    if (!(p > 0.0)) return 0;
    double w = (vergc_marking() ? model_mw() / 0.4 : (double)model_heap / 0.6) * p;
    if (w < (double)slice_min_words) return slice_min_words;
    if (w >= 1.8e19) return UINT64_MAX - 1;
    return (uint64_t)w;
}

static void cycle_ended(void);

/* One major slice (budget UINT64_MAX: unbounded, a finish).  Returns whether
 * the collector is idle afterwards. */
static int ov_seen = 0;   /* the overflow flag as last seen */

static int run_major_slice(uint64_t budget) {
    if (vergc_idle()) return 1;
    if (alloc_pages) return pages_major_slice(budget);
    int was_marking = vergc_marking();
    int budgeted = budget != UINT64_MAX;
    uint64_t c0 = gc_gen_heap.phase_ref->ps_cursor;
    int ov0 = *gc_gen_heap.mark_overflow;
    if (ov0 && !ov_seen) stat_overflows++;
    uint64_t r0 = *gc_gen_heap.mark_rescan;
    uint64_t t0 = stats_enabled ? now_ns() : 0;
    uint64_t tx = vergc_xstats ? (stats_enabled ? t0 : now_ns()) : 0;
    int mctx0 = vergc_mctx;
    vergc_mctx = budgeted ? 1 : 2;
    PROF_START(major_gc);
    bool fin = vergc_ff ? vergc_ff_slice(budget) : major_slice(gc_gen_heap, budget);
    PROF_END(major_gc);
    vergc_mctx = mctx0;
    if (stats_enabled) pause_add(was_marking ? &pause_mark : &pause_sweep, now_ns() - t0);
    if (vergc_xstats) {   /* the cycle's record, finishing included */
        uint64_t dt = now_ns() - tx;
        if (cyc_in_finish) cyc.finish_ns += dt;
        if (was_marking) {
            if (budgeted) { cyc.slices++; cyc.budget += budget; } else cyc.unbounded++;
            cyc.mark_ns += dt;
        } else {
            cyc.sweep_ns += dt;
        }
    }
    ov_seen = *gc_gen_heap.mark_overflow;
    if (was_marking) {
        if (budgeted) stat_mark_slices++;
        cycle_mark_slices++;
        if (ov0 && !*gc_gen_heap.mark_overflow) stat_rescans++;
        else if (r0 == 0 && *gc_gen_heap.mark_rescan != 0) stat_rescans++;
        if (!vergc_marking()) {
            /* Marking ended in this slice: the sweep starts at the first block.
             * The words in use peak here (nothing is freed before the sweep),
             * so 4.14's heap would have grown to hold them. */
            model_heap_fit(occupancy_now());
            cycle_marked = *mark_words_ref;
            stat_words_marked += cycle_marked;
            if (cycle_mark_slices > 1) stat_marks_spanned++;
            c0 = zero_addr;
        }
    } else if (budgeted) {
        stat_sweep_slices++;
    }
    if (vergc_sweeping() || fin)
        stat_words_swept += ((fin ? heap_size_u64 : gc_gen_heap.phase_ref->ps_cursor) - c0) / 8;
    if (fin) cycle_ended();
    return fin;
}

/* An automatic slice (4.14's caml_major_collection_slice with howmuch = -1)
 * or a forced one (howmuch = 0: the size of the next bucket; howmuch > 0:
 * the work to free about howmuch words), not idle. */
static void paced_slice(intnat howmuch) {
    sync_window();
    double p = slice_p((double)pace_words, cycle_fm());
    p += p_backlog;
    p_backlog = 0.0;
    if (p > 0.3) { p_backlog = p - 0.3; p = 0.3; }
    for (int i = 0; i < ring_window; i++) ring[i] += p / ring_window;

    double filt_p;
    if (gc_clock >= 1.0) {
        gc_clock -= 1.0;
        if (++ring_index >= ring_window) ring_index = 0;
    }
    if (howmuch == -1) {
        double spend = work_credit < ring[ring_index] ? work_credit : ring[ring_index];
        work_credit -= spend;
        filt_p = ring[ring_index] - spend;
        ring[ring_index] = 0.0;
    } else {
        if (howmuch == 0) {
            int i = ring_index + 1;
            if (i >= ring_window) i = 0;
            filt_p = ring[i];
        } else {
            filt_p = work_fraction((double)howmuch);
        }
        work_credit += filt_p;
        if (work_credit > 1.0) work_credit = 1.0;
    }
    pace_words = 0;
    uint64_t budget = slice_budget(filt_p);
    if (budget != 0) run_major_slice(budget);
}

/* The end of a cycle (the sweep reached the end of the heap).  Stock counts a
 * major collection when its cycle ends, and tests wait on Gc.quick_stat's
 * major_collections for a collection to have happened, so the incremental
 * mode counts it here rather than when the cycle starts (stw counts it in
 * do_full_gc, where the cycle also ends). */
static int count_cycle_end = 1;   /* 0: do_full_gc is finishing a cycle cut short */

static void cycle_ended(void) {
    cycle_rec_print(cyc_full_inc ? "inc-full" : "inc", cycle_marked);
    if (heap_walk_every) heap_census("end");
    stat_cycles_done++;
    if (alloc_pages) pages_cycle_ended();
    if (count_cycle_end) Caml_state->_stat_major_collections++;
    occ_end = cycle_marked + in_cycle;
    since_end = 0;
    in_cycle = 0;
    cycle_marked = 0;
}

/* Finish the cycle (4.14's caml_finish_major_cycle): major slices with an
 * unbounded budget until the collector is idle -- one to finish marking, one
 * to sweep.  `counter`, if any, records why a cycle in progress is cut short
 * (none: the cycle a full collection has just started). */
static void finish_cycle_now(uint64_t *counter) {
    if (vergc_idle()) return;
    if (counter != NULL) {
        (*counter)++;
        if (vergc_marking()) stat_finish_mid_mark++;
    }
    uint64_t t0 = stats_enabled ? now_ns() : 0;
    int saved = stats_enabled;
    stats_enabled = 0;   /* time the finish as a whole */
    cyc_in_finish = 1;
    while (!run_major_slice(UINT64_MAX)) { }
    cyc_in_finish = 0;
    stats_enabled = saved;
    if (stats_enabled && counter != NULL) pause_add(&pause_finish, now_ns() - t0);
}

/* Mid-cycle, garbage is not on the free list until the sweep reaches it, so
 * a minor collection might find too little room to promote into -- and a
 * promotion failure is fatal.  Before a minor collection that may promote
 * `bytes`, mid-cycle: if the heap minus the words in use (estimated from
 * above) leaves room for twice that, go on; otherwise walk the free list
 * (stopping as soon as there is enough) and finish the cycle -- marking and
 * the sweep: finishing only the marking frees nothing -- if it holds less.
 * At Idle the free list is the whole of the free memory (and idle lasts only
 * until this minor collection, which starts the next cycle). */
static void ensure_room_for_promotion(uint64_t bytes) {
    if (vergc_idle() || alloc_pages) return;   /* pages: do_minor_gc's check */
    uint64_t need = 2 * (bytes / 8);
    uint64_t in_use = occupancy_now();
    if (in_use < heap_words() && heap_words() - in_use >= need) return;
    uint64_t have = 0;
    uint64_t p = *gc_gen_heap.fp_ref;
    uint64_t fuel = heap_words();
    while (p >= zero_addr + 8 && p < heap_size_u64 && p % 8 == 0 && fuel-- > 0) {
        have += Wosize_hd(*(uint64_t *)(uintptr_t)(p - 8)) + 1;
        if (have >= need) return;
        p = *(uint64_t *)(uintptr_t)p;
    }
    finish_cycle_now(&stat_finish_promote);
}

/* --- Root scanning callback for minor collection --- */

static void scan_minor_root(value root, value *root_ptr) {
    /* Only collect block roots (not integers) */
    if (!Is_block(root)) return;

    /* Validate the pointer is a real heap address, not a minor offset
     * that leaked from a previous GC cycle. Valid pointers are large
     * absolute addresses; minor offsets are small (< minor_heap_size). */
    uintptr_t r = (uintptr_t)root;
    if (r < (uintptr_t)minor_heap_size_u64) return;

    if (Wosize_val(root) == 0) return;

    uint64_t translated;
    if (is_minor_absolute(root)) {
        /* Minor pointer: translate absolute → offset */
        translated = abs_to_minor_offset(root);
    } else {
        /* Major pointer or non-heap: pass through */
        translated = (uint64_t)(uintptr_t)root;
    }

    root_reserve();
    root_values[root_count] = translated;
    root_locs[root_count] = root_ptr;
    root_count++;
}

#ifdef DEBUG
/* Debug-only audit of what the verified minor_collect asks of a root that is
 * not a nursery offset (GC.Gen.MinorCollectForwarding.Helpers.
 * roots_valid_for_minor_collection): it must *name* a live major block --
 * either the block itself, or an interior pointer into a closure (the entry
 * point of a non-first function of a promoted `let rec ... and ...`), whose
 * Infix_tag header encodes the offset back to the enclosing closure
 * (Infix_offset_hd = Wosize_hd * sizeof(value)) and lies inside it.
 *
 * Only roots inside the verified major heap are audited.  A value outside it
 * (native code's static data, for instance) is passed through by
 * scan_minor_root untouched; the verified code never dereferences it, but it
 * is outside what the specification covers.  Compiled out of release
 * builds. */
static void debug_check_major_roots(void) {
    size_t i;
    for (i = 0; i < root_count; i++) {
        uint64_t r = root_values[i];
        header_t hd;
        if (r < minor_heap_size_u64) continue;              /* nursery offset */
        if (r < zero_addr + 8 || r >= heap_size_u64) continue; /* not ours */
        CAMLassert(r % 8 == 0);
        hd = *(header_t *)(uintptr_t)(r - 8);
        if (Tag_hd(hd) == Infix_tag) {
            uint64_t off = (uint64_t)Wosize_hd(hd) * 8;
            uint64_t p = r - off;
            header_t phd;
            CAMLassert(Wosize_hd(hd) >= 2);
            CAMLassert(p >= zero_addr + 8 && p < r);
            phd = *(header_t *)(uintptr_t)(p - 8);
            CAMLassert(Tag_hd(phd) == Closure_tag);
            CAMLassert(r < p + (uint64_t)Wosize_hd(phd) * 8);
            hd = phd;
        }
        CAMLassert(Tag_hd(hd) != Infix_tag);
        CAMLassert(Color_hd(hd) != Caml_blue);
        (void)hd;
    }
}
#endif

static void collect_minor_roots_and_refs(void) {
    root_count = 0;
    root_reserve();   /* allocated even when there are no roots */
    caml_do_roots(scan_minor_root, 1);

    /* Inter-generational pointers (ref_table entries) are absolute
     * addresses.  The verified to_minor_offset_u64 handles translation
     * inline during cheney_promote_phase and update_one_object, so no
     * pre-translation is needed.
     *
     * Also add ref_table entries as minor-collection roots. */
    {
        struct caml_ref_table *tbl = Caml_state->_ref_table;
        value **r;
        for (r = tbl->base; r < tbl->ptr; r++) {
            value v = (value)(uintptr_t)(**r);
            uint64_t v64 = (uint64_t)(uintptr_t)v;
            if (is_minor_absolute((value)v64)) {
                uint64_t off = v64 - (uint64_t)(uintptr_t)minor_base;
                root_reserve();
                root_values[root_count] = off;
                /* VERGC_FF=1 or pages mode: only slots outside both heaps
                 * are in this table (major slots are writegs's or write3r's):
                 * a root, written back. */
                root_locs[root_count] = (vergc_ff || alloc_pages) ? *r : NULL;
                root_count++;
            }
        }
    }

#ifdef DEBUG
    debug_check_major_roots();
#endif
}

static void fatal_promotion_failed(void) {
    uint64_t major_size = heap_size_u64 - zero_addr;
    fprintf(stderr,
        "verified gen GC: promotion failed — major heap full (%lu MB)\n"
        "  Some objects could not be promoted (live set exceeds heap capacity).\n"
        "  Set MIN_EXPANSION_WORDSIZE=%lu (or larger) to increase heap.\n",
        (unsigned long)(major_size / 1048576),
        (unsigned long)(major_size / 4));
    caml_fatal_error("verified gen GC: out of memory (major heap too small)");
}

/* Words promoted by the collection that just ran.  gc_fwd_arr maps the minor
 * offset of each promoted object to its major copy, so index i is the object
 * whose header is minor word i - 1.  An entry whose header is Infix_tag is an
 * interior pointer into a closure counted under its parent: skip it.
 *
 * The minor heap is zeroized by the collection, so headers come either from
 * the major copies (snapshot == NULL: valid only when nothing has swept
 * the major heap since promotion) or from a pre-collection copy of the minor
 * heap.
 *
 * Few objects survive, so nearly every entry is zero: the scan tests a block
 * of 8 entries (one cache line) at once and looks inside only a block with
 * an entry set, which reads the array at memory speed (design doc §18.25);
 * the sum is the same as entry by entry. */
static inline uint64_t promoted_entry_words(const uint64_t *snapshot, size_t i) {
    uint64_t fwd = gc_fwd_arr[i];
    header_t hd;
    if (fwd == 0 || i == 0) return 0;   /* entry 0: no object has its header at minor word -1 */
    hd = snapshot != NULL ? (header_t)snapshot[i - 1]
                          : Hd_val((value)(uintptr_t)fwd);
    if (Tag_hd(hd) == Infix_tag) return 0;
    return Whsize_hd(hd);
}

static uint64_t promoted_words(const uint64_t *snapshot) {
    const uint64_t *f = gc_fwd_arr;
    const size_t n = (size_t)queue_size_sz;
    const size_t n8 = n & ~(size_t)7;
    uint64_t words = 0;
    size_t b, i;
    for (b = 0; b < n8; b += 8) {
        if ((f[b] | f[b + 1] | f[b + 2] | f[b + 3] | f[b + 4] | f[b + 5] | f[b + 6] | f[b + 7]) == 0)
            continue;
        for (i = b; i < b + 8; i++) words += promoted_entry_words(snapshot, i);
    }
    for (i = n8; i < n; i++) words += promoted_entry_words(snapshot, i);
    return words;
}

/* Stock promotes through caml_alloc_shr_for_minor_gc, which counts promoted
 * words in caml_allocated_words (and so in major_words) as well as in
 * promoted_words.  Do the same so minor + major - promoted stays the total. */
static void count_promoted_words(uint64_t words) {
    Caml_state->_stat_promoted_words += (double)words;
    caml_allocated_words += (uintnat)words;
}

static void write_back_rewritten_roots(const uint64_t *rewritten_roots) {
    uint64_t minor_limit = minor_heap_size_u64;
    size_t i;
    for (i = 0; i < root_count; i++) {
        if (root_locs[i] != NULL) {
            uint64_t rewritten = rewritten_roots[i];
            if (rewritten == 0) continue;
            if (rewritten < minor_limit) {
                caml_fatal_error(
                    "verified gen GC: internal error — unpromoted root after check");
            }
            *root_locs[i] = (value)(uintptr_t)rewritten;
        }
    }
}

static uint64_t rewrite_root_from_forwarding(uint64_t root) {
    if (root >= 8 && root < minor_heap_size_u64 && root % 8 == 0) {
        size_t idx = (size_t)(root / 8);
        uint64_t rewritten = gc_fwd_arr[idx];
        if (rewritten == 0 || rewritten < minor_heap_size_u64) {
            caml_fatal_error(
                "verified gen GC: internal error — unpromoted root after full collection");
        }
        return rewritten;
    }
    return root;
}

static void write_back_forwarded_roots(void) {
    size_t i;
    for (i = 0; i < root_count; i++) {
        if (root_locs[i] != NULL) {
            uint64_t rewritten = rewrite_root_from_forwarding(root_values[i]);
            if (rewritten != 0)
                *root_locs[i] = (value)(uintptr_t)rewritten;
        }
    }
}

/* --- Minor collection --- */

static void do_full_gc(uint64_t *reason);   /* forward decl */
#ifdef NATIVE_CODE
static void vergc_sync_bump_ref_from_young_ptr(void);
static void vergc_native_reset_young_ptr(void);
#endif
void verified_do_minor_gc(void);     /* forward decl */

/* --- The nursery the verified minor collection is given --- */

/* The verified minor collection (minor_collect, and full_gc's) requires
 * minor_wf of the nursery it is given (GC.Gen.MinorHeap): from offset 0, a
 * chain of headers, none of wosize 0 and none Infix_tag, each block within
 * bump, landing exactly on bump.  The nursery is gc_gen_heap.minor (data,
 * size, bump_ref) with minor_base_addr and minor_heap_size_u64, and the
 * copies krmlinit_globals derives from the size (minor_heap_size_sz,
 * queue_size_sz); the interface also asks (max_young_wosize + 1) * 8 <=
 * minor_heap_size (GC.Gen.Base).
 *
 * Bytecode allocates bottom-up through bump_ref, so the nursery as
 * ensure_heap made it is that chain.  Native code allocates top-down: the
 * blocks run from young_ptr to young_alloc_end (stock's layout; see
 * docs/gc-interfaces-design.md, 18.9), and offset 0 of the whole nursery is
 * below them.  So, for the length of each verified minor collection, native
 * code gives it the window that holds just the blocks (native_window_open),
 * and restores the whole nursery after (native_window_close).  The window
 * is closed whenever anything else runs: pacing, the barrier
 * (modify_field reads minor_base_addr and minor_heap_size_u64) and the
 * program all see the whole nursery. */
#define VERGC_WINDOW_MIN ((uint64_t)(Max_young_wosize + 1) * 8)

/* VERGC_CHECK_NURSERY: the walk minor_chain_valid and minor_chain_no_infix
 * make (wosize = header >> 10, tag = header & 0xFF), and the nursery's
 * configuration, checked before the verified collection runs. */
static void nursery_check_walk(void) {
    const uint8_t *d = gc_gen_heap.minor.data;
    uint64_t size = minor_heap_size_u64;
    uint64_t bump = *gc_gen_heap.minor.bump_ref;
    uint64_t pos = 0;
    if (d != minor_base || (uint64_t)(uintptr_t)d != minor_base_addr ||
        (uint64_t)gc_gen_heap.minor.size != size ||
        (uint64_t)minor_heap_size_sz != size || (uint64_t)queue_size_sz != size / 8 ||
        size % 8 != 0 || size < 32 || size < VERGC_WINDOW_MIN ||
        bump % 8 != 0 || bump > size)
        caml_fatal_error("verified gen GC: nursery check: bad configuration "
                         "(size %lu, bump %lu)", (unsigned long)size, (unsigned long)bump);
    while (pos + 8 <= bump) {
        uint64_t hd = *(const uint64_t *)(d + pos);
        uint64_t wz = hd >> 10;
        if (wz == 0)
            caml_fatal_error("verified gen GC: nursery check: wosize 0 at offset %lu "
                             "(bump %lu)", (unsigned long)pos, (unsigned long)bump);
        if ((hd & 0xFF) == Infix_tag)
            caml_fatal_error("verified gen GC: nursery check: Infix_tag header at "
                             "offset %lu", (unsigned long)pos);
        if (wz > (bump - pos) / 8 - 1)
            caml_fatal_error("verified gen GC: nursery check: block at offset %lu "
                             "(wosize %lu) passes bump %lu", (unsigned long)pos,
                             (unsigned long)wz, (unsigned long)bump);
        pos += (wz + 1) * 8;
    }
    if (pos != bump)
        caml_fatal_error("verified gen GC: nursery check: walk ends at %lu, not bump %lu",
                         (unsigned long)pos, (unsigned long)bump);
    check_walks++;
    if (bump != 0) check_nonempty++;
}

#ifdef NATIVE_CODE
/* The window: base young_ptr, size and bump the bytes used.  When those are
 * fewer than VERGC_WINDOW_MIN, a padding block goes just below young_ptr:
 * one dead Abstract_tag (no-scan) block, nothing points to it, bringing the
 * size to VERGC_WINDOW_MIN, or to 16 bytes of padding when only 8 would be
 * needed (the chain allows no wosize 0).  That fits: the nursery has at
 * least VERGC_WINDOW_MIN + 8 bytes (ensure_heap), so below young_ptr there
 * are nursery - used >= pad bytes.  An empty nursery: the top
 * VERGC_WINDOW_MIN bytes, bump 0, no block written.  A full one needs no
 * padding (used = the nursery >= VERGC_WINDOW_MIN). */
static void native_window_open(void) {
    uint8_t *ptr = (uint8_t *)Caml_state->_young_ptr;
    uint8_t *lo  = (uint8_t *)Caml_state->_young_alloc_start;
    uint8_t *hi  = (uint8_t *)Caml_state->_young_alloc_end;
    uint8_t *base;
    uint64_t size, bump;
    if (ptr < lo || ptr > hi || ((uintptr_t)ptr & 7) != 0)
        caml_fatal_error("verified gen GC: young_ptr outside the nursery at a minor collection");
    uint64_t used = (uint64_t)(hi - ptr);
    if (used == 0) {
        base = hi - VERGC_WINDOW_MIN;
        size = VERGC_WINDOW_MIN;
        bump = 0;
    } else {
        uint64_t pad = 0;
        if (used < VERGC_WINDOW_MIN) {
            pad = VERGC_WINDOW_MIN - used;
            if (pad < 16) pad = 16;
        }
        if (pad > (uint64_t)(ptr - lo))
            caml_fatal_error("verified gen GC: no room below the nursery's blocks "
                             "for the padding block");
        base = ptr - pad;
        if (pad != 0) {
            *(header_t *)base = Make_header(Wsize_bsize(pad) - 1, Abstract_tag, 0);
            if (nursery_check) check_padded++;
        }
        size = used + pad;
        bump = size;
    }
    gc_gen_heap.minor.data = base;
    gc_gen_heap.minor.size = (size_t)size;
    minor_base = base;
    minor_base_addr = (uint64_t)(uintptr_t)base;
    minor_heap_size_u64 = size;
    *gc_gen_heap.minor.bump_ref = bump;
    krmlinit_globals();
    if (vergc_ff) vergc_ff_sync_heap();
    if (alloc_pages) pages_sync_nursery();
}

/* The whole nursery again.  The collection emptied it (bump 0); young_ptr
 * is reset by the caller (vergc_native_reset_young_ptr). */
static void native_window_close(void) {
    if (nursery_check && *gc_gen_heap.minor.bump_ref != 0)
        caml_fatal_error("verified gen GC: nursery check: bump %lu after a collection",
                         (unsigned long)*gc_gen_heap.minor.bump_ref);
    gc_gen_heap.minor.data = nursery_data;
    gc_gen_heap.minor.size = (size_t)nursery_bytes;
    minor_base = nursery_data;
    minor_base_addr = (uint64_t)(uintptr_t)nursery_data;
    minor_heap_size_u64 = nursery_bytes;
    *gc_gen_heap.minor.bump_ref = 0;
    krmlinit_globals();
    if (vergc_ff) vergc_ff_sync_heap();
    if (alloc_pages) pages_sync_nursery();
}
#endif

/* VERGC_CHECK_HEAP: the part of first-fit's invariant (FFWrite.fshape,
 * design doc §18.20) that akhil's collector state does not state, which
 * GC_Impl_FFMinorGen_minor_collect asks of the caller:
 *   - the walk of the major heap's blocks from zero_addr (header at the
 *     address, wosize = header >> 10, the next header (wosize + 1) words
 *     on) ends exactly at the end of the heap (W.reaches g zero_addr
 *     heap_size);
 *   - every block that is not blue (colour bits 8-9 = 2) has wosize >= 1
 *     (FFAlloc.nz);
 *   - idle, no two adjacent blocks are both blue (the sweep's invariant at
 *     a finished cursor, FusedSweep.Inv.no_adjacent_free).
 * Checked in every mode, so that the condition can be seen to hold of
 * akhil's runtime as well. */
static void heap_check_walk(void) {
    const uint64_t end = heap_size_u64;
    const int idle = vergc_idle();
    uint64_t p = zero_addr;
    int prev_blue = 0;
    while (p < end) {
        if (end - p < 8)
            caml_fatal_error("verified gen GC: heap check: partial header at %#lx "
                             "(heap end %#lx)", (unsigned long)p, (unsigned long)end);
        uint64_t hd = *(const uint64_t *)(uintptr_t)p;
        uint64_t wz = hd >> 10;
        int blue = ((hd >> 8) & 3) == 2;
        if (!blue && wz == 0)
            caml_fatal_error("verified gen GC: heap check: block in use with wosize 0 "
                             "at %#lx (offset %lu)", (unsigned long)p,
                             (unsigned long)(p - zero_addr));
        if (idle && blue && prev_blue)
            caml_fatal_error("verified gen GC: heap check: two adjacent free blocks, "
                             "idle, the second at offset %lu (wosize %lu)",
                             (unsigned long)(p - zero_addr), (unsigned long)wz);
        if (wz > (end - p) / 8 - 1)
            caml_fatal_error("verified gen GC: heap check: block at offset %lu "
                             "(wosize %lu) passes the end of the heap",
                             (unsigned long)(p - zero_addr), (unsigned long)wz);
        prev_blue = blue;
        p += (wz + 1) * 8;
    }
    if (p != end)
        caml_fatal_error("verified gen GC: heap check: walk ends at %#lx, not %#lx",
                         (unsigned long)p, (unsigned long)end);
    heap_check_walks++;
    if (idle) heap_check_idle++;
}

/* Around every verified minor collection: the root gathering (which turns
 * nursery addresses into offsets) to the roots' write-back. */
static inline void nursery_begin(void) {
#ifdef NATIVE_CODE
    native_window_open();
#endif
    if (nursery_check) nursery_check_walk();
    if (heap_check && !alloc_pages && !vergc_ff) heap_check_walk();   /* VERGC_FF=1: ff_bridge.c's */
}

static inline void nursery_end(void) {
#ifdef NATIVE_CODE
    native_window_close();
#endif
}

/* --- The verified minor collection, as VERGC_MINOR chooses --- */

/* VERGC_MINOR=compare: the inputs of a collection, kept to run it twice, and
 * akhil's results.  Allocated at the first comparison. */
static uint8_t  *cmp_heap0, *cmp_heap_a;   /* the major heap, before / akhil's */
static uint8_t  *cmp_nursery0;             /* the nursery bytes, before */
static uint64_t *cmp_roots0, *cmp_roots_a; /* the roots, before / akhil's */
static size_t    cmp_roots_cap;
static uint64_t *cmp_fwd_a;                /* akhil's forwarding array */
static size_t    cmp_heap_cap, cmp_nursery_cap, cmp_fwd_cap; /* their sizes */

static void *cmp_alloc(void *p, size_t bytes) {
    void *q = realloc(p, bytes == 0 ? 1 : bytes);
    if (!q) caml_fatal_error("verified gen GC: compare: cannot allocate %lu bytes",
                             (unsigned long)bytes);
    return q;
}

static void compare_fail(const char *what, uint64_t at) {
    caml_fatal_error("verified gen GC: VERGC_MINOR=compare: akhil's and our minor "
                     "collection differ: %s (at %lu), collection %lu", what,
                     (unsigned long)at, (unsigned long)stat_compares + 1);
}

/* The first byte offset where two buffers differ (they are known to). */
static uint64_t first_diff(const uint8_t *a, const uint8_t *b, size_t n) {
    size_t i;
    for (i = 0; i < n; i++) if (a[i] != b[i]) return (uint64_t)i;
    return (uint64_t)n;
}

/* Both minor collections on the same input: akhil's, then, the input
 * restored, ours.  Ours is kept.  minor_collect reads and writes the major
 * heap, the free-list head, the phase record (its caches), the nursery and
 * its bump, the roots, the forwarding array and the queue; it reads the
 * slots.  The queue's contents are scratch (neither result depends on
 * them), the mark state is not touched. */
static bool compare_minor_collect(uint64_t *roots, size_t nroots,
                                  uint64_t *slots, size_t nslots) {
    const size_t heap_bytes = (size_t)(heap_size_u64 - zero_addr);
    uint8_t *heap = (uint8_t *)(uintptr_t)zero_addr;
    uint8_t *nursery = gc_gen_heap.minor.data;
    const size_t nursery_sz = (size_t)minor_heap_size_u64;
    const size_t fwd_bytes = (size_t)queue_size_sz * sizeof(uint64_t);

    /* The sizes can change between collections (Gc.set resizes the
     * nursery; native narrows it to the used window), so grow as needed. */
    if (heap_bytes > cmp_heap_cap) {
        cmp_heap0 = cmp_alloc(cmp_heap0, heap_bytes);
        cmp_heap_a = cmp_alloc(cmp_heap_a, heap_bytes);
        cmp_heap_cap = heap_bytes;
    }
    if (nursery_sz > cmp_nursery_cap) {
        cmp_nursery0 = cmp_alloc(cmp_nursery0, nursery_sz);
        cmp_nursery_cap = nursery_sz;
    }
    if (fwd_bytes > cmp_fwd_cap) {
        cmp_fwd_a = cmp_alloc(cmp_fwd_a, fwd_bytes);
        cmp_fwd_cap = fwd_bytes;
    }
    if (nroots > cmp_roots_cap) {
        cmp_roots0 = cmp_alloc(cmp_roots0, nroots * sizeof(uint64_t));
        cmp_roots_a = cmp_alloc(cmp_roots_a, nroots * sizeof(uint64_t));
        cmp_roots_cap = nroots;
    }

    /* The input. */
    memcpy(cmp_heap0, heap, heap_bytes);
    memcpy(cmp_nursery0, nursery, nursery_sz);
    if (nroots) memcpy(cmp_roots0, roots, nroots * sizeof(uint64_t));
    const uint64_t fp0 = *gc_gen_heap.fp_ref;
    const phase_state ph0 = *gc_gen_heap.phase_ref;
    const uint64_t bump0 = *gc_gen_heap.minor.bump_ref;

    /* akhil's. */
    bool ok_a = minor_collect(gc_gen_heap, roots, nroots, gc_fwd_arr, gc_queue,
                              slots, nslots);
    memcpy(cmp_heap_a, heap, heap_bytes);
    if (nroots) memcpy(cmp_roots_a, roots, nroots * sizeof(uint64_t));
    memcpy(cmp_fwd_a, gc_fwd_arr, fwd_bytes);
    const uint64_t fp_a = *gc_gen_heap.fp_ref;
    const phase_state ph_a = *gc_gen_heap.phase_ref;
    const uint64_t bump_a = *gc_gen_heap.minor.bump_ref;

    /* The input again. */
    memcpy(heap, cmp_heap0, heap_bytes);
    memcpy(nursery, cmp_nursery0, nursery_sz);
    if (nroots) memcpy(roots, cmp_roots0, nroots * sizeof(uint64_t));
    *gc_gen_heap.fp_ref = fp0;
    *gc_gen_heap.phase_ref = ph0;
    *gc_gen_heap.minor.bump_ref = bump0;
    memset(gc_fwd_arr, 0, fwd_bytes);

    /* Ours. */
    bool ok = GC_Impl_FFMinorGen_minor_collect(gc_gen_heap, roots, nroots, gc_fwd_arr,
                                               gc_queue, slots, nslots);

    if (ok != ok_a) compare_fail("ok flag", (uint64_t)ok);
    if (!ok) { stat_compares++; return ok; }   /* fatal next; the heaps may differ */
    if (memcmp(heap, cmp_heap_a, heap_bytes) != 0)
        compare_fail("major heap, byte offset", first_diff(heap, cmp_heap_a, heap_bytes));
    if (*gc_gen_heap.fp_ref != fp_a) compare_fail("free-list head", *gc_gen_heap.fp_ref);
    if (gc_gen_heap.phase_ref->ps_kind != ph_a.ps_kind ||
        gc_gen_heap.phase_ref->ps_cursor != ph_a.ps_cursor ||
        gc_gen_heap.phase_ref->ps_swept_tail != ph_a.ps_swept_tail ||
        gc_gen_heap.phase_ref->ps_last_fragment != ph_a.ps_last_fragment)
        compare_fail("phase record", gc_gen_heap.phase_ref->ps_kind);
    if (*gc_gen_heap.minor.bump_ref != bump_a) compare_fail("bump", *gc_gen_heap.minor.bump_ref);
    {
        size_t i;
        for (i = 0; i < nursery_sz; i++)
            if (nursery[i] != 0) compare_fail("nursery not cleared, offset", (uint64_t)i);
    }
    if (nroots && memcmp(roots, cmp_roots_a, nroots * sizeof(uint64_t)) != 0)
        compare_fail("roots, byte offset",
                     first_diff((const uint8_t *)roots, (const uint8_t *)cmp_roots_a,
                                nroots * sizeof(uint64_t)));
    if (memcmp(gc_fwd_arr, cmp_fwd_a, fwd_bytes) != 0)
        compare_fail("forwarding array, byte offset",
                     first_diff((const uint8_t *)gc_fwd_arr, (const uint8_t *)cmp_fwd_a,
                                fwd_bytes));
    stat_compares++;
    return ok;
}

/* The verified minor collection, at the collector's phase: akhil's
 * minor_collect or ours (VERGC_MINOR), with the same arguments and the same
 * contract (ours asks first-fit's invariant too: VERGC_CHECK_HEAP).  The
 * forwarding array must be zero. */
static bool run_minor_collect(uint64_t *roots, size_t nroots,
                              uint64_t *slots, size_t nslots) {
    uint64_t t0 = time_minor ? now_ns() : 0;
    bool ok;
    switch (minor_mode) {
    case MINOR_FF:
        ok = GC_Impl_FFMinorGen_minor_collect(gc_gen_heap, roots, nroots, gc_fwd_arr,
                                              gc_queue, slots, nslots);
        break;
    case MINOR_COMPARE:
        ok = compare_minor_collect(roots, nroots, slots, nslots);
        break;
    default:
        ok = minor_collect(gc_gen_heap, roots, nroots, gc_fwd_arr, gc_queue,
                           slots, nslots);
    }
    if (time_minor) pause_add(&pause_mcall, now_ns() - t0);
    return ok;
}

/* ===================================================================
 * Pages mode (VERGC_ALLOC=pages; stw and incremental; design doc §18.23, §18.24)
 * ===================================================================
 *
 * Every operation on the pages collector's state is one of the verified
 * wrappers of GC.Impl.Pages.TopMark / GC.Impl.Pages.TopRt, each from
 * crep3 to crep3 (design doc §18.15, §18.22): init_rt at start-up, alloc_rt
 * for a major allocation, write3s (and grow_rt) for the barrier, minor_rt
 * for a minor collection (in every phase), full_rt for a stw cycle;
 * incremental, start3 to start a cycle (pages_start_cycle), slice3 for a
 * mark slice and sweep_rt for a sweep slice (pages_major_slice), at
 * 4.14's pacing (paced_slice) as in first-fit mode.  Each is passed the
 * state by value, but write3s by address.  The bridge keeps it in vergc_pc;
 * its nursery record is gc_gen_heap.minor, copied when that changes
 * (pages_sync_nursery: start-up, and native code's nursery window, narrowed
 * during a collection and restored after).  VERGC_CHECK_HEAP=1 compares the
 * two at every write.
 *
 * What the bridge owes in this mode (trusted, as with first-fit):
 *   - the start state: init_rt requires a zero heap (the heap is calloc'd;
 *     see pages_init), so that the heap is zero is trusted, as first-fit's
 *     start state is;
 *   - the arrays of the state have the lengths init_rt asks (pages_raw: one
 *     page record per page, the word array w_len = 272 words, computed from
 *     GC.Impl.Pages.State's offsets below), the nursery and the mark cells
 *     are as in first-fit mode;
 *   - the program's events are the ones the wrappers are given: a block it
 *     allocates (alloc_rt, every field Val_unit) is initialised by raw stores
 *     of values that are not young (stock's rule) or by caml_initialize (then
 *     write3s); every other store into a major field is caml_modify
 *     (write3s); young allocation is minor_alloc and the inline fast path, as
 *     first-fit;
 *   - the field's block is scannable: write3s is given the field's address
 *     only, and requires (its block and index are ghost) that a block of the
 *     heap hold the field and be scannable.  The runtime never calls
 *     caml_modify, caml_initialize on a field of a block whose tag is
 *     No_scan_tag or more.  Nothing looks at the block unless
 *     VERGC_CHECK_HEAP=1: then every write finds it (pages_block_of: page
 *     arithmetic and the page records, below), and one that is no-scan, free
 *     or infix, or does not hold the field, is fatal (pages_check_field);
 *   - the roots: the young roots handed to minor_rt are the program's roots
 *     that are nursery blocks (as offsets, in the order caml_do_roots
 *     gives them), written back from what minor_rt returns; the major roots
 *     handed to full_rt are the roots that are blocks of the major heap
 *     after the minor collection (Own.mr_ok); slots outside both heaps that
 *     caml_modify remembered in caml_ref_table (static data) are roots too;
 *   - a failed minor_rt or full_rt (the model's OutOfRoom) is fatal, as a
 *     failed promotion is in first-fit mode.
 * The page invariant itself, the remembered set's soundness and the
 * representation of the heap are the wrappers' postconditions. */

/* GC.Impl.Pages.State.w_len: o_ns + n_cls, with n_cls = 31, n_lists =
 * n_small + 1 = 17, small_max = 128: o_at 31, o_lg 62, o_mt 79, o_cf 81,
 * o_cl 210, o_ns 241. */
#define VERGC_PAGES_W_LEN   272
#define VERGC_PAGES_O_HINT  79         /* o_mt: no page below it is free */
#define VERGC_PAGES_O_EPOCH 80         /* o_mt + 1: a page swept in this sweep has sep = it */
#define VERGC_PAGES_O_LARGE 62         /* o_lg: the list of free chunks in runs */
#define VERGC_PAGE_BYTES    32768ULL   /* page_wsize 4096 words */
#define VERGC_PAGES_TBL0    1024       /* the remembered table's first capacity */

/* GC.Spec.Pages.Params.cls_list: the words of a slot of each class. */
static const uint64_t vergc_page_cls[31] = {
    2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 17, 19, 22, 25, 28, 32, 33, 37, 42,
    47, 53, 59, 65, 73, 81, 89, 99, 108, 118, 128 };

static size_t    pages_np;          /* n_pages */
static uint32_t *pages_run_head;    /* VERGC_CHECK_HEAP=1 only: a cache of each run
                                     * continuation's head page (pages_block_of) */

static void pages_room_init(void);

static void pages_init(void) {
    if (heap_size_u64 - zero_addr < 16 + VERGC_PAGE_BYTES)
        caml_fatal_error("verified gen GC: VERGC_ALLOC=pages needs a heap of at least one page");
    pages_np = (size_t)((heap_size_u64 - zero_addr - 16) / VERGC_PAGE_BYTES);
    vergc_pc.heap = gc_gen_heap.major;
    vergc_pc.t.tpm = (GC_Impl_Pages_State_prec *)calloc(pages_np, sizeof(GC_Impl_Pages_State_prec));
    vergc_pc.t.tw = (uint64_t *)calloc(VERGC_PAGES_W_LEN, sizeof(uint64_t));
    vergc_pc.pr = (uint8_t *)calloc(1, sizeof(uint8_t));
    vergc_pc.cr = (uint64_t *)calloc(1, sizeof(uint64_t));
    pages_sync_nursery();
    vergc_pc.tcap = VERGC_PAGES_TBL0;
    vergc_pc.tb = (uint64_t *)calloc(VERGC_PAGES_TBL0, sizeof(uint64_t));
    vergc_pc.tn = (size_t *)calloc(1, sizeof(size_t));
    /* akhil's mark cells, as ensure_heap set them up: stack empty, flag
     * down, no position (TopMark.mstate at Idle, scan_none). */
    vergc_pc.stk = gc_gen_heap.mark_stack;
    vergc_pc.ovr = gc_gen_heap.mark_overflow;
    vergc_pc.mcur = gc_gen_heap.mark_cur;
    vergc_pc.mfld = gc_gen_heap.mark_field;
    vergc_pc.mrc = gc_gen_heap.mark_rescan;
    vergc_pc.mwr = gc_gen_heap.mark_words;
    pages_room_init();
    if (heap_check) pages_run_head = (uint32_t *)calloc(pages_np, sizeof(uint32_t));
    if (!vergc_pc.t.tpm || !vergc_pc.t.tw || !vergc_pc.pr || !vergc_pc.cr ||
        !vergc_pc.tb || !vergc_pc.tn || (heap_check && !pages_run_head))
        caml_fatal_error("verified gen GC: cannot allocate the pages state");
    /* Start-up: TopRt.init_rt (proved; design doc §18.22, option 2), init3
     * without zeroing the heap.  Its precondition, a zero heap, is the
     * trusted part, as init_rt's is for first-fit (ff_bridge.c): the major
     * heap is calloc'd (ensure_heap) and nothing writes it before this call
     * in pages mode.  (Zeroing it, as init3 does, would write the spec heap
     * [0, heap_size), which under the NULL-base trick is the whole address
     * space below the heap.) */
    if (!GC_Impl_Pages_TopRt_init_rt(vergc_pc))
        caml_fatal_error("verified gen GC: VERGC_ALLOC=pages: init_rt found no page");
    barrier_stats_init();
}

/* The first-field address of the block holding the major field at `a`
 * (VERGC_CHECK_HEAP=1 only, for pages_check_field: write3s is given the
 * field's address and does not need the block).  A pool page (code 1) holds
 * slots of its class's size from the page start, each a header and then the
 * fields.  A run (code 2 on its head page, 3 on each continuation, arg the head's
 * length in pages) holds blocks back to back from the head page's start
 * (new_run_h: the block, then the leftover as a free chunk, from which
 * later large blocks are carved), so the block is found by walking the
 * headers from there.  A continuation's head is found by walking the page
 * records back, and cached: a cached head h is still right when h is a run
 * head whose length covers the page (the page invariant then makes every
 * page between them its continuation). */
static inline uint64_t pages_block_of(uint64_t a) {
    size_t p = (size_t)((a - zero_addr) / VERGC_PAGE_BYTES);
    const GC_Impl_Pages_State_prec *tpm = vergc_pc.t.tpm;
    uint64_t base = zero_addr + (uint64_t)p * VERGC_PAGE_BYTES;
    if (__builtin_expect(tpm[p].pcode == 1, 1)) {
        uint64_t sb = vergc_page_cls[tpm[p].parg] * 8;
        return base + ((a - base) / sb) * sb + 8;
    }
    if (tpm[p].pcode == 3) {
        size_t h = pages_run_head[p];
        if (!(h < p && tpm[h].pcode == 2 && h + tpm[h].parg > p)) {
            h = p;
            while (h > 0 && tpm[h].pcode == 3) h--;
            pages_run_head[p] = (uint32_t)h;
        }
        p = h;
    }
    {
        uint64_t b = zero_addr + (uint64_t)p * VERGC_PAGE_BYTES;
        uint64_t end = b + tpm[p].parg * VERGC_PAGE_BYTES;
        while (b < end) {
            uint64_t wz = *(const uint64_t *)(uintptr_t)b >> 10;
            uint64_t next = b + (wz + 1) * 8;
            if (a < next) return b + 8;
            b = next;
        }
    }
    caml_fatal_error("verified gen GC: pages mode: no block holds the major field %#lx",
                     (unsigned long)a);
}

/* VERGC_CHECK_HEAP=1 in pages mode: what write3s requires of the block
 * holding the field and C otherwise trusts.  The field is in a page in use,
 * and the block pages_block_of found is scannable (not no-scan, not free,
 * not Infix_tag) and holds it. */
static void pages_check_field(uint64_t a, uint64_t obj) {
    size_t p = (size_t)((a - zero_addr) / VERGC_PAGE_BYTES);
    uint8_t code = vergc_pc.t.tpm[p].pcode;
    uint64_t hd = *(const uint64_t *)(uintptr_t)(obj - 8);
    uint64_t wz = hd >> 10;
    if (Tag_hd(hd) >= No_scan_tag)
        caml_fatal_error("verified gen GC: pages heap check: write to field %#lx of a "
                         "no-scan block %#lx (header %#lx)", (unsigned long)a,
                         (unsigned long)obj, (unsigned long)hd);
    if ((code != 1 && code != 2 && code != 3) || ((hd >> 8) & 3) == 2 ||
        Tag_hd(hd) == Infix_tag ||
        a < obj || a >= obj + wz * 8 || (a - obj) % 8 != 0)
        caml_fatal_error("verified gen GC: pages heap check: field %#lx: page %lu code %u, "
                         "block %#lx header %#lx", (unsigned long)a, (unsigned long)p,
                         (unsigned)code, (unsigned long)obj, (unsigned long)hd);
    heap_check_walks++;
}

/* VERGC_CHECK_HEAP=1, before a major write: the block holding the field,
 * looked up and checked, and the state's nursery record. */
static __attribute__((noinline)) void pages_check_write(uint64_t a) {
    pages_check_field(a, pages_block_of(a));
    if (memcmp(&vergc_pc.mh, &gc_gen_heap.minor, sizeof vergc_pc.mh) != 0)
        caml_fatal_error("verified gen GC: pages heap check: the state's nursery record "
                         "is not gc_gen_heap.minor");
}

/* The remembered table is full: a table twice its size (grow_rt copies it;
 * the old one is the bridge's again). */
static void pages_grow_table(void) {
    size_t ncap = vergc_pc.tcap * 2;
    uint64_t *nt = (uint64_t *)malloc(ncap * sizeof(uint64_t));
    uint64_t *old = vergc_pc.tb;
    if (!nt) caml_fatal_error("verified gen GC: cannot grow the pages remembered table");
    vergc_pc = GC_Impl_Pages_TopRt_grow_rt(vergc_pc, nt, ncap);
    free(old);
}

static uint64_t stat_pages_writes = 0, stat_pages_grows = 0;

/* VERGC_BARRIER_STATS=1 (measurement only): the pages barrier's calls and
 * time, split into the block lookup and its check (pages_check_write, only
 * with VERGC_CHECK_HEAP=1; about the clock's cost otherwise) and write3s
 * (with any table growth), printed at exit.  The clock's own cost per
 * reading pair, measured at start-up, is printed too, so it can be
 * subtracted. */
static int      barrier_stats = 0;
static int      pages_write_slow = 0;   /* barrier_stats or heap_check: pages_write_checked */
static uint64_t bar_lookup_ns = 0, bar_write_ns = 0, bar_clock_ns = 0;

static void print_barrier_stats(void) {
    fprintf(stderr, "vergc-barrier: writes=%lu grows=%lu lookup_ns=%lu write3_ns=%lu "
            "clock_pair_ns=%lu\n", (unsigned long)stat_pages_writes,
            (unsigned long)stat_pages_grows, (unsigned long)bar_lookup_ns,
            (unsigned long)bar_write_ns, (unsigned long)bar_clock_ns);
}

/* --- Pages mode's room for a promotion --- */
/*
 * A promotion that finds no room is the model's OutOfRoom, fatal at run time
 * (policy, so trusted: the wrappers' theorems hold for every order of
 * events).  This check keeps it from happening, as follows.
 *
 * What the allocator can use (the page invariant, GC.Spec.Pages.Inv):
 *   - a block of at most 128 words (header included) takes a slot of its
 *     class: a free slot of a swept page of that class if there is one
 *     (avail_ok), otherwise a slot of any free page, which then holds
 *     ns = 4096 / cls slots of the class;
 *   - a larger young block (at most Max_young_whsize = 257 words) is carved
 *     from a listed free chunk if one is large enough, otherwise from any
 *     free page, whose rest is then listed.
 * Free pages serve every class, in every phase; a free slot serves its own
 * class only, and, mid-sweep, only once the sweep has passed its page (the
 * sweep's start empties the lists; the old count stays in the record).
 *
 * NEED(nursery), an upper bound on the free pages a minor collection takes.
 * It promotes each young block at most once, at its own size.  So with n_c
 * the nursery's blocks of class c, and f_c the free slots of c in swept
 * pages, class c takes at most ceil((n_c - f_c) / ns_c) pages.  The large
 * ones, L words in all, take at most ceil(L / 3840): a further page is
 * started only when the last one's chunk is smaller than the block, at most
 * 256 words, so at least 3840 words of it are in use.  (Listed chunks are
 * not counted.)
 *
 * WORST(w), NEED for any nursery of w words, with no free slot counted: a
 * page that is used up holds at least pages_min_fill words of blocks (3681,
 * of 9-word blocks in 10-word slots), and each of the 31 classes and the
 * large blocks may start one page it does not use up: w / pages_min_fill +
 * 32.
 *
 * RESERVE = WORST(a whole nursery).  The invariant kept between events:
 *
 *     (R)  the free pages are at least RESERVE.
 *
 *   - A minor collection runs only if the free pages are at least NEED +
 *     RESERVE (pages_room_low): it cannot fail, and (R) holds after it.
 *   - Otherwise a collection runs: mid-cycle the cycle is finished, which
 *     promotes nothing and only frees pages, and if that is not enough a
 *     whole collection.  Its own minor collection takes at most WORST <=
 *     RESERVE pages, so by (R) it cannot fail.
 *   - A minor collection that only starts a cycle (pages_start_full) is
 *     checked in the same way.
 *   - A direct major allocation runs only if it leaves (R)
 *     (pages_room_for_alloc), or after a whole collection.
 *   - Marking, sweeping and a cycle's start take no page (start3's own
 *     minor collection has an empty nursery).
 *
 * So a promotion can fail only if a whole collection leaves fewer free pages
 * than RESERVE and the next nursery's NEED (RESERVE is 103 pages, 3.2 MB,
 * for the default nursery): the heap, which does not grow, is full of live
 * blocks and of pages partly used by them.  Nothing can then be promised.
 * The minor collection right after a whole one, with nothing promoted or
 * allocated directly between, runs without a further collection: that would
 * promote the same nursery first and find next to nothing to free.  The one
 * after it is checked again.
 *
 * Keeping pages.  A sweep gives back many slots but few whole pages, so a
 * page opened for a class is mostly lost to the others.  Waiting for (R)
 * alone let the free pages drain away, class by class, while slots full of
 * garbage were waiting for a collection; then whole collections could not
 * restore (R) (livegraph).  So when the free pages would not hold WORST of
 * this nursery and the next together, a collection also runs
 *   - if this nursery would open a page (NEED > 0), or
 *   - one step earlier, while it still opens none: if some class could not
 *     hold two nurseries like this one in its free slots, and could just
 *     after the last whole collection (otherwise its blocks are live, and a
 *     collection would not help).
 * The check before this one collected in all those cases and also when every
 * class had slots enough.
 *
 * stw: a collection runs earlier still, if this nursery would open a page and
 * fewer than RESERVE + 1/PAGES_KEEP of the pages above RESERVE that the last
 * whole collection left are free (pages_keep).  Otherwise the class in most
 * demand takes nearly all of them before the next collection, and a class
 * whose live blocks grow later has none left: it then calls for collections
 * alone, while the first class's slots stay free (livegraph: arrays, then
 * boxed floats).
 *
 * stw also collects when the free pages are fewer than RESERVE + PAGES_AHEAD
 * times NEED, that is, would not hold PAGES_AHEAD nurseries like this one,
 * if some class is short of slots that was not just after the last whole
 * collection.  With few pages free after a collection, 1/PAGES_KEEP of them
 * is less than the two nurseries' WORST above; without this a class whose
 * slots had just run out took its last pages before the next collection, for
 * good, and a tight heap failed (livegraph).  NEED, not WORST: when a nursery
 * opens few pages the collection would be wasted.  And if every short class
 * was short already, its slots hold live blocks: collecting then as well made
 * a tight heap fail that had finished without it (binarytrees).
 *
 * Both only add collections, so the argument above stands.
 *
 * The first version of this check (design doc §18.24) also counted free
 * slots and failed: it counted them for all classes together, as words, and
 * kept no reserve for the collection's own minor collection.
 *
 * VERGC_CHECK_HEAP=1 checks NEED at every minor collection (pages_minor). */

static uint8_t  pages_cls_of[129];      /* the class of a block of so many words */
static uint64_t pages_min_fill;
static uint64_t pages_reserve;          /* RESERVE */
static uint64_t pages_spare = 0;        /* at least this many free pages above RESERVE;
                                         * 0 after a minor collection (not known) */
static int      pages_fresh = 0;        /* nothing promoted or allocated since a whole
                                         * collection */
static uint32_t pages_short_after = 0;  /* the classes short of slots just after it */
#define PAGES_KEEP 4
static uint64_t pages_keep = 0;         /* stw: below this many free pages, no new page
                                         * without a whole collection (0: no limit) */
#define PAGES_AHEAD 3                   /* stw: the nurseries like this one to have pages for */
static int      pages_full = 0;         /* the last whole collection run for a direct
                                         * allocation did not restore (R) */

static inline uint64_t pages_worst(uint64_t words) { return words / pages_min_fill + 32; }

static void pages_room_init(void) {
    const uint64_t page_w = VERGC_PAGE_BYTES / 8;
    uint64_t w;
    int c = 0;
    for (w = 0; w <= 128; w++) {
        while (vergc_page_cls[c] < w) c++;
        pages_cls_of[w] = (uint8_t)c;
    }
    pages_min_fill = page_w - (Max_young_whsize - 1);
    for (c = 0; c < 31; c++) {
        uint64_t least = c == 0 ? 2 : vergc_page_cls[c - 1] + 1;
        uint64_t fill = page_w / vergc_page_cls[c] * least;
        if (fill < pages_min_fill) pages_min_fill = fill;
    }
    pages_reserve = pages_worst(nursery_bytes / 8);
}

/* The free pages, counted up to `limit` (from the hint: none is below it). */
static uint64_t pages_free_upto(uint64_t limit) {
    const GC_Impl_Pages_State_prec *tpm = vergc_pc.t.tpm;
    uint64_t n = 0;
    size_t i;
    for (i = (size_t)vergc_pc.t.tw[VERGC_PAGES_O_HINT]; i < pages_np && n < limit; i++)
        if (tpm[i].pcode == 0) n++;
    return n;
}

/* stw, after a whole collection: the free pages to keep until the next one. */
static void pages_keep_set(void) {
    uint64_t n = pages_free_upto(UINT64_MAX);
    pages_keep = n > pages_reserve ? pages_reserve + (n - pages_reserve) / PAGES_KEEP : 0;
}

/* NEED for the young blocks laid end to end in [q, e); *free_pages: the free
 * pages now; *slots_short: the classes (bits) with too few free slots for
 * twice their blocks.  Blocks that do not parse (memprof can collect in the
 * middle of a reservation, which the collection itself does not allow
 * either): WORST. */
static uint64_t pages_need(const uint64_t *q, const uint64_t *e, uint64_t *free_pages,
                           uint32_t *slots_short) {
    const GC_Impl_Pages_State_prec *tpm = vergc_pc.t.tpm;
    const uint64_t epoch = vergc_pc.t.tw[VERGC_PAGES_O_EPOCH];
    const uint64_t worst = pages_worst((uint64_t)(e - q));
    uint64_t slots[31] = {0}, blocks[31] = {0}, large = 0, n = 0, need;
    size_t i;
    int c;
    for (i = 0; i < pages_np; i++) {
        if (tpm[i].pcode == 0) n++;
        else if (tpm[i].pcode == 1 && tpm[i].sep == epoch) slots[tpm[i].parg] += tpm[i].pnfree;
    }
    *free_pages = n;
    *slots_short = 0;
    while (q < e) {
        uint64_t wh = (*q >> 10) + 1;
        if (wh < 2 || wh > Max_young_whsize || wh > (uint64_t)(e - q)) return worst;
        if (wh <= 128) blocks[pages_cls_of[wh]]++; else large += wh;
        q += wh;
    }
    const uint64_t large_fill = VERGC_PAGE_BYTES / 8 - (Max_young_whsize - 1);
    need = (large + large_fill - 1) / large_fill;
    for (c = 0; c < 31; c++) {
        if (2 * blocks[c] > slots[c]) *slots_short |= 1u << c;
        if (blocks[c] > slots[c]) {
            uint64_t ns = VERGC_PAGE_BYTES / 8 / vergc_page_cls[c];
            need += (blocks[c] - slots[c] + ns - 1) / ns;
        }
    }
    return need < worst ? need : worst;
}

/* Before a minor collection of `bump` bytes: whether a collection runs
 * first (the rules above).  First with WORST for NEED, which a heap with room
 * passes after reading a few hundred page records. */
static int pages_room_low(uint64_t bump) {
    const uint64_t ahead = major_incremental ? 1 : PAGES_AHEAD;
    uint64_t most = ahead * pages_worst(bump / 8) + pages_reserve, free_pages, need;
    uint32_t slots_short, new_short;
    if (most < pages_keep) most = pages_keep;
    if (pages_free_upto(most) >= most) { pages_full = 0; pages_short_after = 0; return 0; }
#ifdef NATIVE_CODE
    need = pages_need((const uint64_t *)Caml_state->_young_ptr,
                      (const uint64_t *)Caml_state->_young_alloc_end, &free_pages, &slots_short);
#else
    need = pages_need((const uint64_t *)minor_base,
                      (const uint64_t *)(minor_base + bump), &free_pages, &slots_short);
#endif
    if (free_pages >= pages_reserve) pages_full = 0;
    if (pages_fresh) { pages_short_after = slots_short; return 0; }
    new_short = slots_short & ~pages_short_after;
    return free_pages < need + pages_reserve
        || (free_pages < pages_keep && need > 0)
        || (free_pages < ahead * need + pages_reserve && new_short != 0)
        || (free_pages < pages_worst((bump + nursery_bytes) / 8)
            && (need > 0 || new_short != 0));
}

/* Whether a direct allocation of `wh` words may leave fewer free pages than
 * RESERVE.  A small one takes a page only if its class has no free slot; a
 * large one is counted as all its pages, unless a listed chunk holds it. */
static int pages_alloc_low(uint64_t wh) {
    const uint64_t page_w = VERGC_PAGE_BYTES / 8;
    uint64_t k = 1, n;
    if (wh > 128) k = (wh + page_w - 1) / page_w;
    else if (vergc_pc.t.tw[pages_cls_of[wh]] != 0) return 0;
    if (k > pages_spare) {
        n = pages_free_upto(pages_reserve + k + 256);
        pages_spare = n > pages_reserve ? n - pages_reserve : 0;
        if (k > pages_spare) {
            uint64_t p = wh > 128 ? vergc_pc.t.tw[VERGC_PAGES_O_LARGE] : 0;
            while (p != 0) {
                if ((*(const uint64_t *)(uintptr_t)(p - 8) >> 10) + 1 >= wh) return 0;
                p = *(const uint64_t *)(uintptr_t)p;
            }
            return 1;
        }
        pages_full = 0;
    }
    pages_spare -= k;
    return 0;
}


static void barrier_stats_init(void) {
    const char *e = getenv("VERGC_BARRIER_STATS");
    pages_write_slow = heap_check;
    if (!(e && *e && strcmp(e, "0") != 0)) return;
    barrier_stats = pages_write_slow = 1;
    uint64_t t0 = now_ns(), t1 = t0;
    int i;
    for (i = 0; i < 100000; i++) t1 = now_ns();
    bar_clock_ns = (t1 - t0) / 100000;   /* one reading; a pair costs about this */
    atexit(print_barrier_stats);
}

/* write3s did nothing and returned false, which it does only when the slot
 * must be remembered and the table is full: the table grows and write3s
 * runs again. */
static __attribute__((noinline, cold)) void pages_write_full(uint64_t a, uint64_t w) {
    do {
        stat_pages_grows++;
        pages_grow_table();
    } while (!GC_Impl_Pages_TopMark_write3s(&vergc_pc, a, w));
}

/* The whole write when VERGC_CHECK_HEAP=1 or VERGC_BARRIER_STATS=1: the
 * check, then write3s, timed when statistics are on. */
static __attribute__((noinline, cold)) int pages_write_checked(uint64_t a, uint64_t w) {
    uint64_t t0 = barrier_stats ? now_ns() : 0;
    if (heap_check) pages_check_write(a);
    uint64_t t1 = barrier_stats ? now_ns() : 0;
    if (!GC_Impl_Pages_TopMark_write3s(&vergc_pc, a, w)) pages_write_full(a, w);
    if (barrier_stats) {
        uint64_t t2 = now_ns();
        stat_pages_writes++;
        bar_lookup_ns += t1 - t0;
        bar_write_ns += t2 - t1;
    }
    return 0;
}

/* caml_modify / caml_initialize of a major field: write3s, given the
 * state's address and the field's (the old value darkened while marking, the
 * value stored, the slot remembered in the state's table when the value is
 * young and the old one not).  That the block holding the field is scannable
 * is trusted, as in first-fit mode (ff_bridge.c, the head of the file).
 * The rare parts are above, out of line, to keep their register saves and
 * stack off the common write.  The runtime's caml_ref_table is not used:
 * returns 0.
 *
 * flatten, noinline: as ff_write, below. */
static __attribute__((noinline, flatten)) int pages_write(value *fp, value val) {
    uint64_t a = (uint64_t)(uintptr_t)fp;
    if (__builtin_expect(pages_write_slow, 0)) return pages_write_checked(a, (uint64_t)val);
    if (__builtin_expect(!GC_Impl_Pages_TopMark_write3s(&vergc_pc, a, (uint64_t)val), 0))
        pages_write_full(a, (uint64_t)val);
    return 0;
}

/* A major allocation: alloc_rt, every field Val_unit; 0 when no room. */
static inline uint64_t pages_alloc(mlsize_t wosize, uint8_t tag) {
    pages_fresh = 0;
    return GC_Impl_Pages_TopRt_alloc_rt(vergc_pc, (uint64_t)wosize, (uint64_t)tag,
                                        (uint64_t)Val_unit);
}

/* --- The pages minor collection --- */

/* The forwarding array zeroed before a minor collection or a cycle start,
 * as the verified calls require; except with the pages collection
 * (VERGC_MINOR=pages), whose wrappers zero it themselves: minor_rt, start3
 * and full_rt all begin with TopMinor.zero_fwd (minor_run3), so the bridge's
 * memset would be a second zeroing of the same 8 bytes per nursery word
 * (design doc §18.25).  akhil's and compare's runs need it zeroed. */
static inline void zero_fwd_for_call(void) {
    if (alloc_pages && minor_mode == MINOR_PAGES) return;
    memset(gc_fwd_arr, 0, (size_t)queue_size_sz * sizeof(uint64_t));
}

/* The young roots of one collection (offsets, in caml_do_roots' order) and
 * their slots; the major roots of a full collection. */
static uint64_t *py_vals;
static value   **py_locs;
static size_t    py_cap;
static uint64_t *pm_vals;
static size_t    pm_cap;

static void py_reserve(size_t n) {
    if (n <= py_cap) return;
    size_t cap = py_cap == 0 ? INIT_ROOTS : py_cap;
    while (cap < n) cap *= 2;
    py_vals = (uint64_t *)realloc(py_vals, cap * sizeof(uint64_t));
    py_locs = (value **)realloc(py_locs, cap * sizeof(value *));
    if (!py_vals || !py_locs) caml_fatal_error("verified gen GC: cannot grow the young roots");
    py_cap = cap;
}

/* VERGC_MINOR=akhil in pages mode (TEST ONLY, UNVERIFIED): akhil's
 * minor_collect on the pages heap, its promotions sent to alloc_rt by the
 * hooked `allocate`, on all the roots and the state's table; the table is
 * then emptied by hand. */
uint64_t vergc_akhil_pages_allocate(uint64_t wosize, uint64_t tag) {
    return pages_alloc((mlsize_t)wosize, (uint8_t)tag);
}

static bool akhil_pages_minor(void) {
    gen_heap_t h = gc_gen_heap;
    /* akhil's minor_collect promotes from its roots only, and forwards a
     * remembered slot only if its target was promoted: as in first-fit mode
     * (collect_minor_roots_and_refs), each remembered slot's young value is
     * a root too.  They are appended after the program's roots (root_locs
     * NULL: nothing to write back) and dropped after the run. */
    const size_t n0 = (size_t)root_count;
    size_t q;
    for (q = 0; q < *vergc_pc.tn; q++) {
        uint64_t v = *(uint64_t *)(uintptr_t)vergc_pc.tb[q];
        if (is_minor_absolute((value)v)) {
            root_reserve();
            root_values[root_count] = v - (uint64_t)(uintptr_t)minor_base;
            root_locs[root_count] = NULL;
            root_count++;
        }
    }
    vergc_akhil_pages_active = 1;
    bool ok = minor_collect(h, root_values, (size_t)root_count, gc_fwd_arr, gc_queue,
                            vergc_pc.tb, *vergc_pc.tn);
    vergc_akhil_pages_active = 0;
    root_count = n0;
    *vergc_pc.tn = 0;
    return ok;
}

/* VERGC_MINOR=compare in pages mode (TEST ONLY): akhil's (above), then the
 * input restored and ours; aborts unless the major heap, the page state,
 * the bump, the young roots and the table length agree.  Ours is kept. */
static uint8_t  *pcmp_tpm0, *pcmp_tpm_a, *pcmp_tw0, *pcmp_tw_a, *pcmp_tb0;
static size_t    pcmp_tb_cap;

static bool compare_pages_minor(size_t k0) {
    const size_t heap_bytes = (size_t)(heap_size_u64 - zero_addr);
    uint8_t *heap = (uint8_t *)(uintptr_t)zero_addr;
    uint8_t *nursery = gc_gen_heap.minor.data;
    const size_t nursery_sz = (size_t)minor_heap_size_u64;
    const size_t tpm_bytes = pages_np * sizeof(GC_Impl_Pages_State_prec);
    const size_t tw_bytes = VERGC_PAGES_W_LEN * sizeof(uint64_t);
    const size_t n = (size_t)root_count;
    size_t i;
    if (heap_bytes > cmp_heap_cap) {
        cmp_heap0 = cmp_alloc(cmp_heap0, heap_bytes);
        cmp_heap_a = cmp_alloc(cmp_heap_a, heap_bytes);
        cmp_heap_cap = heap_bytes;
    }
    if (nursery_sz > cmp_nursery_cap) {
        cmp_nursery0 = cmp_alloc(cmp_nursery0, nursery_sz);
        cmp_nursery_cap = nursery_sz;
    }
    if (n > cmp_roots_cap) {
        cmp_roots0 = cmp_alloc(cmp_roots0, n * sizeof(uint64_t));
        cmp_roots_a = cmp_alloc(cmp_roots_a, n * sizeof(uint64_t));
        cmp_roots_cap = n;
    }
    if (pcmp_tpm0 == NULL) {
        pcmp_tpm0 = cmp_alloc(NULL, tpm_bytes); pcmp_tpm_a = cmp_alloc(NULL, tpm_bytes);
        pcmp_tw0 = cmp_alloc(NULL, tw_bytes);   pcmp_tw_a = cmp_alloc(NULL, tw_bytes);
    }
    if (vergc_pc.tcap > pcmp_tb_cap) {
        pcmp_tb0 = cmp_alloc(pcmp_tb0, vergc_pc.tcap * sizeof(uint64_t));
        pcmp_tb_cap = vergc_pc.tcap;
    }

    /* The input. */
    memcpy(cmp_heap0, heap, heap_bytes);
    memcpy(cmp_nursery0, nursery, nursery_sz);
    if (n) memcpy(cmp_roots0, root_values, n * sizeof(uint64_t));
    memcpy(pcmp_tpm0, vergc_pc.t.tpm, tpm_bytes);
    memcpy(pcmp_tw0, vergc_pc.t.tw, tw_bytes);
    memcpy(pcmp_tb0, vergc_pc.tb, vergc_pc.tcap * sizeof(uint64_t));
    const uint8_t pr0 = *vergc_pc.pr;
    const uint64_t cr0 = *vergc_pc.cr;
    const size_t tn0 = *vergc_pc.tn;
    const uint64_t bump0 = *gc_gen_heap.minor.bump_ref;

    /* akhil's (the reference). */
    bool ok_a = akhil_pages_minor();
    memcpy(cmp_heap_a, heap, heap_bytes);
    if (n) memcpy(cmp_roots_a, root_values, n * sizeof(uint64_t));
    memcpy(pcmp_tpm_a, vergc_pc.t.tpm, tpm_bytes);
    memcpy(pcmp_tw_a, vergc_pc.t.tw, tw_bytes);
    const uint8_t pr_a = *vergc_pc.pr;
    const uint64_t cr_a = *vergc_pc.cr;
    const uint64_t bump_a = *gc_gen_heap.minor.bump_ref;

    /* The input again. */
    memcpy(heap, cmp_heap0, heap_bytes);
    memcpy(nursery, cmp_nursery0, nursery_sz);
    if (n) memcpy(root_values, cmp_roots0, n * sizeof(uint64_t));
    memcpy(vergc_pc.t.tpm, pcmp_tpm0, tpm_bytes);
    memcpy(vergc_pc.t.tw, pcmp_tw0, tw_bytes);
    memcpy(vergc_pc.tb, pcmp_tb0, vergc_pc.tcap * sizeof(uint64_t));
    *vergc_pc.pr = pr0;
    *vergc_pc.cr = cr0;
    *vergc_pc.tn = tn0;
    *gc_gen_heap.minor.bump_ref = bump0;
    memset(gc_fwd_arr, 0, (size_t)queue_size_sz * sizeof(uint64_t));

    /* Ours. */
    bool ok = GC_Impl_Pages_TopRt_minor_rt(vergc_pc, gc_fwd_arr, gc_queue, py_vals, k0);

    if (ok != ok_a) compare_fail("ok flag", (uint64_t)ok);
    if (!ok) { stat_compares++; return ok; }
    if (memcmp(heap, cmp_heap_a, heap_bytes) != 0)
        compare_fail("major heap, byte offset", first_diff(heap, cmp_heap_a, heap_bytes));
    if (memcmp(vergc_pc.t.tpm, pcmp_tpm_a, tpm_bytes) != 0)
        compare_fail("page records, byte offset",
                     first_diff((const uint8_t *)vergc_pc.t.tpm, pcmp_tpm_a, tpm_bytes));
    if (memcmp(vergc_pc.t.tw, pcmp_tw_a, tw_bytes) != 0)
        compare_fail("page words, byte offset",
                     first_diff((const uint8_t *)vergc_pc.t.tw, pcmp_tw_a, tw_bytes));
    if (*vergc_pc.pr != pr_a || *vergc_pc.cr != cr_a) compare_fail("phase or cursor", *vergc_pc.pr);
    if (*gc_gen_heap.minor.bump_ref != bump_a) compare_fail("bump", *gc_gen_heap.minor.bump_ref);
    if (*vergc_pc.tn != 0) compare_fail("table not emptied, length", *vergc_pc.tn);
    {
        size_t j = 0;
        for (i = 0; i < n; i++) {
            if (cmp_roots0[i] >= minor_heap_size_u64) continue;   /* not young */
            if (py_vals[j] != cmp_roots_a[i]) compare_fail("young root", (uint64_t)j);
            j++;
        }
    }
    stat_compares++;
    return ok;
}

/* The pages minor collection, roots gathered (root_values / root_locs) and
 * the forwarding array zeroed: the young roots handed to minor_rt (or the
 * test-only reference), then written back to their slots.  False is the
 * model's OutOfRoom (the state is then stopped). */
static bool pages_minor_run(void) {
    size_t i, k0 = 0;
    py_reserve((size_t)root_count + 1);
    for (i = 0; i < root_count; i++) {
        if (root_values[i] < minor_heap_size_u64) {
            py_vals[k0] = root_values[i];
            py_locs[k0] = root_locs[i];
            k0++;
        }
    }
    uint64_t t0 = time_minor ? now_ns() : 0;
    bool ok;
    switch (minor_mode) {
    case MINOR_AKHIL:
        ok = akhil_pages_minor();
        if (ok) write_back_rewritten_roots(root_values);
        if (time_minor) pause_add(&pause_mcall, now_ns() - t0);
        return ok;
    case MINOR_COMPARE:
        ok = compare_pages_minor(k0);
        break;
    default:
        ok = GC_Impl_Pages_TopRt_minor_rt(vergc_pc, gc_fwd_arr, gc_queue, py_vals, k0);
    }
    if (time_minor) pause_add(&pause_mcall, now_ns() - t0);
    if (ok)
        for (i = 0; i < k0; i++)
            if (py_locs[i] != NULL) *py_locs[i] = (value)(uintptr_t)py_vals[i];
    return ok;
}

/* pages_minor_run, and with VERGC_CHECK_HEAP=1 the bound the room check
 * rests on: it takes at most NEED free pages (pages_need). */
static bool pages_minor(void) {
    uint64_t need = 0, before = 0;
    uint32_t slots_short;
    pages_spare = 0;
    pages_fresh = 0;
    if (heap_check)
        need = pages_need((const uint64_t *)minor_base,
                          (const uint64_t *)(minor_base + *gc_gen_heap.minor.bump_ref), &before,
                          &slots_short);
    bool ok = pages_minor_run();
    if (heap_check && ok && pages_free_upto(before) + need < before)
        caml_fatal_error("verified gen GC: pages heap check: a minor collection took more "
                         "free pages than its bound (%lu before, %lu after, bound %lu)",
                         (unsigned long)before, (unsigned long)pages_free_upto(before),
                         (unsigned long)need);
    return ok;
}

/* The major roots of a full collection, after its minor collection wrote
 * the young ones back: every root that is a block of the major heap. */
static size_t pages_major_roots(void) {
    size_t i, km = 0;
    if (pm_cap < (size_t)root_count + 1) {
        pm_cap = (size_t)root_count + 1;
        pm_vals = (uint64_t *)realloc(pm_vals, pm_cap * sizeof(uint64_t));
        if (!pm_vals) caml_fatal_error("verified gen GC: cannot grow the major roots");
    }
    for (i = 0; i < root_count; i++) {
        uint64_t v = root_locs[i] != NULL ? (uint64_t)*root_locs[i] : root_values[i];
        if (v >= zero_addr + 8 && v < heap_size_u64 && v % 8 == 0) pm_vals[km++] = v;
    }
    return km;
}

/* --- Pages mode, incremental (design doc §18.24) --- */

/* The start of a cycle, right after a minor collection (do_minor_gc_core:
 * minor_rt, the young roots written back), Idle and the nursery empty:
 * start3 on the major roots (pages_major_roots, as full_rt is given them)
 * and no young root.  start3 runs a minor collection of its own (of the
 * empty nursery: it cannot fail) before the start, so it runs inside the
 * nursery bracket.  Native code: young_ptr is reset first, so that the
 * window sees the empty nursery (the caller resets it again). */
static void pages_start_cycle(void) {
    size_t km = pages_major_roots();
    uint64_t no_young = 0;
#ifdef NATIVE_CODE
    vergc_native_reset_young_ptr();
#endif
    nursery_begin();
    zero_fwd_for_call();
    bool ok = GC_Impl_Pages_TopMark_start3(vergc_pc, gc_fwd_arr, gc_queue, &no_young, 0,
                                           pm_vals, km);
    nursery_end();
    if (!ok) fatal_promotion_failed();
}

/* A cycle ended: if it was a whole collection's, nothing is promoted or
 * allocated since. */
static void pages_cycle_ended(void) {
    if (cyc_full_inc) pages_fresh = 1;
}

/* Before the minor collection that starts a cycle (not a whole
 * collection's): the room check (pages_room_low).  If there is too little, a
 * whole collection runs instead; returns whether it did. */
static int pages_start_full(void) {
#ifdef NATIVE_CODE
    vergc_sync_bump_ref_from_young_ptr();
#endif
    if (!pages_room_low(*gc_gen_heap.minor.bump_ref)) return 0;
    do_full_gc(&stat_full_room);
    return 1;
}

/* Pages mode, before a direct major allocation of `wh` words: if it may
 * leave fewer free pages than RESERVE (pages_alloc_low), finish the cycle in
 * progress and, if that is not enough, run a whole collection.  When not
 * even that restored the reserve the live data fill the heap; the next one
 * for a direct allocation then waits for a nursery's worth of words, so that
 * a program filling the heap does not collect at every allocation. */
static void pages_room_for_alloc(uint64_t wh) {
    if (!pages_alloc_low(wh)) return;
    if (pages_full && (major_incremental ? since_end : stw_since) < nursery_bytes / 8) return;
    if (!vergc_idle()) {
        finish_cycle_now(&stat_finish_alloc);
        if (!pages_alloc_low(wh)) return;
    }
    do_full_gc(&stat_full_room);
    pages_full = pages_alloc_low(wh);
}

/* One major slice of the page collector, not idle (budget UINT64_MAX: a
 * finish).  Marking: slice3 with the budget in words of marking work (an
 * unbounded budget ends marking: TopMark.slice3's GI.unbounded); when it
 * ends marking it hands over, and the sweep starts.  Sweeping: sweep_rt, a
 * step at a time, until the cursor has passed the budget in pages (budget /
 * 4096 + 1).  A step sweeps one page or one whole run, so it is charged for
 * the pages it passes, a run's and the free ones before it, and a slice goes
 * over by at most one step, as 4.14's goes over by at most one block.  A
 * finish: more than n_pages steps, which ends the sweep.
 * Returns whether the collector is idle afterwards; the statistics are
 * run_major_slice's. */
static int pages_major_slice(uint64_t budget) {
    int was_marking = vergc_marking();
    int budgeted = budget != UINT64_MAX;
    int ov0 = *gc_gen_heap.mark_overflow;
    if (ov0 && !ov_seen) stat_overflows++;
    uint64_t r0 = *gc_gen_heap.mark_rescan;
    uint64_t c0 = *vergc_pc.cr;
    uint64_t t0 = stats_enabled ? now_ns() : 0;
    int fin = 0;
    PROF_START(major_gc);
    if (was_marking) {
        (void)GC_Impl_Pages_TopMark_slice3(vergc_pc, budget);
    } else if (budgeted) {
        uint64_t pages = budget / (VERGC_PAGE_BYTES / 8) + 1;
        do fin = GC_Impl_Pages_TopRt_sweep_rt(vergc_pc, 1);
        while (!fin && *vergc_pc.cr - c0 < pages);
    } else {
        fin = GC_Impl_Pages_TopRt_sweep_rt(vergc_pc, (uint64_t)pages_np + 1);
    }
    PROF_END(major_gc);
    if (stats_enabled) pause_add(was_marking ? &pause_mark : &pause_sweep, now_ns() - t0);
    ov_seen = *gc_gen_heap.mark_overflow;
    if (was_marking) {
        if (budgeted) stat_mark_slices++;
        cycle_mark_slices++;
        if (ov0 && !*gc_gen_heap.mark_overflow) stat_rescans++;
        else if (r0 == 0 && *gc_gen_heap.mark_rescan != 0) stat_rescans++;
        if (!vergc_marking()) {
            model_heap_fit(occupancy_now());
            cycle_marked = *mark_words_ref;
            stat_words_marked += cycle_marked;
            if (cycle_mark_slices > 1) stat_marks_spanned++;
        }
    } else {
        if (budgeted) stat_sweep_slices++;
        /* the cursor is a page index; at the end, the whole heap */
        uint64_t c1 = fin ? (uint64_t)pages_np : *vergc_pc.cr;
        if (c1 > c0) stat_words_swept += (c1 - c0) * (VERGC_PAGE_BYTES / 8);
    }
    if (fin) cycle_ended();
    return fin;
}

/* Core minor GC implementation, at the collector's phase.  Leaves the
 * rewritten roots in root_values (so start_cycle can darken them right
 * after) and returns the words promoted.  A promotion failure is fatal. */
static uint64_t do_minor_gc_core(void) {

    PROF_INC(minor_gc_count);
    PROF_START(minor_gc_total);
    uint64_t ms_t = stats_enabled ? now_ns() : 0;   /* VERGC_MAJOR_STATS: laps */

    nursery_begin();
    MS_LAP(MS_BEGIN);

    /* 1. Collect roots */
    PROF_START(root_scan);
    collect_minor_roots_and_refs();
    PROF_END(root_scan);
    MS_LAP(MS_ROOTS);

    /* 4. Zero forwarding array (VERGC_FF=1: minor_rt does) */
    PROF_START(fwd_arr_zero);
    if (!vergc_ff) zero_fwd_for_call();
    PROF_END(fwd_arr_zero);
    MS_LAP(MS_ZERO);

    /* 5. Minor collection via verified minor_collect, at the collector's
     * phase (mid-sweep: the cursor and the pending set are kept; while
     * marking: promoted copies are black, the grey objects kept).
     *
     * The verified minor_collect bundles:
     *   cheney_promote_phase (with infix-aware BFS) +
     *   update_promoted_objects +
     *   rewrite_heap_slots (ref_table entries) +
     *   rewrite_roots_impl + minor_heap_reset
     * and returns ok: bool (false = OOM).
     *
     * Full correctness: the post-collection major heap equals
     * cheney_collect_spec — both promoted objects' fields AND the
     * ref_table slots are rewritten in one verified call.
     *
     * The BFS handles infix sub-objects (tag=249) natively: when it
     * encounters an infix address, it promotes the parent closure and
     * derives the infix forwarding inline. */
    bool promote_ok;
    uint64_t ff_promoted = 0;   /* VERGC_FF=1: counted by the bridge */
    PROF_START(cheney);
    if (alloc_pages) {
        promote_ok = pages_minor();   /* writes the young roots back */
    } else {
        struct caml_ref_table *tbl = Caml_state->_ref_table;
        size_t n_slots = (size_t)(tbl->ptr - tbl->base);
        _Static_assert(sizeof(value *) == sizeof(uint64_t),
            "ref_table optimization requires LP64 (sizeof(value*)==8)");
        promote_ok = vergc_ff
            ? vergc_ff_minor(root_values, root_locs, (size_t)root_count, gc_fwd_arr, gc_queue,
                             &ff_promoted)
            : run_minor_collect(root_values, (size_t)root_count,
                                (uint64_t *)tbl->base, n_slots);
    }
    PROF_END(cheney);
    MS_LAP(MS_COLLECT);

    /* OOM check (verified flag from cheney_promote_phase) */
    if (!promote_ok) {
        fatal_promotion_failed();
    }

    /* No sweep has run since promotion, so the major copies' headers are
     * intact. */
    uint64_t promoted = vergc_ff ? ff_promoted : promoted_words(NULL);
    count_promoted_words(promoted);
    stat_mcall_promoted += promoted;
    MS_LAP(MS_COUNT);

    /* 6. Write back rewritten roots to OCaml stack/globals.
     *
     * At this point all roots have been successfully rewritten to major
     * addresses by rewrite_roots_impl (we fatal-errored above if any
     * weren't).  Write the new major addresses back to the actual OCaml
     * root slots so the mutator sees promoted objects. */
    PROF_START(writeback);
    /* VERGC_FF=1 and pages mode: done */
    if (!vergc_ff && !alloc_pages) write_back_rewritten_roots(root_values);
    PROF_END(writeback);
    MS_LAP(MS_WRITEBACK);

    /* 7. Clear ref_table */
    Caml_state->_ref_table->ptr = Caml_state->_ref_table->base;

    nursery_end();
    MS_LAP(MS_END);
    if (stats_enabled) { ms_n++; ms_promoted += promoted; }
    heap_walk_minors++;
    if (heap_walk_every && heap_walk_minors % heap_walk_every == 0) heap_census("minor");

    PROF_END(minor_gc_total);
    return promoted;
}

/* Start a major cycle (incremental), right after do_minor_gc_core: Idle, the
 * nursery empty, and root_values the roots it rewrote (the program's roots
 * and the remembered slots' targets, which are promoted copies: darkening
 * them as well only keeps them a cycle longer).  start_cycle darkens them
 * onto the persistent mark stack and the phase becomes Marking (4.14's
 * start_cycle, called from the slice after a minor collection). */
static void start_major_cycle(void) {
    uint64_t t0 = stats_enabled ? now_ns() : 0;
    PROF_START(major_gc);
    int mctx0 = vergc_mctx;
    vergc_mctx = 0;
    if (alloc_pages)
        pages_start_cycle();
    else if (!vergc_ff)
        start_cycle(gc_gen_heap, root_values, (size_t)root_count);
    else if (!vergc_ff_start(root_locs, (size_t)root_count, gc_fwd_arr, gc_queue))
        fatal_promotion_failed();   /* VERGC_FF=1: start_rt's OutOfRoom */
    vergc_mctx = mctx0;
    PROF_END(major_gc);
    if (vergc_xstats) cycle_rec_start(vergc_ff ? (uint64_t)vergc_ff_last_roots : (uint64_t)root_count);
    if (stats_enabled) pause_add(&pause_start, now_ns() - t0);
    stat_cycles++;
    cycle_mark_slices = 0;
    cycle_marked = 0;
    in_cycle = 0;
    cycle_estimates();
    /* What was allocated while idle is not this cycle's work: 4.14 zeroes
     * caml_allocated_words at every slice, the one that starts the cycle
     * included. */
    pace_words = 0;
    caml_extra_heap_resources = 0.0;
    if (*gc_gen_heap.mark_overflow && !ov_seen) { stat_overflows++; ov_seen = 1; }
}

/* A minor collection, then the start of a cycle (incremental, Idle): how a
 * cycle starts outside a minor collection (a direct major allocation's
 * slice or the safety net, Gc.major_slice at Idle, a full collection).  The minor collection runs even
 * when the nursery is empty: it gathers the roots start_cycle darkens. */
static void begin_cycle_now(void) {
    ensure_heap();
    if (alloc_pages && !cyc_full_inc && pages_start_full()) return;
    in_full_gc = 1;
#ifdef NATIVE_CODE
    vergc_sync_bump_ref_from_young_ptr();
#endif
    uint64_t bump = *gc_gen_heap.minor.bump_ref;
    if (bump != 0) {
        Caml_state->_stat_minor_collections++;
        Caml_state->_stat_minor_words += (double)(bump / sizeof(value));
    }
    uint64_t t0 = time_minor ? now_ns() : 0;
    uint64_t promoted = do_minor_gc_core();
    if (time_minor) pause_add(&pause_minor, now_ns() - t0);
    account_alloc(promoted);
    gc_clock += (double)bump / (double)minor_heap_size_u64;
    start_major_cycle();
#ifdef NATIVE_CODE
    vergc_native_reset_young_ptr();
#endif
    in_full_gc = 0;
}

static void do_minor_gc(void) {
    ensure_heap();
    if (*gc_gen_heap.minor.bump_ref == 0) return;  /* nothing to collect */

    /* stw: a full GC before the minor collection unless the words in use --
     * at most what the last collection marked plus what has been promoted or
     * allocated directly since -- leave room for two promotions: this one
     * (at most the nursery used, `bump`) and the next (at most a whole
     * nursery).  A promotion that fails is fatal, and if the next check
     * calls for a full GC, its own minor collection promotes before it frees
     * anything, so the room for it has to be left now. */
    if (!major_incremental && !in_full_gc) {
        uint64_t bump = *gc_gen_heap.minor.bump_ref;
        if (stw_due || (stw_live + stw_since) * 8 + bump + nursery_bytes
                         > heap_size_u64 - zero_addr
            || (alloc_pages && pages_room_low(bump))) {
            do_full_gc(stw_due ? &stat_full_paced : &stat_full_room);
            if (*gc_gen_heap.minor.bump_ref == 0) return;
        }
    }
    /* Incremental, pages mode: the room check in pages (pages_room_low);
     * ensure_room_for_promotion's free-list walk is first-fit's. */
    if (major_incremental && alloc_pages && !in_full_gc) {
        uint64_t bump = *gc_gen_heap.minor.bump_ref;
        if (pages_room_low(bump)) {
            if (!vergc_idle()) finish_cycle_now(&stat_finish_promote);
            if (pages_room_low(bump)) {
                do_full_gc(&stat_full_room);
                if (*gc_gen_heap.minor.bump_ref == 0) return;
            }
        }
    }

    uint64_t bump_before = *gc_gen_heap.minor.bump_ref;
    Caml_state->_stat_minor_collections++;
    Caml_state->_stat_minor_words += (double)(bump_before / sizeof(value));

    if (!major_incremental) {
        uint64_t t0 = time_minor ? now_ns() : 0;
        uint64_t promoted = do_minor_gc_core();
        if (time_minor) pause_add(&pause_minor, now_ns() - t0);
        /* 4.14's slice after the minor collection, summed (stw_slice).  If
         * its cycle would have ended, the collection runs at the start of
         * the next minor collection or direct major allocation, not here:
         * native code is still inside vergc_native_run_minor_collection,
         * whose young_ptr is reset only after this returns. */
        if (!in_full_gc && stw_slice(promoted)) stw_due = 1;
        stw_since += promoted;
        return;
    }

    /* Incremental: 4.14's rhythm.  The minor collection runs at the phase
     * (mid-cycle, possibly after finishing the cycle for room); then, at
     * Idle, a cycle starts -- the nursery is empty now, as start_cycle needs;
     * 4.14's slice after a minor collection starts one whenever it finds the
     * collector idle -- and otherwise a slice runs, marking or sweeping. */
    if (vergc_marking()) stat_minor_mid_mark++;
    else if (vergc_sweeping()) stat_minor_mid_sweep++;
    else stat_minor_idle++;
    ensure_room_for_promotion(bump_before);
    uint64_t t0 = time_minor ? now_ns() : 0;
    uint64_t promoted = do_minor_gc_core();
    if (time_minor) pause_add(&pause_minor, now_ns() - t0);
    account_alloc(promoted);
    gc_clock += (double)bump_before / (double)minor_heap_size_u64;
    if (in_full_gc) return;
    if (vergc_idle()) {
        stat_trigger_minor++;
        start_major_cycle();
    } else {
        paced_slice(-1);
    }
}

#ifdef NATIVE_CODE

/* Called from runtime/startup_nat.c, right
 * after caml_init_gc(), to point minor heap to the one managed by verified GC 
 * overriding whatever stock init has set up. */
void vergc_native_minor_startup_init(void) {
    /* Save stock's real minor buffer (allocated moments ago by
     * caml_init_gc -> caml_set_minor_heap_size, in runtime/startup_nat.c
     * right before this function is called) so it can be freed below --
     * ensure_heap() immediately overwrites these fields to point at our
     * own buffer, and once overwritten, the old pointer is unrecoverable.
     */
    void  *old_base  = Caml_state->_young_base;
    value *old_start = Caml_state->_young_start;
    value *old_end   = Caml_state->_young_end;

    ensure_heap();

    if (caml_page_table_add(In_young, minor_base,
                             minor_base + minor_heap_size_u64) != 0)
        caml_fatal_error("verified gen GC: minor page table registration failed");

    if (old_start != NULL) {
        caml_page_table_remove(In_young, old_start, old_end);
        caml_stat_free(old_base);
    }
}

/* Native backend decrements young_ptr in the fast allocation path to minor heap. 
 * Native's compiled code allocates top-down (young_ptr descends from
 * young_alloc_end); bump_ref counts bytes used, bottom-up.  The two
 * conventions differ in DIRECTION, but "how many bytes are in use" is the
 * same number in both.
 *
 * Outside a collection bump_ref is only that count (the pacing and the
 * statistics read it).  The verified collection itself walks [0, bump) of
 * the nursery it is given, so it is given the window native_window_open
 * makes, whose offset 0 is the first block (or the padding block).
 */
static void vergc_sync_bump_ref_from_young_ptr(void) {
     uint64_t used_bytes = (uint64_t)((uint8_t *)Caml_state->_young_alloc_end
                                      - (uint8_t *)Caml_state->_young_ptr);
    /* This check is required because native code decrements young_ptr regardless of it going below the start */
    if (used_bytes > minor_heap_size_u64) used_bytes = minor_heap_size_u64;
    *gc_gen_heap.minor.bump_ref = used_bytes;
}

/* After a collection has emptied the minor heap (bump_ref == 0), move
 * young_ptr back to match. */
static void vergc_native_reset_young_ptr(void) {
    Caml_state->_young_ptr = Caml_state->_young_alloc_end; /* reset minor heap to empty */
    Caml_state->_young_trigger = Caml_state->_young_alloc_start; /* ensures young_trigger remains start of the heap */
    caml_update_young_limit(); /* set the young_limit, which is actually used by native code to check if heap is full 
                                * can be different from young_trigger if there is memory profiling */
}

void vergc_native_run_minor_collection(void) {
    vergc_sync_bump_ref_from_young_ptr(); /* do_minor_gc uses bump_ref to check if collection is needed */
    do_minor_gc();
    vergc_native_reset_young_ptr();
}

#endif

/* --- The write barrier (caml_modify, caml_initialize) --- */

/* A slot of the verified major heap.  Before ensure_heap both bounds are 0,
 * so nothing is. */
static inline int vergc_in_major(const value *fp) {
    uint64_t a = (uint64_t)(uintptr_t)fp;
    return a - zero_addr < heap_size_u64 - zero_addr;
}

/* caml_modify of a slot that is not in the nursery (the caller wrote a
 * nursery slot itself: no barrier is needed there, 4.14's fast path).
 * Returns whether the caller must add fp to the ref table.
 *
 * In the verified major heap this is the extracted `modify_field`
 * (GC.Gen.Impl.Barrier): old value read, darkened while marking, new value
 * written, and "the new value is young and the old one was not".  The
 * trusted obligations: fp is a field of a live, scannable, non-closure block
 * and val is a value the program holds (GC.Gen.Barrier.modify_ok), and the
 * caller appends fp to the ref table exactly when this returns true
 * (GC.Gen.Barrier.modify_ref_table then keeps the table covering and sound).
 *
 * Elsewhere (a slot outside both heaps, e.g. native code's static data): the
 * stock logic without darkening.  Such a slot is a root (module blocks'
 * fields are among the roots start_cycle darkens), and overwriting a root
 * needs no darkening: what it held was darkened when the cycle started.
 *
 * With statistics on, a barrier call while marking is counted, and so is a
 * darkening (the mark stack grew, or the overflow flag went up). */
static int vergc_modify_counted(value *fp, value val) {
    if (!vergc_marking())
        return modify_field(&gc_gen_heap, (uint64_t)(uintptr_t)fp, (uint64_t)val);
    stat_modify_mid_mark++;
    uint64_t n0 = mark_stack_len();
    int ov0 = *gc_gen_heap.mark_overflow;
    int r = modify_field(&gc_gen_heap, (uint64_t)(uintptr_t)fp, (uint64_t)val);
    if (mark_stack_len() > n0 || (!ov0 && *gc_gen_heap.mark_overflow)) stat_barrier_darken++;
    return r;
}

/* VERGC_FF=1: caml_modify / caml_initialize of a major field is the verified
 * writegs, called here directly on the bridge's state (the old value darkened
 * while marking, the value stored, the slot remembered in the state's table
 * when the value is young and the old one not).  That the block holding the
 * field is scannable is trusted (the head of ff_bridge.c).  The heap check
 * and the full table are the bridge's, out of line.  caml_ref_table is not
 * used for a major slot: returns 0.
 *
 * flatten: writegs is inlined here; writegs_slow (the slot is remembered)
 * and writegs_mark (marking, not remembered) stay calls.
 * noinline: inlined into vergc_modify, the arguments kept for the retry would
 * cost the other modes' writes register saves too. */
static __attribute__((noinline, flatten)) int ff_write(value *fp, value val) {
    uint64_t a = (uint64_t)(uintptr_t)fp;
    if (__builtin_expect(heap_check, 0)) vergc_ff_check_write(a);
    if (__builtin_expect(!GC_Impl_FFGen_writegs(&vergc_ff_c, a, (uint64_t)val), 0))
        vergc_ff_write_full(a, (uint64_t)val);
    return 0;
}

/* aligned: every pointer write of every mode runs this; off a 64-byte
 * boundary, the default mode's writes were about 7% slower (wmicro). */
__attribute__((aligned(64)))
int vergc_modify(value *fp, value val) {
    if (vergc_in_major(fp)) {
        if (vergc_ff) return ff_write(fp, val);
        if (alloc_pages) return pages_write(fp, val);
        if (__builtin_expect(stats_enabled, 0)) return vergc_modify_counted(fp, val);
        return modify_field(&gc_gen_heap, (uint64_t)(uintptr_t)fp, (uint64_t)val);
    }
    value old = *fp;
    *fp = val;
    return Is_block(val) && Is_young(val) && !(Is_block(old) && Is_young(old));
}

/* caml_initialize of a slot that is not in the nursery: the first value of a
 * field of a block just allocated.  Returns whether the caller must add fp
 * to the ref table: the value is young.  No darkening (the old value is
 * garbage).  In the verified major heap this is the extracted
 * `initialize_field`. */
int vergc_initialize(value *fp, value val) {
    if (vergc_in_major(fp)) {
        if (vergc_ff) return ff_write(fp, val);
        if (alloc_pages) return pages_write(fp, val);
        return initialize_field(&gc_gen_heap, (uint64_t)(uintptr_t)fp, (uint64_t)val);
    }
    *fp = val;
    return Is_block(val) && Is_young(val);
}

/* --- Full GC (minor + major) --- */

static int full_gc_count = 0;

/* stw: full_gc, a whole collection of both generations. */
static void do_full_gc_stw(void) {
    in_full_gc = 1;
    uint64_t t0 = stats_enabled ? now_ns() : 0;

    #ifdef NATIVE_CODE
        /* A full GC can be entered without passing through
        * vergc_native_run_minor_collection() */
        vergc_sync_bump_ref_from_young_ptr();
    #endif

    PROF_INC(major_gc_count);
    PROF_START(major_gc);
    Caml_state->_stat_major_collections++;
    full_gc_count++;
    stat_cycles++;
    stat_cycles_done++;

    if (*gc_gen_heap.minor.bump_ref != 0) {
        PROF_INC(minor_gc_count);
        Caml_state->_stat_minor_collections++;
        Caml_state->_stat_minor_words +=
            (double)(*gc_gen_heap.minor.bump_ref / sizeof(value));
    }

    nursery_begin();

    /* Build the minor-collection root set: OCaml roots plus remembered slots. */
    PROF_START(root_scan);
    collect_minor_roots_and_refs();
    PROF_END(root_scan);

    PROF_START(fwd_arr_zero);
    if (!vergc_ff) zero_fwd_for_call();
    PROF_END(fwd_arr_zero);

    /* The minor collection rewrites this roots array in place, then
     * start_cycle darkens those post-minor roots onto the collector's
     * persistent mark stack (raising its overflow flag if they do not fit). */

    uint64_t *roots_for_gc =
        (uint64_t *)calloc(root_count == 0 ? 1 : root_count, sizeof(uint64_t));
    if (!roots_for_gc)
        caml_fatal_error("verified gen GC: cannot allocate root buffer");
    if (root_count > 0)
        memcpy(roots_for_gc, root_values, root_count * sizeof(uint64_t));

    uint64_t promoted_full;
    uint64_t ff_promoted = 0;
    if (alloc_pages) {
        /* Pages mode: the minor collection (minor_rt, the young roots
         * written back), then full_rt on the empty nursery and the major
         * roots: its own minor collection, start, one unbounded mark slice,
         * the sweep to its end. */
        if (!pages_minor()) {
            free(roots_for_gc);
            in_full_gc = 0;
            fatal_promotion_failed();
        }
        promoted_full = promoted_words(NULL);
        count_promoted_words(promoted_full);
        stat_mcall_promoted += promoted_full;
        size_t km = pages_major_roots();
        uint64_t no_young = 0;
        zero_fwd_for_call();
        if (!GC_Impl_Pages_TopRt_full_rt(vergc_pc, gc_fwd_arr, gc_queue, &no_young, 0,
                                         pm_vals, km)) {
            free(roots_for_gc);
            in_full_gc = 0;
            fatal_promotion_failed();
        }
        pages_fresh = 1;
        pages_keep_set();
    } else if (vergc_ff || minor_mode == MINOR_AKHIL) {
        /* VERGC_FF=1 (full_rt), or akhil's minor collection (VERGC_MINOR
         * unset or akhil): one extracted full_gc, as on ff-runtime.
         * full_gc sweeps right after promoting, and a promoted copy reachable
         * only through a dead remembered slot can be swept and coalesced, so
         * its major header cannot be read afterwards.  It also zeroizes the
         * minor heap, so keep a copy of the minor headers for promoted_words. */
        if (minor_snapshot == NULL) {
            /* The whole nursery: a native window is at most that. */
            minor_snapshot = (uint64_t *)malloc((size_t)nursery_bytes);
            if (!minor_snapshot)
                caml_fatal_error("verified gen GC: cannot allocate minor snapshot");
        }
        if (!vergc_ff)   /* VERGC_FF=1: the bridge counts before full_rt sweeps */
            memcpy(minor_snapshot, minor_base, (size_t)minor_heap_size_u64);

        struct caml_ref_table *tbl = Caml_state->_ref_table;
        size_t n_slots = (size_t)(tbl->ptr - tbl->base);
        _Static_assert(sizeof(value *) == sizeof(uint64_t),
            "ref_table optimization requires LP64 (sizeof(value*)==8)");
        if (vergc_xstats) cycle_rec_start(0);
        vergc_mctx = 3;
        bool ok = vergc_ff
            ? vergc_ff_full(root_values, root_locs, (size_t)root_count, gc_fwd_arr, gc_queue,
                            &ff_promoted)
            : full_gc(gc_gen_heap, roots_for_gc, (size_t)root_count,
                          gc_fwd_arr, gc_queue, (uint64_t *)tbl->base, n_slots);
        vergc_mctx = 0;
        cyc.roots = vergc_ff ? (uint64_t)vergc_ff_last_roots : (uint64_t)root_count;
        if (!ok) {
            free(roots_for_gc);
            in_full_gc = 0;
            fatal_promotion_failed();
        }
        promoted_full = vergc_ff ? ff_promoted : promoted_words(minor_snapshot);
        count_promoted_words(promoted_full);
        stat_mcall_promoted += promoted_full;
    } else {
        /* VERGC_MINOR=ff or compare: full_gc, step by step (its extracted
         * body: minor_collect; if it succeeded, start_cycle on the rewritten
         * roots, then major_slice with an unbounded budget until idle), with
         * the minor collection VERGC_MINOR chooses.  The words promoted are
         * read between the minor collection and the sweep, while the copies'
         * headers are intact (as do_minor_gc_core reads them): the sweep may
         * free and coalesce a copy reachable only through a dead remembered
         * slot. */
        struct caml_ref_table *tbl = Caml_state->_ref_table;
        size_t n_slots = (size_t)(tbl->ptr - tbl->base);
        _Static_assert(sizeof(value *) == sizeof(uint64_t),
            "ref_table optimization requires LP64 (sizeof(value*)==8)");
        bool ok = run_minor_collect(roots_for_gc, (size_t)root_count,
                                    (uint64_t *)tbl->base, n_slots);
        if (!ok) {
            free(roots_for_gc);
            in_full_gc = 0;
            fatal_promotion_failed();
        }
        promoted_full = promoted_words(NULL);
        count_promoted_words(promoted_full);
        stat_mcall_promoted += promoted_full;
        start_cycle(gc_gen_heap, roots_for_gc, (size_t)root_count);
        while (!major_slice(gc_gen_heap, UINT64_MAX)) { }
    }

    PROF_START(writeback);
    /* VERGC_FF=1 and pages mode: done */
    if (!vergc_ff && !alloc_pages) write_back_forwarded_roots();
    PROF_END(writeback);

    nursery_end();

    Caml_state->_ref_table->ptr = Caml_state->_ref_table->base;
    /* The cycle has ended: the heap is the live data, the words the mark
     * counted (start_cycle zeroed it).  4.14's pacing starts a new cycle
     * (stw_slice): what it would still hold of the garbage freed now is the
     * words in use before, estimated, less the live words. */
    {
        uint64_t marked = *mark_words_ref;
        uint64_t before = stw_live + stw_since + promoted_full;
        stat_words_marked += marked;
        stw_freed = before > marked ? before - marked : 0;
        stw_live = marked;
        stw_since = 0;
        stw_pending = 0;
        stw_p = 0.0;
        stw_due = 0;
        caml_extra_heap_resources = 0.0;
        caml_dependent_allocated = 0;
    }

    free(roots_for_gc);
    PROF_END(major_gc);

    #ifdef NATIVE_CODE
        /* The minor collection emptied the minor heap.  Without this young_ptr keeps its
         * old value: the next collection would count those words in
         * minor_words a second time, and the space would not be reused. */
        vergc_native_reset_young_ptr();
    #endif

    if (stats_enabled) {
        uint64_t dt = now_ns() - t0;
        pause_add(&pause_full, dt);
        cyc.full_ns = dt;
        cycle_rec_print("stw-full", stw_live);
        if (heap_walk_every) heap_census("end");
    }
    in_full_gc = 0;
}

/* A whole collection of both generations, finished (counted under
 * `reason`): stw, full_gc; incremental, finish any cycle still running
 * (start_cycle needs Idle), then a minor collection and start_cycle, and
 * finish that cycle too.  The program then observes a finished cycle, as with
 * stock's caml_finish_major_cycle after a full major. */
static void do_full_gc(uint64_t *reason) {
    ensure_heap();
    (*reason)++;
    if (!major_incremental) { do_full_gc_stw(); return; }
    uint64_t t0 = stats_enabled ? now_ns() : 0;
    /* Cycles run back to back, so one is nearly always in progress here.  It
     * is finished, but the program is shown one major collection, the whole
     * one below, as stock's Gc.major / Gc.full_major / Gc.compact show one
     * (tests/gc_explicit.ml). */
    count_cycle_end = 0;
    finish_cycle_now(&stat_finish_full);
    count_cycle_end = 1;
    cyc_full_inc = 1;
    begin_cycle_now();
    finish_cycle_now(NULL);
    cyc_full_inc = 0;
    if (stats_enabled) pause_add(&pause_full, now_ns() - t0);
}

/* --- Allocation entry points --- */

void *verified_allocate_minor(mlsize_t wosize, uint8_t tag) {
    ensure_heap();

    if ((uint64_t)wosize == 0 || (uint64_t)wosize > (uint64_t)Max_young_wosize)
        caml_fatal_error("verified gen GC: non-minor allocation on minor path");

    uint64_t needed = ((uint64_t)wosize + 1) * 8;
    if (needed > minor_heap_size_u64)
        caml_fatal_error("verified gen GC: minor heap smaller than Max_young_wosize");

    if (*gc_gen_heap.minor.bump_ref > minor_heap_size_u64 - needed) {
        do_minor_gc();
    }

    if (*gc_gen_heap.minor.bump_ref > minor_heap_size_u64 - needed) {
        caml_fatal_error("verified gen GC: minor allocation failed after collection");
        return NULL;
    }

    PROF_START(minor_alloc);
    uint64_t result = vergc_ff ? vergc_ff_yalloc((uint64_t)wosize, (uint64_t)tag)
                               : minor_alloc(gc_gen_heap.minor, (uint64_t)wosize, (uint64_t)tag);
    PROF_END(minor_alloc);

    if (result == 0) {
        caml_fatal_error("verified gen GC: minor allocation unexpectedly returned OOM");
        return NULL;
    }

    PROF_INC(minor_alloc_count);

    /* minor_alloc returns the object offset (first field = header + 8).
     * OCaml's allocation paths expect an HP (header pointer).  Slow minor
     * allocations can reuse the verified header when profiling bits are absent;
     * fast/raw allocations get a final runtime header. */
    uint64_t hdr_addr = result - 8;  /* header offset/address */
    return (void *)((uintptr_t)minor_base + (uintptr_t)hdr_addr);
}

static void major_heap_exhausted_hint(void) {
    /* Keep the sizing hint, once, because our major heap does not grow and
     * the user genuinely needs to know which knob to turn. */
    static int hinted = 0;
    if (!hinted) {
        uint64_t major_size = heap_size_u64 - zero_addr;
        hinted = 1;
        fprintf(stderr,
            "verified gen GC: major heap exhausted (%lu MB) — raising "
            "Out_of_memory.\n  The major heap does not grow; set "
            "MIN_EXPANSION_WORDSIZE=%lu (or larger) to enlarge it.\n",
            (unsigned long)(major_size / 1048576),
            (unsigned long)(major_size / 4));
    }
}

/* The verified allocator, at the collector's phase: the free-list head and
 * the phase record (its cached swept_tail) are updated in place. */
static uint64_t allocate_timed(mlsize_t wosize, uint8_t tag) {
    if (alloc_pages) return pages_alloc(wosize, tag);
    PROF_START(major_alloc);
    uint64_t r = vergc_ff ? vergc_ff_alloc((uint64_t)wosize, (uint64_t)tag)
               : allocate(gc_gen_heap.major, gc_gen_heap.fp_ref, gc_gen_heap.phase_ref,
                          (uint64_t)wosize, (uint64_t)tag);
    PROF_END(major_alloc);
    return r;
}

/* verified_allocate, VERGC_MAJOR=incremental.  allocate allocates at the
 * collector's phase: black while marking; mid-sweep black in front of the
 * cursor (the sweep keeps it), white behind it.  Before it:
 *   - once a minor heap's worth of words has been allocated since the last
 *     slice, 4.14 requests a slice (caml_alloc_shr), so that a program
 *     allocating only major blocks still drives the cycle: at Idle that slice
 *     starts a cycle (a minor collection and start_cycle), mid-cycle it is a
 *     paced slice;
 *   - at Idle, a cycle also starts if the words in use (estimated from above)
 *     would reach half our heap: a safety net for its fixed size.
 * On failure:
 *   1. mid-cycle, finish the cycle (garbage is not on the free list until
 *      the sweep reaches it) and retry;
 *   2. then a full collection, finished, and retry -- what stop-the-world's
 *      full_gc gives;
 *   3. then fail: Out_of_memory, as stop-the-world. */
static void *verified_allocate_incremental(mlsize_t wosize, uint8_t tag) {
    uint64_t words = (uint64_t)wosize + 1;
    if (!in_full_gc) {
        if (vergc_idle()) {
            int why = pace_words >= minor_heap_size_u64 / 8 ? 1
                    : occupancy_now() + words >= heap_words() / 2 ? 2 : 0;
            if (why != 0) {
                if (why == 1) stat_trigger_alloc++;
                else stat_trigger_heap++;
                begin_cycle_now();
            }
        } else if (pace_words >= minor_heap_size_u64 / 8) {
            paced_slice(-1);
        }
    }
    if (vergc_marking()) stat_alloc_mid_mark++;
    else if (vergc_sweeping()) stat_alloc_mid_sweep++;
    if (alloc_pages && !in_full_gc) pages_room_for_alloc(words);
    uint64_t result = allocate_timed(wosize, tag);
    if (result == 0 && !vergc_idle() && !in_full_gc) {
        finish_cycle_now(&stat_finish_alloc);
        result = allocate_timed(wosize, tag);
    }
    if (result == 0 && !in_full_gc) {
        do_full_gc(&stat_full_alloc);
        result = allocate_timed(wosize, tag);
    }
    if (result == 0) {
        /* As stop-the-world: the heap is the one a full collection and its
         * whole sweep produced, so no free block fits. */
        major_heap_exhausted_hint();
        return NULL;
    }
    PROF_INC(major_alloc_count);
    account_alloc(words);
    return (void *)(uintptr_t)(result - 8);
}

void *verified_allocate(mlsize_t wosize, uint8_t tag) {
    ensure_heap();

    /* The verified `allocate` now carries `wosize >= 1` as a precondition, so
     * that the implementation can drop a compare-and-select from every major
     * allocation. Nothing in the OCaml runtime should reach here with zero --
     * a zero-length block is the static Atom, not a heap allocation -- but a
     * C stub calling caml_alloc_shr(0, tag) would, and the patched
     * caml_alloc_shr_aux only rejects sizes ABOVE Max_wosize.
     *
     * Normalize rather than reject, because that is what `alloc_spec` does
     * (`let wz = if requested_wz = 0 then 1 else requested_wz`). Rejecting
     * would make the bridge disagree with the spec the Pulse code is verified
     * against; normalizing keeps them in step. */
    if (wosize == 0) wosize = 1;

    /* The verified allocator writes the object's final header: `wosize`,
     * `tag`, and the colour the collector's phase gives it -- white when
     * Idle (always, stop-the-world); black while marking; mid-sweep, black in
     * front of the cursor.  The patched caml_alloc_shr_aux keeps that colour
     * and rewrites only the profiling bits (WITH_PROFINFO).
     *
     * GC.Spec.Allocator's alloc_spec_preserves_wfh_part4 requires
     * `tag <> infix_tag`: an Infix header inside a free block would break the
     * heap's well-formedness. caml_alloc_shr (and every other caller of
     * caml_alloc_shr_aux) is never called with Infix_tag -- infix headers are
     * only ever written inside a Closure_tag block -- so assert it. */
    CAMLassert(tag != Infix_tag);

    if (major_incremental) return verified_allocate_incremental(wosize, tag);

    /* stw: a proactive full GC unless the words in use (as do_minor_gc()
     * bounds them) and the block leave room for the next promotion (a whole
     * nursery), as do_minor_gc() requires.  Direct major
     * allocations count toward stw_since (below), so a heap
     * filled by large blocks that are then dropped still triggers a full
     * collection before the next minor collection has to promote into it
     * (issue #34).  Otherwise, once a minor heap's worth of words has been
     * allocated directly since the last slice, 4.14 requests a slice
     * (caml_alloc_shr): its P is summed (stw_slice), and the collection runs
     * if 4.14's cycle would have ended -- before allocating, since the new
     * block is not initialised until this returns. */
    uint64_t words = (uint64_t)wosize + 1;
    int sliced = 0;
    if (!in_full_gc) {
        if (stw_due) {
            do_full_gc(&stat_full_paced);
        } else if ((stw_live + stw_since + words) * 8 + nursery_bytes
                   > heap_size_u64 - zero_addr) {
            do_full_gc(&stat_full_room);
        } else if (stw_pending + words >= minor_heap_size_u64 / 8) {
            sliced = 1;
            if (stw_slice(words)) do_full_gc(&stat_full_paced);
        }
        if (alloc_pages) pages_room_for_alloc(words);
    }

    uint64_t result = allocate_timed(wosize, tag);

    if (result == 0) {
        do_full_gc(&stat_full_alloc);
        result = allocate_timed(wosize, tag);
    }

    if (result == 0) {
        /* The heap here is the one a full collection just produced, so by
         * GC.Spec.Allocator.Oom.fused_oom_no_fit every free block is smaller
         * than the request: the heap may still have enough free words in total,
         * but no single block fits.
         *
         * Return failure rather than aborting: caml_alloc_shr_aux's check_oom()
         * turns a NULL/0 into a catchable Out_of_memory (and into a fatal error
         * by itself if we are inside a minor collection, where raising is not
         * possible -- that is stock's own distinction). Calling
         * caml_fatal_error() here instead made Out_of_memory unraisable in this
         * runtime: a program with `try ... with Out_of_memory` had its process
         * killed instead of its handler run. */
        major_heap_exhausted_hint();
        return NULL;
    }

    PROF_INC(major_alloc_count);
    stw_since += words;
    if (!sliced) stw_pending += words;

    /* allocate returns an absolute object address (first field = header + 8)
     * via the major heap's NULL-base trick.  The OCaml runtime finalizes the
     * header after this returns, installing the requested tag/profinfo bits. */
    return (void *)(uintptr_t)(result - 8);
}

/* --- OCaml primitive --- */

CAMLprim value caml_trigger_verified_gc(value v) {
    (void)v;
    do_full_gc(&stat_full_other);
    return Val_unit;
}

/* --- Stock's major-GC entry points (runtime/major_gc.c, gc_ctrl.c) --- */

/* caml_major_collection_slice: Gc.major_slice (runtime/gc_ctrl.c calls it
 * whatever stock's phase says).  Incremental: at Idle, start a cycle (4.14
 * starts one there: a minor collection, then start_cycle); otherwise a paced
 * slice, `howmuch` as 4.14 reads it (0: the next bucket's work; n > 0: the
 * work to free about n words; -1: an automatic slice).  stw: nothing (there
 * are no slices). */
void verified_major_collection_slice(intnat howmuch) {
    ensure_heap();
    if (!major_incremental || in_full_gc) return;
    if (vergc_idle()) {
        stat_trigger_explicit++;
        begin_cycle_now();
        return;
    }
    paced_slice(howmuch < -1 ? -1 : howmuch);
}

/* Gc.major, Gc.full_major and Gc.compact (runtime/gc_ctrl.c), in place of the
 * stock major cycle and compaction, and caml_finish_major_cycle (Gc.set's
 * policy change).  A whole collection: the nursery emptied, then a full
 * collection of both generations, finished, so that the program observes a
 * finished cycle as it does on stock -- one major collection counted. */
void verified_do_full_gc(void) {
    ensure_heap();
    /* One collection, the whole one below: not also a paced one first. */
    stw_due = 0;
    verified_do_minor_gc();
    stw_due = 0;
    do_full_gc(&stat_full_explicit);
}

/* Called by caml_minor_collection() in minor_gc.c.
 * Some C primitives (e.g., caml_make_vect for large arrays) force a minor
 * collection to promote a young value before using it without write barriers.
 * We must actually run our verified minor GC so that (a) the value gets
 * promoted to major and (b) the ref_table isn't silently cleared. */
void verified_do_minor_gc(void) {
    ensure_heap();
#ifdef NATIVE_CODE
    /* Native keeps the authoritative state in young_ptr; the helper does the
     * young_ptr <-> bump_ref translation and resets young_ptr afterwards. */
    if (Caml_state->_young_ptr != Caml_state->_young_alloc_end) vergc_native_run_minor_collection();
#else
    /* Bytecode allocates through bump_ref directly (young_ptr is parked at
     * young_alloc_end by ensure_heap and never moves), so no translation is
     * needed; do_minor_gc() already no-ops when bump_ref == 0. */
    do_minor_gc();
#endif
}
