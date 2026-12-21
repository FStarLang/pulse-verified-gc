/* ff_bridge.h — VERGC_FF=1 (ff_bridge.c): the first-fit collector driven
 * through the verified wrappers of GC.Impl.FFRt and GC.Impl.FFGen.
 * alloc_gen.c calls these only when vergc_ff is 1. */
#ifndef VERGC_FF_BRIDGE_H
#define VERGC_FF_BRIDGE_H

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

extern int vergc_ff;   /* VERGC_FF=1; read by vergc_ff_read_mode */

void     vergc_ff_read_mode(int incremental);
void     vergc_ff_init(void);
void     vergc_ff_sync_heap(void);   /* after every change to gc_gen_heap */
uint64_t vergc_ff_alloc(uint64_t wosize, uint64_t tag);
uint64_t vergc_ff_yalloc(uint64_t wosize, uint64_t tag);
int      vergc_ff_write(value *fp, value val);
/* *promoted: the words the minor collection promoted. */
bool     vergc_ff_minor(const uint64_t *roots, value *const *locs, size_t n,
                        uint64_t *fa, uint64_t *q, uint64_t *promoted);
bool     vergc_ff_full(const uint64_t *roots, value *const *locs, size_t n,
                       uint64_t *fa, uint64_t *q, uint64_t *promoted);
/* Incremental (D5). */
bool     vergc_ff_start(value *const *locs, size_t n, uint64_t *fa, uint64_t *q);
bool     vergc_ff_slice(uint64_t budget);
/* VERGC_MAJOR_STATS: the major roots the last start darkened. */
extern size_t vergc_ff_last_roots;

/* Called by runtime/weak.c and runtime/finalise.c at creation: fatal with
 * VERGC_FF=1 or VERGC_ALLOC=pages, nothing otherwise. */
void     vergc_no_weak(void);
void     vergc_no_finalisers(void);

/* alloc_gen.c: whether VERGC_ALLOC=pages is asked (read from the
 * environment, so that the refusals above may run before start-up). */
int      vergc_pages_requested(void);

#endif
