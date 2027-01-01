/* ff_bridge.h — VERGC_FF=1 (ff_bridge.c): the first-fit collector driven
 * through the verified wrappers of GC.Impl.FFRt and GC.Impl.FFGen.
 * alloc_gen.c calls these only when vergc_ff is 1. */
#ifndef VERGC_FF_BRIDGE_H
#define VERGC_FF_BRIDGE_H

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include "GC_Gen_Impl.h"     /* GC_Impl_FFGen_gcs, GC_Impl_FFGen_writegs */

extern int vergc_ff;   /* VERGC_FF=1; read by vergc_ff_read_mode */

void     vergc_ff_read_mode(int incremental);
void     vergc_ff_init(void);
void     vergc_ff_sync_heap(void);   /* after every change to gc_gen_heap */
uint64_t vergc_ff_alloc(uint64_t wosize, uint64_t tag);
uint64_t vergc_ff_yalloc(uint64_t wosize, uint64_t tag);
/* The barrier (caml_modify, caml_initialize of a major field): alloc_gen.c's
 * ff_write calls the verified GC_Impl_FFGen_writegs on vergc_ff_c itself;
 * only its rare parts are functions of the bridge. */
extern GC_Impl_FFGen_gcs vergc_ff_c;      /* the state; written only by ff_bridge.c */
__attribute__((noinline, cold))
void     vergc_ff_check_write(uint64_t a);              /* VERGC_CHECK_HEAP=1 */
__attribute__((noinline, cold))
void     vergc_ff_write_full(uint64_t a, uint64_t w);   /* writegs returned false */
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

#endif
