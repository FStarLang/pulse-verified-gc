#!/usr/bin/env python3
"""Write a copy of the extracted GC_Gen_Impl.c with pages mode's start-up
(init3 without zero_heap) and whose `allocate` can send a promotion to the
page allocator, for VERGC_ALLOC=pages with VERGC_MINOR=akhil
or compare (TEST ONLY, UNVERIFIED; see alloc_gen.c, "Pages mode").

    hook_allocate.py <snapshot>/GC_Gen_Impl.c <out>/GC_Gen_Impl_hooked.c

The snapshot itself is never modified.  The copy differs from it in three
places, each checked against the snapshot's text:

  1. the verified first-fit `allocate` is renamed `vergc_ff_allocate`;
  2. a new `allocate`, appended at the end, calls
     `vergc_akhil_pages_allocate` (alloc_gen.c) while the flag
     `vergc_akhil_pages_active` is up, and `vergc_ff_allocate` otherwise;
  3. appended too: `vergc_pages_init3_nozero`, pages mode's start-up, init3
     without zero_heap (trusted; see the comment at its definition below).

The flag is up only for the length of akhil's minor_collect run on the pages
heap (pages mode, VERGC_MINOR=akhil or compare); everywhere else, first-fit
mode included, `allocate` is first-fit's.  akhil's promotion is proved
against the first-fit allocator only, so the redirected run is unverified
glue: a reference to compare ours with, never the default.
"""
import sys

src, dst = sys.argv[1], sys.argv[2]
text = open(src).read()

SIG = "(heap_t heap, uint64_t *fp_ref, phase_state *phase, uint64_t wosize, uint64_t tag)"
old = "uint64_t\nallocate" + SIG + "\n{"
if text.count(old) != 1:
    sys.exit(f"hook_allocate: the definition of allocate found {text.count(old)} times in {src}")
text = text.replace(old, "uint64_t\nvergc_ff_allocate" + SIG + "\n{")

inc = '#include "internal/GC_Gen_Impl.h"\n'
if text.count(inc) != 1:
    sys.exit(f"hook_allocate: {inc.strip()} found {text.count(inc)} times in {src}")
text = text.replace(inc,
                    inc + "\n"
                    "/* VERGC_MINOR=akhil|compare in pages mode (verified_gc/pages/hook_allocate.py):\n"
                    "   test only, unverified */\n"
                    "extern int vergc_akhil_pages_active;\n"
                    "uint64_t vergc_ff_allocate" + SIG + ";\n"
                    "extern uint64_t vergc_akhil_pages_allocate(uint64_t wosize, uint64_t tag);\n",
                    1)
text += (
    "\n/* VERGC_MINOR=akhil|compare in pages mode (verified_gc/pages/hook_allocate.py):\n"
    "   test only, unverified */\n"
    "uint64_t\nallocate" + SIG + "\n"
    "{\n"
    "  if (__builtin_expect(vergc_akhil_pages_active, 0))\n"
    "    return vergc_akhil_pages_allocate(wosize, tag);\n"
    "  return vergc_ff_allocate(heap, fp_ref, phase, wosize, tag);\n"
    "}\n"
)
# --- Pages mode's start-up without zero_heap (TRUSTED; design doc §18.22) ---
# init3 is init_top (zero_heap, then the layout step `init`, pr := 0, cr := 0)
# followed by minor_heap_reset and tn := 0.  zero_heap zeroes the spec heap
# [0, heap_size); under the bridge's NULL-base trick (heap.data = NULL, offsets
# are absolute addresses) that is the whole process below the heap, so the
# bridge runs init3 without it, on calloc'd memory: the heap is zero on
# [zero_addr, heap_size), the only part the collector reads or writes; the
# bytes below zero_addr, which the model's initial heap also calls zero, are
# not the collector's.  The two bodies are checked here, so that the wrapper
# below stays init3 minus zero_heap.
INIT3 = """bool GC_Impl_Pages_TopMark_init3(GC_Impl_Pages_TopMark_pcs c)
{
  bool ok = init_top(c.heap, c.t, c.pr, c.cr);
  if (ok)
  {
    minor_heap_reset(c.mh);
    c.tn[0U] = (size_t)0U;
    return ok;
  }
  else
    return ok;
}
"""
INIT_TOP = """static bool init_top(heap_t heap, GC_Impl_Pages_State_pstate_t t, uint8_t *pr, uint64_t *cr)
{
  uint64_t np = (heap_size_u640 - zero_addr1 - 16ULL) / 32768ULL;
  if (np > 0ULL)
  {
    zero_heap(heap);
    init(heap, t);
    pr[0U] = 0U;
    cr[0U] = 0ULL;
    return true;
  }
  else
    return false;
}
"""
for name, body in (("init3", INIT3), ("init_top", INIT_TOP)):
    if text.count(body) != 1:
        sys.exit(f"hook_allocate: {name} is not the expected body in {src}; "
                 "check vergc_pages_init3_nozero against it")
if text.count("static void init(heap_t heap, GC_Impl_Pages_State_pstate_t t)\n{") != 1:
    sys.exit(f"hook_allocate: the layout step `init` not found once in {src}")
text += (
    "\n/* Pages mode's start-up (verified_gc/pages/hook_allocate.py): init3 without\n"
    "   zero_heap, on calloc'd memory.  TRUSTED (design doc 18.22). */\n"
    "bool vergc_pages_init3_nozero(GC_Impl_Pages_TopMark_pcs c)\n"
    "{\n"
    "  uint64_t np = (heap_size_u640 - zero_addr1 - 16ULL) / 32768ULL;\n"
    "  if (!(np > 0ULL))\n"
    "    return false;\n"
    "  init(c.heap, c.t);\n"
    "  c.pr[0U] = 0U;\n"
    "  c.cr[0U] = 0ULL;\n"
    "  minor_heap_reset(c.mh);\n"
    "  c.tn[0U] = (size_t)0U;\n"
    "  return true;\n"
    "}\n"
)
open(dst, "w").write(text)
