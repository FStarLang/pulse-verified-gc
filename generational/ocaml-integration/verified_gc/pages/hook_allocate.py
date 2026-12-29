#!/usr/bin/env python3
"""Write a copy of the extracted GC_Gen_Impl.c whose `allocate` can send a
promotion to the page allocator, for VERGC_ALLOC=pages with VERGC_MINOR=akhil
or compare (TEST ONLY, UNVERIFIED; see alloc_gen.c, "Pages mode").

    hook_allocate.py <snapshot>/GC_Gen_Impl.c <out>/GC_Gen_Impl_hooked.c

The snapshot itself is never modified.  The copy differs from it in two
places, each checked against the snapshot's text:

  1. the verified first-fit `allocate` is renamed `vergc_ff_allocate`;
  2. a new `allocate`, appended at the end, calls
     `vergc_akhil_pages_allocate` (alloc_gen.c) while the flag
     `vergc_akhil_pages_active` is up, and `vergc_ff_allocate` otherwise.

(Pages mode's start-up is the extracted, proved GC_Impl_Pages_TopRt_init_rt:
init3 on a heap that is zero on entry, design doc §18.22 option 2.  It is no
longer a copy appended here.)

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
open(dst, "w").write(text)
