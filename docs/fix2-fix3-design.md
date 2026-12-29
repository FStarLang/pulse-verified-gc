# Fix 2 (write cost) and Fix 3 (pages memory): designs

Branch `sheera/runtime-select`, tip 8ac037ce plus uncommitted comment fixes.
Fix 2 is implemented for first-fit (see "FF bridge results") and for pages
(see "Pages bridge results"); Fix 3 steps 1 to 3 (the spec) are done, the Pulse code is not (Fix 3, section 6).  Line numbers in the older sections are those of the working
tree on 2026-12-23.  "Measured" means measured on 21-22 Dec
(scratchpad `bench`, `bench2`, `bench3`), or on 24 Dec where the text says
so; "guess" marks an estimate.

Rules the designs keep: no admits or assumes; rlimit ≤ 40, each proof under
75% of its limit; Akhil's modules (GC.Gen.*, MarkSlice, FusedSweepCoalesce,
Allocator, MarkBounded) unchanged; PR #66 modules (GC.Spec.Top.*) changed
only with permission; no theorem weakened.

---

## Fix 2: a major write costs about 6 ns more on VERGC_FF=1 and pages

### What was measured

- `wmicro` (swaps in a 5,000,000-element int array, two `caml_modify` per
  swap), ns per write, stw: none 7.25, FF=1 13.00, pages 13.80; incremental
  7.35, 13.10, 13.85 (`bench2/micro/table.txt`).
- quicksort 5000000: 159,087,169 major writes on every driver (instrumented
  build, counts only).  159M × 5.75 ns = 0.91 s predicted (FF=1), 1.04 s
  (pages); measured gaps 0.76 s and 0.87 s.
- How the extra 6 ns splits between the block lookup and the verified
  wrapper was not measured on 21-22 Dec.  Steps 0 and 0b measured it: next
  section.

### Step 0 and 0b results (2026-12-24)

Raw timings: `~/Documents/bench-results/2026-12-24-fix2-step0/`
(`quicksort.txt`, `wmicro.txt`: step 0; `step0b.txt`: step 0b).

**Conditions.**
- Tip bf2d5816, native, stw, heap 8,000,000 words, `quicksort 5000000`:
  159,087,169 major writes in every variant counted (step 0's five).
- 5 runs per variant, interleaved, one timed run at a time, medians of wall
  time, `caffeinate -i`, AC power.  Load at each start: 2.32-3.46.
- Intel i5-1038NG7, Apple clang 12.  The variants are C mock-ups built in
  scratch, not verified code.
- They skip work only for values that are not pointers, which is every
  write quicksort and `wmicro` make; the added test is included in the times.
- `quicksort` prints nothing.  An untimed copy printing a digest of the
  array gave the same sorted result for every variant.

**Step 0, quicksort: lookup against wrapper (FF=1).**

| variant | median s | range | ns/write over no flags |
|---|---|---|---|
| no flags (Akhil's driver) | 2.807 | 2.610-2.876 | 0 |
| A: FF=1 as now | 3.673 | 3.438-4.004 | 5.4 |
| B: lookup skipped, wrapper kept | 3.340 | 3.199-3.517 | 3.4 |
| C: lookup kept, direct store | 2.792 | 2.616-2.883 | -0.1 |
| C2: lookup kept, then `modify_field` | 3.182 | 2.895-3.270 | 2.4 |

- Lookup (A - B): **2.1 ns**.
- Whole wrapper (A - C): 5.5 ns.  C also drops work Akhil's barrier does,
  so this is not the wrapper's share of the gap.
- Wrapper beyond `modify_field` (A - C2): **3.1 ns**.

**Step 0, `wmicro`** (100M writes, 5,000,000-element array):

| variant | FF=1 median s | range | pages median s | range |
|---|---|---|---|---|
| A: as now | 1.735 | 1.715-1.854 | 1.807 | 1.782-1.857 |
| B | 1.599 | 1.566-1.930 | 1.416 | 1.395-1.468 |
| C | 1.073 | 1.058-1.355 | 1.172 | 1.149-1.471 |
| C2 | 1.322 | 1.277-1.555 | 1.398 | 1.378-1.681 |

No flags: 1.110 s (1.099-1.520).

| ns/write | FF=1 | pages |
|---|---|---|
| gap to no flags | 6.3 | 7.0 |
| lookup (A - B) | 1.4 | 3.9 |
| whole wrapper (A - C) | 6.6 | 6.4 |
| wrapper beyond `modify_field` (A - C2) | 4.1 | 4.1 |

On pages the lookup and the wrapper's excess add up to more than the gap, so
they are not exact shares.

**Step 0b, quicksort: the pieces of the wrapper (FF=1).**  Each variant skips
one piece of `writegr`; the last two are the plans.

| variant | median s | range | saved, ns/write | saved, cycles/write | over no flags |
|---|---|---|---|---|---|
| A: as now | 3.537 | 3.516-3.556 | 0 | 0 | 1.30x |
| control: identical copy of `writegr` | 3.528 | 3.476-3.740 | 0.1 | 1.0 | 1.30x |
| no second header read | 3.574 | 3.460-3.725 | -0.2 | 0.9 | 1.32x |
| slot used directly, not `obj + 8*i` | 3.416 | 3.341-3.725 | 0.8 | 3.1 | 1.26x |
| rare paths out of line | 3.393 | 3.354-3.635 | 0.9 | 3.8 | 1.25x |
| no table capacity check | 3.329 | 3.304-3.574 | 1.3 | 4.5 | 1.23x |
| C2: lookup, then `modify_field` | 3.043 | 3.025-3.526 | 3.1 | 10.1 | 1.12x |
| **2A mock-up** | 3.116 | 3.089-3.356 | 2.7 | 9.3 | **1.15x** |
| **2A+ mock-up** | 2.891 | 2.858-3.164 | 4.1 | 13.8 | **1.065x** |
| no flags | 2.714 | 2.709-2.844 | 5.2 | 17.2 | 1.00x |

- The control moves by about 1 cycle (0.3 ns), so smaller differences,
  the second header read among them, are noise.
- "Rare paths out of line": the paths for marking and for remembering a slot.
  With them inline, the compiler loads their state and saves registers on
  every write.  The variant also let it skip loading the old value when the
  new one is not a pointer; the 0.9 ns covers both.
- 2A mock-up: no lookup, slot passed, no header read.  2A+ mock-up: also no
  capacity check (no write here remembers a slot) and rare paths out of line.
- 2A alone is 0.40 s behind no flags, not the 0.1-0.2 s guessed in §3.

**Not measured.**
- Verified and extracted code: every number for 2A and 2A+ is a mock-up's.
- The step 0b pieces, 2A and 2A+ on pages, on `wmicro`, or on any program
  other than quicksort.
- Incremental mode, and any write of a pointer (remembering, darkening).
- What the 1.1 ns left in the 2A+ mock-up is.
- The block map's own cost (`bm_record_hdr`): the mock-ups still kept it.

### FF bridge results (2026-12-24)

`ff_bridge.c` now calls the verified, extracted `FFGen.writegs` with the slot
address (first-fit only).  The block lookup and the block map run only under
`VERGC_CHECK_HEAP=1`.

Raw timings: `~/Documents/bench-results/2026-12-24-fix2-ff-bridge/`
(`quicksort.txt`, `wmicro.txt`, and the script, `run.py`).

**Conditions.**
- Native, stw, heap 8,000,000 words; 5 runs per variant, interleaved, one
  timed run at a time, medians of wall time, `caffeinate -i`, AC power.
  Load at each start: 2.89-3.45 (quicksort), 2.76-3.07 (`wmicro`).
- "Before" is 920db430's C sources, rebuilt; "after" is the same with the
  bridge change.  "No flags" is the "before" binary without `VERGC_FF`.
- ns/write is the whole run time over the number of writes.  For quicksort
  that is step 0's count, 159,087,169, not recounted here.
- An untimed copy of quicksort printing a digest of the array gave the same
  sorted result for the three variants.

**quicksort 5000000.**

| variant | median s | range | ns/write | over no flags, ns/write | ratio |
|---|---|---|---|---|---|
| no flags | 2.752 | 2.704-3.212 | 17.30 | 0 | 1.000x |
| FF=1 before | 3.560 | 3.549-3.837 | 22.38 | 5.08 | 1.293x |
| FF=1 after | 2.977 | 2.911-3.382 | 18.71 | 1.41 | **1.082x** |

**`wmicro`** (100M writes, 5,000,000-element array).

| variant | median s | range | ns/write | over no flags, ns/write | ratio |
|---|---|---|---|---|---|
| no flags | 1.093 | 1.056-1.470 | 10.93 | 0 | 1.000x |
| FF=1 before | 1.678 | 1.636-1.829 | 16.78 | 5.84 | 1.534x |
| FF=1 after | 1.232 | 1.170-1.512 | 12.32 | 1.39 | **1.127x** |

Both are still outside the 5% rule.  The 2A+ mock-up measured 1.065x on
quicksort, in a separate session (step 0b).

**Not measured.**
- Incremental mode.
- Writes of pointers (the remembering and darkening paths).
- Any program other than these two.
- Pages (next section).
- What the remaining 1.4 ns/write is.

**Tests.**
- `VERGC_FF=1`, full OCaml testsuite: 2912 passed / 77 expected failures /
  0 new / 41 skipped, in both stw and incremental (2026-12-24, one Mac;
  without `VERGC_CHECK_HEAP=1`).
- The integration tests pass with `VERGC_FF=1`, stw and incremental, with and
  without `VERGC_CHECK_HEAP=1`.

### Pages bridge results (2026-12-25)

`alloc_gen.c` (`VERGC_ALLOC=pages`) now calls the verified, extracted
`TopMark.write3s` with the slot address.  The block lookup
(`pages_block_of`) and its run-head cache are used only under
`VERGC_CHECK_HEAP=1`, which now also rejects a write to a no-scan block.
That the block is scannable is now trusted for pages too
(`OCAML_INTEGRATION.md`, "Trusted by design").

Raw timings: `~/Documents/bench-results/2026-12-25-fix2-pages-bridge/`
(`quicksort.txt`, `wmicro.txt`, `summary.txt`, the binaries, and the script,
`run.py`).

**Conditions.**
- As for first-fit: native, stw, heap 8,000,000 words; 5 runs per variant,
  interleaved, one timed run at a time, medians of wall time,
  `caffeinate -i`, AC power.  Load at each start: 2.38-2.76 (quicksort),
  2.20-2.35 (`wmicro`).
- "Before" is main (78695689); "after" is the same with this change.  "No
  flags" is the "before" binary without `VERGC_ALLOC`.
- ns/write is the whole run time over the number of writes (159,087,169 for
  quicksort, step 0's count, not recounted here; 100M for `wmicro`).
- An untimed copy of quicksort printing a digest of the array gave the same
  sorted result for the three variants.

**quicksort 5000000.**

| variant | median s | range | ns/write | over no flags, ns/write | ratio |
|---|---|---|---|---|---|
| no flags | 2.625 | 2.587-2.873 | 16.50 | 0 | 1.000x |
| pages before | 3.552 | 3.510-3.645 | 22.33 | 5.82 | 1.353x |
| pages after | 2.772 | 2.741-3.036 | 17.42 | 0.92 | **1.056x** |

**`wmicro`** (100M writes, 5,000,000-element array).

| variant | median s | range | ns/write | over no flags, ns/write | ratio |
|---|---|---|---|---|---|
| no flags | 1.012 | 0.996-1.350 | 10.12 | 0 | 1.000x |
| pages before | 1.655 | 1.634-1.673 | 16.55 | 6.43 | 1.636x |
| pages after | 1.124 | 1.103-1.408 | 11.24 | 1.13 | **1.112x** |

Both are still outside the 5% rule, quicksort narrowly.  The first-fit
table above is from another session, so the two are not compared directly.

**Tests.**
- `VERGC_ALLOC=pages`, full OCaml testsuite: 2912 passed / 77 expected
  failures / 0 new / 41 skipped, in both stw and incremental (2026-12-25, one
  Mac; without `VERGC_CHECK_HEAP=1`).  Reports: `testsuite-summary-stw.md`
  and `testsuite-summary-incremental.md`, with the raw timings.
- The integration tests (`test` and `test-native`) pass with
  `VERGC_ALLOC=pages`, stw and incremental, with and without
  `VERGC_CHECK_HEAP=1`.
- With `VERGC_CHECK_HEAP=1`, deliberate writes to a no-scan block, a
  promoted no-scan block, one word past a block, a misaligned address and a
  freed block each stop with a fatal error.

**Not measured or not run.**
- The full OCaml testsuite with `VERGC_CHECK_HEAP=1`.
- Timings in incremental mode, of writes of pointers (the remembering and
  darkening paths), and of any program other than these two.
- What the remaining 1 ns/write is.

### 1. Where the cost is

The entry point for all drivers is the patched `caml_modify`
(`ocaml-4.14-verified-gen/runtime/memory.c:615`), which calls
`vergc_modify` (`alloc_gen.c:2849`) for a slot outside the nursery and adds
the slot to `caml_ref_table` when it returns true (`memory.c:644-645`).
`caml_initialize` goes to `vergc_initialize` (`alloc_gen.c:2866`).

**No flags (Akhil's driver, the reference).**  `vergc_modify` calls the
extracted `modify_field(&gc_gen_heap, slot, v)`
(`GC.Gen.Impl.Barrier.fst:200`; C at `GC_Gen_Impl_hooked.c:2966`): read the
old value, read the phase, darken while marking, store, return "new young
and old not".  The block holding the slot is **ghost** (`#x: erased obj_addr`,
`Barrier.fst:201`): the C passes only the slot address.  No header read, no
lookup.

**VERGC_FF=1.**  `vergc_modify` → `vergc_ff_write` (`ff_bridge.c:432`):
1. `ff_block_of(a)` (`ff_bridge.c:234`, trusted C): `bm_find` (`:226`, one
   bitmap word and a `clz`, or `ff_bot[k]`), then the block's header read and
   a range check (`:237-240`);
2. `GC_Impl_FFGen_writegr(&ff_c, obj, (a - obj) / 8, val)`
   (`GC.Impl.FFGen.fst:796`; C at `GC_Gen_Impl_hooked.c:4412`): the table
   count against its capacity, **the block's header read again for its tag**
   (`scn`, `FFGen.fst:825-828`), the phase read, the old value, the
   darkening when marking and scannable, the store, the slot pushed on the
   state's own table when `scn && young w && not (young old)`;
3. Fix B's check, `*ff_c.tn > ff_rt_threshold` (`ff_bridge.c:438`).

The block map behind step 1 also costs outside the barrier: `bm_record_hdr`
(`ff_bridge.c:202`) runs for every block `alloc_rt` returns (`:369`) and every
scannable block a minor collection promotes (`:299`).  Not measured.

**Pages.**  `vergc_modify` → `pages_write` (`alloc_gen.c:2192`):
1. `pages_block_of(a)` (`alloc_gen.c:2043`, trusted C): pool page, one
   multiply and divide by the slot size; run page, the cached run head
   (`pages_run_head`, `:1980`) and a walk over the run's headers from its
   start;
2. `GC_Impl_Pages_TopMark_write3r(pages_pcp(), obj, i, val)`
   (`GC.Impl.Pages.TopMark.fst:818`): the same steps as `writegr`, with the
   tag read from the header (`:849-851`).

In `wmicro` and quicksort the array is one large block: on pages it lives in
a run, so the lookup takes the run path (the cache check, then one header).

**What the verified wrappers need the block for.**  The contract is the
model's event `EWrite (Major o) i v` (PR #66, `GC.Spec.Top.CodeRun`),
reached through `CR.allowed` and the precondition
`U64.v obj == Abs.pos o + 8` (`FFGen.fst:799-800`, `TopMark.fst:821-822`).
`o` and `i` are already ghost (`(o: erased nat)`).  The only *run-time* use
of `obj` in the wrappers is to compute the slot `a = obj + 8*i` and to read
the header for `scn`.  The proof does not check that the C's `obj` is right:
that is a trusted obligation of the bridge (`ff_bridge.c:36-40`,
`alloc_gen.c:2032-2042`), checked only under `VERGC_CHECK_HEAP=1`.  The
bridge already trusts that no write reaches a no-scan block
(`ff_bridge.c:41-46`).

### 2. Options

**What OCaml does here.**
- 4.14 `caml_modify` (`ocaml-4.14-unchanged/runtime/memory.c:617-657`): on
  the slot only.  Store, then darken `old` when marking, then add the slot to
  the ref table when `val` is young.  No block, no header.
- OCaml 5 (`~/ocaml`, 5.2.0+dev, `runtime/memory.c:178-225`): `caml_modify`
  calls `write_barrier((value)fp, 0, *fp, val)`, passing the slot as the
  "object" with field 0.  No block lookup, no header.

**Option 2A: slot-addressed wrappers, block ghost (Akhil's form).**
New wrappers `FFGen.writegs` and `TopMark.write3s` that take the slot `a`
and keep the block ghost, as `modify_field` does:
- arguments `(cp) (a: hp_addr) (w: U64.t)` and ghost `o`, `i`, `v`;
- precondition `CR.allowed ... (EWrite (M.Major o) (U64.v i) v)` (unchanged
  event), `U64.v a == Abs.hp (o + 1 + U64.v i)`, `w == W.concv v`, and
  `GC.Spec.Fields.scannable (hof ...) (Abs.obj_of o)`;
- body: `writegr`'s without the header read; `scn` is the precondition, so
  `rc = young w && not (young old)` and the darkening test is `marking`.

The bridge calls them with the field address; `ff_block_of` and
`pages_block_of` run only under `VERGC_CHECK_HEAP=1`.  In FF mode the block
map is then needed only for that check: `bm_record_hdr` can run only when
the check is on.

**Option 2B: the object-start table (#48), verified.**  The trusted lookup
is replaced by a proved one.
- For first-fit, #48's implementation keeps the table in the allocator, the
  sweep and the promotion (`FusedSweepCoalesce`, `Allocator`,
  `Gen.Impl.Cheney`/`Promote`: `docs/main-merge-impact.md:206-225`).  These
  are Akhil's modules and are read-only, so #48 as designed is excluded.  A
  table kept at the wrapper boundary instead (as the C block map is) would
  be new verified code in `FFRt`, with #48's intern.c problem (decision (b)).
- For pages, a proved `block_of` over the page records is possible (the
  page map already gives pool slots by arithmetic).
- Either way the lookup stays on every write: it removes trust, **not**
  time.

**Option 2C: C-only trimming, no proof change.**  Make sure `pages_write`,
`vergc_ff_write` and the wrappers inline into `vergc_modify` (CFLAGS already
have `-O2 -flto`, `verified_gc/Makefile:12`; whether they are inlined now is
not measured), and move Fix B's threshold test off the write path (check
`tn` at the next minor allocation instead).  Small gain at best (guess); the
lookup and the second header read stay.

### 3. Per option: changes, contracts, gain, risk

**2A.**
- Proof changes, all in our modules:
  - `GC.Impl.FFGen` (new `writegs`, next to `writegr`, `FFGen.fst:796`);
    the tag lemma `dk_eq` (`:728`) is replaced by a phase-only fact;
  - `GC.Impl.Pages.TopMark` (new `write3s`, next to `write3r`,
    `TopMark.fst:818`); `tag_scan` is not needed;
  - the witnesses (vacuity rule): a write through the new wrapper in
    `GC.Impl.FFRtExample` and `GC.Impl.Pages.TopRtExample`.
- The model lemmas the wrappers call stay as they are:
  `Gl.write_g` (`GC.Spec.Top.CodeFFGlue`), `PW.write_major`
  (`GC.Spec.Top.CodePagesWrite`), `PD.write_tbl`
  (`GC.Spec.Top.CodePagesDup`).  They take `o` and the scannability as
  model facts; the code's `scn` is replaced by the precondition.
  - Expected: **no PR #66 change**.
  - Unknown until written: whether these lemmas state the "remember" and
    "darken" tests through the header's tag in a form that needs a variant.
    If one does, I will stop and ask before changing a GC.Spec.Top module.
- C changes: `vergc_ff_write` (`ff_bridge.c:432`) and `pages_write`
  (`alloc_gen.c:2192`) call the new wrappers with `a`; lookups and
  `bm_record_hdr` only under `VERGC_CHECK_HEAP`.
- Trusted base:
  - one obligation, "the C's `obj` is the block holding the field", becomes
    "there is such a block, scannable", which is what the bridge's
    no-scan rule (`ff_bridge.c:41-46`) and the intern.c note (`:190-195`)
    already state;
  - nothing proved before becomes trusted;
  - the trusted lookup code (about 90 lines of C) leaves the default path.
- Gain, FF=1 (mock-up, step 0b): 2.7 of the 5.2 ns; quicksort 0.40 s
  behind no flags (1.15x).  The guess here was 0.1-0.2 s; it was wrong,
  because the capacity check and the inline rare paths stay.  Pages: not
  measured.
- Risks:
  - the new wrappers' rlimit: `writegr` runs at `--z3rlimit 40` today
    (`FFGen.fst:795`); the new one has less to prove, but its usage is
    unknown until checked under three seeds;
  - `VERGC_CHECK_HEAP=1` loses its every-write lookup check unless kept
    under the flag (planned).

**2B.**
- Proof changes: a new spec and proved table (#48's part A was about 2.1k
  lines, `docs/pages-allocator-proof-plan.md:474`), threaded through the
  FFRt wrappers; for pages, a proved `block_of`.  No PR #66 change expected.
- Gain: none for speed (guess: the same or slower than the C map).  It
  removes a trusted lookup.
- Risk: large; first-fit variant excluded by the read-only rule as #48 was
  designed.

**2C.**
- No proof change.  Gain: unknown, likely under 1 ns (guess).  Risk: none.

### 4. Plan: 2A+

2A, plus the two changes step 0b showed 2A needs.  It is still the form of
Akhil's own barrier (`Barrier.fst:200-201`), and the one 4.14 and OCaml 5
use: the write needs the slot, not the block.  2B is worth doing only for
assurance, and the write path would not need its table.

**(a) 2A as approved.**
- `FFGen.writegs` and `TopMark.write3s` take the slot; the block and the
  field index are proof-only.  No lookup, no header read.
- **Trusted C edge.**  "The block holding the field is scannable" goes into
  the list in `OCAML_INTEGRATION.md` ("Trusted by design", the row on major
  writes).
  - FF=1 already trusts this (`ff_bridge.c:41-46`).
  - **Pages did not before this fix**: `write3r` reads the tag.  For pages it is a
    new trusted condition.
- **Under `VERGC_CHECK_HEAP=1`** the lookup and its checks still run at every
  write.
  - `pages_check_field` gains the no-scan test `ff_check_field` has.
  - FF's block map (`bm_record_hdr`) is kept up only when the check is on.
- **Vacuity witnesses**: a write through each new wrapper, in
  `GC.Impl.FFRtExample` and `GC.Impl.Pages.TopRtExample`.

**(b) Capacity checked only when a slot is remembered.**
- The wrapper returns false, having done nothing, only when it must remember
  the slot and the table is full.  The bridge's grow-and-retry loop stays.
- The contract is `writegr`'s, unchanged: false still means no event, and
  still cannot happen when the remembered set is empty and `tcap > 0`.

**(c) Rare paths out of line.**
- The fast path reads the phase and tests the new value (and the old one, if
  the new one is young).  If the collector is marking or the slot must be
  remembered, it calls a second function before writing anything; otherwise
  it stores and returns.
- The second function does the whole write: capacity check when remembering,
  darken when marking, store, push.
- It is kept out of line by `[@@CPrologue "KRML_NOINLINE"]`, as `sweep_slots`
  is (`GC.Impl.Pages.SweepPage.fst:103`); Custard drops `CNoInline`.

**Files that change.**

| file | change |
|---|---|
| `GC.Impl.FFGen` | `writegs`, its out-of-line path, the table lemma below |
| `GC.Impl.Pages.TopMark` | `write3s`, the same |
| `GC.Impl.FFRtExample`, `GC.Impl.Pages.TopRtExample` | witnesses |
| `ff_bridge.c` | `vergc_ff_write` passes the slot; lookup and block map only under the check |
| `alloc_gen.c` | `pages_write` the same; the no-scan test in `pages_check_field` |
| `OCAML_INTEGRATION.md`, `generational/snapshot/` | the trusted row; re-extracted C |

**Proofs affected.**
- `writegs` and `write3s` are new proofs from the bodies of `writegr` and
  `write3r`.  Scannability comes from the precondition, so the tag half of
  `dk_eq` (FF) and `tag_scan` (pages) are not used.
- **(b) needs a new lemma.**  `Gl.write_g` (`CodeFFGlue.fst:493`) and
  `PD.write_tbl` (`CodePagesDup`) both require `n < Seq.length tv`, which
  fails for a write that remembers nothing when the table is full.
  - The way round, in our modules: apply them to the table with one ghost
    word appended, then drop that word.  `tbl_e` should allow this, since it
    speaks only of the first `n` entries (`CodeMinor.tbl_ok`).  Not proved yet.
- `writegr`, `write3r` and their by-value forms stay for the existing
  examples.  The end theorems' statements do not change: the event is the
  same `EWrite (Major o) i v`.

**No change to Akhil's modules (GC.Gen.*, MarkSlice, FusedSweepCoalesce,
Allocator, MarkBounded) or to GC.Spec.Top.\*.**  That is the plan, from
reading the statements; only the proof confirms it.  If the ghost-word lemma
fails, I stop and ask.

**Expected result.**  Quicksort FF=1 at about **1.065x** no flags (mock-up;
1.30x now).  That is still outside the 5% rule.

**Still open.**
- The last 1.1 ns.  One candidate, not measured: Fix B's threshold test runs
  on every write (`ff_bridge.c:416`) and could run only after a push.
- The gain on pages.
- Incremental mode: while marking, every write takes the out-of-line call,
  which may cost more than today.
- Writes that remember a slot take it too.
- Whether the extracted C compiles as well as the mock-up, and the new
  proofs' rlimit use.

### 5. Test and benchmark plan

0. **Done (2026-12-24)**: steps 0 and 0b, results above.
1. Verify: the changed modules and their witnesses, 3 seeds, no admits,
   rlimit ≤ 40, each proof under 75% (`--query_stats`, as for TopRt).
2. Build; `make test` and `make test-native`, stw and incremental, for no
   flags, FF=1 and pages (12 runs); also with `VERGC_CHECK_HEAP=1` for FF=1
   and pages (the lookup check).
3. `wmicro` stw and incremental, 5 runs, three drivers, and a variant that
   writes young pointers (the remembering path): target, FF=1 and pages
   within 5% of no flags.  The mock-up predicts 6.5% on quicksort, so this
   may be missed; report it either way.
4. The 7 programs, stw, 5 runs each, three drivers, same arguments and heap
   sizes, interleaved old/new binaries (the 22 Dec run showed that day-to-day
   drift is larger than some of the gaps).  Report medians and min-max.
5. OCaml testsuite, pages incremental and FF=1 incremental: 0 new failures.

Rules as before: one heavy job at a time, `caffeinate -i`, AC power, load
below 3.5 at each start, recorded.

---

## Fix 3: pages makes 1/8 of the heap resident at start-up

### What was measured

- RSS, stw medians (MiB), no flags against pages:
  - nbodies (heap 33554432 words): 5 against 39;
  - fasta (134217728 words): 36 against 158.
- `hello` at 5 heap sizes: pages − none matched heap/8 + 48 B per page within
  about 2 MiB (`bench2/mem/table.txt`).
- Time (stw medians): nbodies 1.10 s against 1.03; fasta 0.45 against 0.39.
  How much of the time gap is the start-up page faults is **not measured**.

### 1. Where the cost is

- `alloc_gen.c:750`: the major heap is `calloc`'d, so untouched memory
  costs nothing (the first-fit drivers touch it as they use it).
- Pages start-up: `GC_Impl_Pages_TopRt_init_rt(vergc_pc)`
  (`alloc_gen.c:2014`) → `TopRt.init_rt` (`GC.Impl.Pages.TopRt.fst:165`) →
  `GC.Impl.Pages.Init.init` (`Init.fst:72`):
  - **`Init.fst:83-96`**: one `write_word` of the free-page header
    (`page_hdr`, a blue block of `page_wsize - 1` words) at the base of
    every 32 KiB page, touching one 4 KiB OS page in eight;
  - `Init.fst:99` `reset_state` (`State.fst:880-888`): one 48-byte page
    record per page (8192 pages, 384 KiB, for nbodies' heap);
  - `Init.fst:104-112`: the tail header after the last whole page.
- Why the header is there: the spec's initial heap is "every page a free
  page" (`GC.Spec.Pages.Init.fst:62-91`, `free_pages`, `init_heap`), and
  `pages_ok` asks each free page to be one blue block
  (`free_page_shape`, `GC.Spec.Pages.Shape.fst:60`).  The code's heap is
  the model's heap word for word (`crep3`, `is_heap c.heap (CP.hof x)`), so
  the header must be physically written.
- Pages are used from the bottom: `find_free` (`GC.Impl.Pages.Pool.fst:130`)
  returns the lowest free page above a hint.
  - `pool_init` (`Pool.fst:203`) then writes every slot header of the page
    it sets up, as OCaml 5's `pool_initialize` does.
  - Runs: `find_run` and `new_run` (`GC.Impl.Pages.Large.fst:443`, `:584`).
- The initial configuration is in PR #66's modules:
  - `GC.Spec.Top.PagesAlloc.fst:111-114` (`Init.init_heap zero_heap`,
    `Init.init_state`);
  - `GC.Spec.Top.CodePages.fst:170`.
- Top modules that use the initial state or `pages_ok`'s free-page facts
  (from `grep`; how deeply is not known):
  - `PagesFits.fst:56-60` (`init_fits`: page 0 is `Free`);
  - `PagesInst.fst:87-104` (`init_swept`, `init_all_blue`);
  - `PWPages.fst:66` (`kinds_init`);
  - `PagesAllocOk`, `PagesFree`, `PagesStep`, `PagesStepOk`.

### 2. Options

**What OCaml does here.**
- 4.14: the heap grows by chunks on demand (`caml_alloc_for_heap`,
  `ocaml-4.14-unchanged/runtime/memory.c:252-283`, malloc or mmap); a new
  chunk becomes free blocks of at most `Max_wosize` words
  (`bf_make_free_blocks`, `freelist.c:1722-1744`), so one header per chunk.
  Untouched memory stays untouched.
- OCaml 5: a 32 KiB pool is mapped when a size class first needs one
  (`pool_acquire`, `~/ocaml/runtime/shared_heap.c:183-205`, `caml_mem_map`)
  and laid out then (`pool_initialize`, `:256-285`, every slot header).
  Nothing is written to a pool before its first use.

**Option 3A: a frontier; pages above it are one reserve of blue blocks
("set up a page on first use").**
- The page state gains a frontier `fr`.
  - Pages below `fr` are as now.
  - Pages from `fr` up hold no page headers. They are tiled by blue blocks
    of at most 255 pages each (the spec's `blue_hdr` takes `w < 2^20` words,
    `Init.fst:38`; 255 × 4096 − 1 fits), then the tail as now.
- Start-up writes one header per 255 pages and the tail:
  - 32 headers for a 256 MiB heap, 128 for 1 GiB;
  - one OS page each.
- When `find_free` finds no free page below `fr`, the allocator carves page
  `fr`:
  - it writes the page's free header and, when the next page is inside the
    same reserve block, a header at the next page for the rest;
  - then `fr := fr + 1`;
  - a run that needs `k` pages at the frontier carves `k`.
- The sweep never visits pages from `fr` up (they hold no objects).
- The bridge's free-page count (`pages_room_low`, `alloc_gen.c:2155`)
  counts them as free.

**Option 3B: larger pages.**  `page_wsize` from 4096 to, say, 32768 words
(256 KiB): start-up touches 1/64 of the heap instead of 1/8.
- Changes `GC.Impl.Pages.Params` / `GC.Spec.Pages.Params` and with it the
  class table, every pool, the run arithmetic and their proofs' arithmetic.
- Each size class in use holds a whole 256 KiB pool, fully written by
  `pool_init`, so small programs touch more memory per class (guess: worse
  for programs using many classes).

**Option 3C: trusted pre-layout in C.**  Map one 4 KiB template page that
holds `page_hdr` at every 32 KiB position with copy-on-write
(platform-specific VM calls), and change `init_rt`'s precondition from
"the heap is zero" to "the heap is `init_heap`".
- This makes a proved step trusted again, the reverse of what 489290bc did.
- Rejected under "never weaken".

### 3. Per option: changes, contracts, gain, risk

**3A.**
- Spec (ours, GC.Spec.Pages.*):
  - `Inv` (`pstate` at `Inv.fst:54` gains `fr`; `pages_ok` gains the
    reserve shape for pages ≥ `fr`; the invariant "pages ≥ `fr` are `Free`");
  - `Init` (`free_pages`/`init_heap`: the reserve tiling; `init_state` with
    `fr = 0`);
  - `Shape` (a reserve-block shape next to `free_page_shape`);
  - `Alloc` / `Allocator` (the carve step in page acquisition and in
    `find_run`'s spec);
  - `StartSweep` / `Sweep` (pages ≥ `fr` skipped);
  - `GcCorrect` (re-proof against the new `pages_ok`);
  - the pages witnesses (`Witness`, `NurseryWitness`, `NurseryWitness2`,
    `Promote.PulseVacuity`).
- Impl (ours, GC.Impl.Pages.*):
  - `State` (the `fr` cell; `pcs`/`pstate_t` layout, so the bridge's
    `w_len` offsets);
  - `Init` (the tiling loop);
  - `Pool` (`find_free`, `acquire`: carve);
  - `Large` (`find_run`, `new_run`: carve);
  - `Sweep*` (skip);
  - `TopRt.init_rt`;
  - the witnesses `TopRtExample`, `Vacuity`, `IncVacuity`.
- C: `pages_room_low` and the free-page count; the `w_len` constant
  (`alloc_gen.c:1945`, `:1967`).
- **PR #66: very likely changes.**
  - The statements of `PagesAlloc.fst:114` and `CodePages.fst:170` name
    `Init.init_heap`/`Init.init_state`, so their text may not change.
  - The proofs of `PagesFits.init_fits`, `PagesInst.init_swept` /
    `init_all_blue`, `PWPages.kinds_init`, and whatever in `PagesAllocOk`,
    `PagesFree`, `PagesStep`, `PagesStepOk` relies on every free page having
    a header, will need work.
  - Which of these need only re-proof and which need a changed statement is
    unknown until tried.
  - **I would ask before changing any of them.**
- Expected gain (guess):
  - resident memory ≈ no flags' + the page records (48 B per page: 0.4 MiB
    nbodies, 1.5 MiB fasta) + the reserve headers;
  - nbodies from 39 toward about 6 MiB, fasta from 158 toward about
    38 MiB;
  - start-up page faults drop by the same factor (time not measured).
- Risks:
  - the size of the proof work: `pages_ok` is used across the sweep, the
    allocator and gc_correct;
  - the run allocator at the frontier (a run that straddles `fr`);
  - rlimit pressure in the sweep proofs;
  - the reserve tiling at the 255-page bound;
  - pacing: a page-count model that assumed all pages laid out.

**3B.**
- Spec and impl: the Params modules and every proof that unfolds the page
  arithmetic.  PR #66: whatever Top lemma fixes the page size (unknown).
- Gain: 1/8 → 1/64 at start-up (nbodies about 4 MiB instead of 32 MiB of
  headers, guess).  Loss: up to 256 KiB per size class in use.
- Risk: broad re-verification; fragmentation change.

**3C.**  Rejected (moves a proved step to trusted).

### 4. Recommendation

**3A.**
- It is what 4.14 and OCaml 5 do: memory is touched when a page is first
  used.
- It keeps the code's heap equal to the model's (no relation weakened).
- It keeps `init_rt` proved.

It needs your permission for the GC.Spec.Top pages modules listed in §3,
and I would first try to keep their statements unchanged (re-proof only).
If you prefer no PR #66 change, 3B is the only option here that stays
inside our modules, with a smaller gain.

Suggested order: Fix 2 (2A+) first, which is smaller and needs no PR #66
change; then Fix 3.

### 5. Test and benchmark plan

1. Spec first: the new `pages_ok` and `init_heap`, with a witness that the
   initial state satisfies it (vacuity rule) and a carve witness, before any
   Pulse.  3 seeds, rlimit ≤ 40, each proof under 75%.
2. Full verify of every module that depends on `GC.Spec.Pages.Inv`, and the
   extraction diff (`State` layout, `w_len`).
3. Build; the 12 integration runs; `VERGC_CHECK_HEAP=1` runs for pages.
4. Memory: `hello` at the same 5 heap sizes (target: pages − none under
   2 MiB plus the page records), and the 7 programs' RSS.
5. The 7 programs, stw and incremental, 5 runs each, pages and no flags,
   same arguments and heaps, interleaved with the old pages binary: RSS and
   time; nothing slower beyond noise.
6. livegraph's minimum heap for pages (13631488 words now): unchanged or
   better.
7. OCaml testsuite, pages stw and incremental: 0 new failures.

Rules as before: one heavy job at a time, `caffeinate -i`, AC power, load
below 3.5 at each start, recorded.

### 6. Plan for 3A: set up a page when it is first needed (2026-12-25)

**Status:** all six steps done (steps 3 and 4 on 2026-12-27, step 5 on 2026-12-28, step 6 on 2026-12-29). The spec and the Pulse code are proved, the snapshot is extracted, the tests pass, and the benchmark shows no slowdown above 3% that repeats. Two Top modules got one `#restart-solver` line each; no other Top text changed. Results are under "Step 3 results" (with one failure that predates Fix 3), "Step 4 results", "Step 5 results" and "Step 6 results" below. Line numbers are at de463ae4.

**Changed on 2026-12-26:** one reserve block instead of blocks of at most 255 pages. The frontier is a mark in the page map, not a new state cell.

#### Where the extra memory comes from
- `GC.Impl.Pages.Init.fst:83-96`: start-up writes one free-page header in every 32 KiB page. Each write makes one 4 KiB OS page resident, so 1/8 of the heap.
- `GC.Impl.Pages.State.fst:873` (`reset_state`): one 48-byte record per page. 0.4 MiB for a 256 MiB heap. 3A keeps this.
- The heap itself is `calloc`'d (`alloc_gen.c:746`), so an untouched page costs nothing.

#### What changes at run time
1. A `Free` page can be in the reserve. The mark is its `nfree` field: 1 in the reserve, 0 otherwise. Today `nfree` is 0 on every free page, and nothing reads it there.
2. The reserve is a suffix of the pages. The frontier is its first page.
3. One blue block covers the whole reserve. Its header is `bhdr` (up to 2^54 words). `heap_size < 2^57` bytes, so it always fits.
4. Start-up writes that one header and the tail's. Every page starts in the reserve.
5. When the allocator takes the first reserve page, it writes one extra header: the smaller reserve's, at the next page, if there is one. (Changed in step 3: the taken page's own free header is not written first, since `acquire` overwrites it.)
6. A large run takes every reserve page it needs, with one extra header after the run. The search returns the lowest run, so it starts at or below the frontier.
7. After that header, today's `acquire` and `new_run` run unchanged. They overwrite the taken pages' map entries, which clears the marks.
8. The sweep's `span` of the first reserve page is the whole reserve, so the sweep loops jump to the end there. That is one small change in `Sweep` and `SweepInc`.

#### Design rules that keep GC.Spec.Top.* untouched
- Reserve pages keep kind `Free` and `swept = true` (`PagesFits.fst:60`, `PWPages.fst:61`, `free_ok`).
- `Init.init_heap`, `init_state`, `init_all_blue` and `init_alloc_pre` keep their names and types. `pstate` and `page_info` gain no field.
- The first reserve page is a walk page, and its `span` is the reserve. The later ones are not walk pages. So `shape_ok`, `page_local`, `page_steps` and `walk_pages_reached` keep their text, and pool and run pages need no new hypothesis (`PagesFree.fst:79-114`).
- `small_alloc_as` changes the kind of one page only (`PWPages.fst:80`). `no_fit` keeps its text.

#### Files (all ours)
- Spec, `GC.Spec.Pages.*`: `Map`, `Shape`, `Init`, `Frame`, `Pool`, `NewRun`, `Alloc`; a new `Carve`; then re-proof, with edits where needed, in the sweep, `MidSweep*`, `AllocPhase`, `GcCorrect` and witness modules.
- Impl, `GC.Impl.Pages.*`: `State`, `Init`, `Pool`, `Large`, `Sweep`, `SweepInc`; then `TopRt` and the witnesses.
- C: only the regenerated snapshot. `VERGC_PAGES_W_LEN` stays 272, since there is no new cell. `pages_room_low` counts by kind, so it needs no change.

#### Order of work, with a stop after each step
1. **Spec shape and init.** New reserve shape, `init_heap`, and `init_pages_ok` with a witness. Then re-check `Top.PagesFree`, `PagesFits`, `PagesInst` and `PWPages` unedited. **If one fails and only an edit to it would help, stop and ask.**
2. **Carve.** Prove it keeps the invariant in all three phases, with a witness in each: one page, a run across the frontier, and the last page of the reserve. Done in two layers, because the allocator will call `Carve` and the marking and sweeping invariants are defined above the allocator:
   - `Carve` (below `Pool`): `carve` for one page, `carve_to` for several; `carve_ok`, `carve_to_ok` for `pages_ok`; `carved` for what is left alone.
   - `CarvePhases` (above `MidSweepAlloc`): `carve_phase`, `carve_to_phase` for `inv_sw` in every phase.
   - `CarveWitness`: `one_page`, `run_across`, `last_page`, each in every phase, on a heap of at least 4 pages.
   - `Frame.page_shape_frame`, `page_local_frame`, `Step.map_ok_same_kinds` and `others_local` gained a hypothesis about the reserve.
3. **Allocator and dependents.** Then every Top module. Done; Top needed two `#restart-solver` lines (see "Step 3 results").
   - `Ready` (below `Pool`): `ready g pm i k` writes one header, for the reserve that is left at page `i + k`, when the pages taken include the reserve's first pages and some are left. Otherwise it writes nothing.
   - The allocator does not call `carve_to`. `acquire` and the new run overwrite the headers and map entries of the pages they take, so carving those first would be wasted writes. The proofs still go through the carved heap (`Ready.cut`): the taken pages end up the same from either heap (`Pool.acquire_cut`, `NewRun.new_run_cut`).
   - The result of `acquire` and of a new run is the same state as before the change, plus that one header. This is why no statement or proof text in Top needed an edit.
   - `CarvePhases` is not used by the allocator. Marking and sweeping are covered by the existing recolour and graft arguments (`Recolour.ready_paint`, `Graft.ready_graft`).
   - `ReadyWitness`: `small_from_reserve`, `run_from_both` (one ordinary free page and one from the reserve), `run_takes_all`, each through the allocator's own call in every phase, on a heap of at least 4 pages.
   - `CarveWitness` and `ReadyWitness` are now in the root `Makefile`'s `ROOT_MODULES`. Nothing imports them, so `make verify` did not check `CarveWitness` before.
4. **Pulse code**, extraction, and a review of the snapshot diff. Done (see "Step 4 results").
5. **Build and tests:** integration runs in stw and incremental with `VERGC_CHECK_HEAP` 0 and 1, livegraph's minimum heap, and the full testsuite in both modes. Done (see "Step 5 results").
6. **Benchmark** against this baseline: same programs, old and new pages binaries interleaved. Done (see "Step 6 results").

#### Step 3 results (2026-12-27)
**Runs.** Seeds 0, 1 and 2, no retries, results forced, 2 jobs.

| Run | Seed 0 | Seed 1 | Seed 2 |
|---|---|---|---|
| Checkpoint 320f01a5, 205 modules | 205 pass, 50,409 goals | 205 pass, 50,409 goals | 204 pass, 50,240 goals |
| With the two lines: the two Top modules and their importers, 57 modules | 57 pass, 14,391 goals | 57 pass, 14,391 goals | 56 pass, 14,372 goals |

- The seed 2 failure in the first run was `Top.PagesMinor.live_in_use`. It passes with its line.
- The seed 2 failure in the second run is `GC.Impl.FFForward.forward_if_minor`. It predates Fix 3 (below).
- No module had zero goals.

**The two `#restart-solver` lines.** One is before `live_in_use` in `GC.Spec.Top.PagesMinor`, one before `names_19` in `GC.Spec.Top.PWNamesS`. The solver carries state from the earlier proofs of a module into the next one. After Fix 3 that made `live_in_use` fail at seed 2 and took `names_19` just over 75% at seed 0. The line starts the proof with a fresh solver. It changes no statement and no proof step. Limit used, of 40:

| Proof | Sources | Seed 0 | Seed 1 | Seed 2 |
|---|---|---|---|---|
| `live_in_use` | before Fix 3 (de463ae4) | not measured | not measured | 2.974 |
| | checkpoint | 3.451 | 7.105 | failed |
| | with the line | 2.888 | 7.617 | 6.563 |
| `names_19` | before Fix 3 (de463ae4) | 18.930 | 22.367 | 18.957 |
| | checkpoint | 30.051 (75.1%) | 22.154 | 21.740 |
| | with the line | 19.092 | 19.136 | 19.180 |

Hiding the reserve clause or the reserve's block size in `Pages.Map` was tried first. It did not fix `live_in_use`, and was undone.

**Proofs over 75% that predate Fix 3.** Before is de463ae4, after is step 3. The numbers are the same in both. Not edited.

| Proof | Limit | Seed | Before | After |
|---|---|---|---|---|
| `Promote.Loop.forward_one_keeps` | 30 | 0 | 26.632 (89%) | 26.632 (89%) |
| | | 1 | 22.744 (76%) | 22.744 (76%) |
| `Top.CodeFFDup.tbl_covers_d` | 20 | 1 | 17.769 (89%) | 17.769 (89%) |
| `Top.CodeFFDup.yrem_one` | 40 | 2 | 31.357 (78%) | 31.357 (78%) |
| `Top.T1Phys.rints_upto` | 20 | 2 | 17.914 (90%) | 17.914 (90%) |
| `Promote.Collect.infix_word` | 40 | 2 | 31.708 (79%) | 31.708 (79%) |

**One failure that predates Fix 3, left for a separate fix.** `GC.Impl.FFForward.forward_if_minor` (limit 30) fails at seed 2, at the call to `not_minor_if_wosize_bounds_fail` (line 367). It fails at the same goal on de463ae4, on the checkpoint, and with the two lines. At seeds 0 and 1 it uses 26%, both on de463ae4 and with the two lines. The file has not changed since de463ae4.

**Not checked until step 4** (all 13 checked there). 13 Pulse modules import the two Top modules, directly or not, and also need the Pulse page allocator, which step 4 changes:
- `GC.Impl.Pages.Top`
- `GC.Impl.Pages.TopMinor`
- `GC.Impl.Pages.TopMark`
- `GC.Impl.Pages.TopRt`
- `GC.Impl.Pages.TopRtExample`
- `GC.Impl.FFTop`
- `GC.Impl.FFGen`
- `GC.Impl.FFRt`
- `GC.Impl.FFRtExample`
- `GC.Gen.Impl.Extract`
- `GC.Impl.CodeEnd`
- `GC.Impl.CodeExample`
- `GC.Impl.CodePagesExample`

#### Step 4 results (2026-12-27)
**Runs.** Seeds 0, 1 and 2, no retries, results forced, 2 jobs. 36 modules: the changed Pulse modules, everything that imports them (the 13 above included), and five helper modules that had no cached result.

| Seed | Modules | Goals | Proofs at 70% or more of their limit |
|---|---|---|---|
| 0 | 36 pass | 10,859 | none |
| 1 | 36 pass | 10,859 | none |
| 2 | 36 pass | 10,859 | none |

- Two modules have zero goals, `GC.Impl.Pages` and `GC.Gen.Impl.Extract`. They only include or name other modules.
- `Pages.Vacuity` has 9 failed goals. They are its `expect_failure` tests.
- No admits or assumes. No edit to `GC.Spec.Top.*` or to Akhil's modules.
- `Pool.ready` failed at seed 1 in an earlier run: F* unfolded both heaps to show them equal. A ghost step, `Pool.heap_as`, now carries the equality from a lemma. It adds no C code. All three seeds were run again after it.

**Pulse changes**, all in `mark-and-sweep/impl/GC.Impl.Pages.*`:
- `State`: `reset_state` writes the reserve mark (`nfree = 1`) on every page. `is_reserve` tests it.
- `Init`: `put_reserve` writes the one reserve header. The loop over the pages is gone.
- `Pool`: `ready` writes the smaller reserve's header. `acquire` calls it. `Large` and `AllocTagged` call it before a new run.
- `Sweep`, `SweepInc`: at a reserve page the cursor goes to the end of the pages.
- `Vacuity`: the start state's witness cites the reserve lemma.

**Generated C.** Only `GC_Gen_Impl.c` changed, by 86 lines.

| Function | Change |
|---|---|
| `reset_state` | `pnfree` is 1 instead of 0 |
| `put_reserve` (new) | writes one blue header over all the pages, if there are any |
| `init` | the loop is gone; calls `put_reserve` and `reset_state`, then writes the tail header as before |
| `ready` (new) | when the last page taken is in the reserve and pages are left after it, writes the header of the smaller reserve |
| `acquire` | calls `ready` for 1 page before `pool_init` |
| `large_alloc_h` | calls `ready` for `k` pages before `new_run_h` |
| `sweep_unit` | at a reserve page, returns the number of pages instead of the next page |
| `in_heap`, `wr` | moved up, same text |
| `page_hdr_u64` | `init`'s copy is gone; `sweep_page`'s copy, `page_hdr_u640`, takes its name |

**C bridge.** `alloc_gen.c` needs no change. The words the sweep jumps over in the reserve still count in the `words_swept` statistic, as free pages did. Only the statistics print reads that number (`alloc_gen.c:569`); pacing does not. An incremental sweep slice is budgeted in steps, and the whole reserve is now one step.

#### Step 5 results (2026-12-28)
All with `VERGC_ALLOC=pages`, one heavy job at a time, under `caffeinate -i`, each part started on AC power with the load below 3.5. Old is the library built before Fix 3 (the 2026-12-25 baseline); new is the one built from the step 4 snapshot. Raw results: `~/Documents/bench-results/2026-12-28-fix3-step5`.

**Build.** Passes. Of the 57 object files in `libasmrun.a`, only `GC_Gen_Impl_hooked.n.o` differs from the old library.

**Integration tests.** All 8 runs pass: stw and incremental, with and without `VERGC_CHECK_HEAP=1`, bytecode and native.

**Full OCaml testsuite** (without `VERGC_CHECK_HEAP=1`). 0 new failures in both modes. Both summaries are identical to the 2026-12-25 run.

| Mode | Passed | Expected failures | New failures | Skipped | Time |
|---|---|---|---|---|---|
| stw | 2912 | 77 | 0 | 41 | 46 min |
| incremental | 2912 | 77 | 0 | 41 | 67 min |

**livegraph's minimum heap** (`1000000 4 4`, stw, one run each). Unchanged.

| Heap (words) | Old | New |
|---|---|---|
| 12,582,912 | out of memory | out of memory |
| 13,107,200 | out of memory | out of memory |
| 13,631,488 | passes | passes |

**Max RSS** (native, stw, 3 runs each, interleaved). Outputs are the same.

| Program | Heap | Old | New |
|---|---|---|---|
| nbodies | 256 MiB | 39.1 MiB | 7.1-7.2 MiB |
| fasta | 1 GiB | 157.9-158.0 MiB | 31.5 MiB |

**Incremental run time: not measured under controlled load.** The incremental testsuite took 67 min, against 52 min on 2026-12-25; stw took 46 min against 45. The load was checked only when each suite started, not while it ran, so these times do not show whether Fix 3 changed the speed. The cause of the extra time is not known; other load on the Mac is a guess. A quick check of old against new in incremental mode, not a benchmark:
- On five small programs (a one-line program, fasta, livegraph, count_change, quicksort), the numbers of cycles, mark slices and sweep slices and the words marked are the same.
- livegraph had one new run of 38 s where the others took about 6 s. In five more runs each, old took 5.88-6.04 s and new 5.88-5.97 s, with about 11.5 billion instructions in every run.

Step 6 measures the run times.

#### Step 6 results (2026-12-29)
Native, `VERGC_ALLOC=pages`, 5 runs per variant, interleaved, medians. Old is the 2026-12-25 baseline binaries (de463ae4); new is the same sources linked with this branch's runtime (snapshot 82a81d19). The OCaml instructions in each pair are the same. One timed run at a time, under `caffeinate -i`, on AC power. Load at each start: 2.23 to 3.43. All 160 runs passed, and old and new outputs are the same. Raw results: `~/Documents/bench-results/2026-12-29-fix3-step6`.

**stw**

| Program | Wall old (s) | Wall new (s) | Ratio | User CPU old (s) | User CPU new (s) | Ratio | Max RSS old (MiB) | Max RSS new (MiB) | Ratio |
|---|---|---|---|---|---|---|---|---|---|
| quicksort | 2.77 | 2.87 | 1.037 | 2.73 | 2.74 | 1.005 | 45.3 | 42.5 | 0.938 |
| wmicro | 1.13 | 1.09 | 0.968 | 1.05 | 1.01 | 0.955 | 45.4 | 42.6 | 0.938 |
| nbodies | 1.11 | 1.07 | 0.963 | 1.04 | 1.05 | 1.009 | 39.1 | 7.1 | 0.182 |
| fasta | 0.52 | 0.43 | 0.833 | 0.39 | 0.36 | 0.915 | 158.0 | 31.5 | 0.200 |
| count_change | 0.75 | 0.75 | 0.998 | 0.68 | 0.68 | 1.001 | 149.6 | 147.9 | 0.989 |
| livegraph | 6.86 | 7.22 | 1.053 | 6.55 | 6.74 | 1.029 | 140.8 | 140.3 | 0.997 |
| livemap | 4.64 | 4.60 | 0.991 | 4.48 | 4.48 | 1.001 | 171.5 | 167.5 | 0.976 |
| binarytrees | 10.44 | 10.33 | 0.989 | 10.18 | 10.06 | 0.989 | 482.5 | 476.4 | 0.987 |

**incremental**

| Program | Wall old (s) | Wall new (s) | Ratio | User CPU old (s) | User CPU new (s) | Ratio | Max RSS old (MiB) | Max RSS new (MiB) | Ratio |
|---|---|---|---|---|---|---|---|---|---|
| quicksort | 3.05 | 3.05 | 0.999 | 3.02 | 3.02 | 0.999 | 45.3 | 42.5 | 0.938 |
| wmicro | 1.26 | 1.26 | 1.003 | 1.23 | 1.24 | 1.004 | 45.4 | 42.6 | 0.937 |
| nbodies | 1.05 | 1.06 | 1.016 | 1.02 | 1.05 | 1.029 | 39.1 | 7.1 | 0.182 |
| fasta | 0.53 | 0.43 | 0.817 | 0.40 | 0.36 | 0.894 | 164.3 | 38.8 | 0.236 |
| count_change | 0.76 | 0.77 | 1.014 | 0.69 | 0.69 | 0.999 | 149.9 | 148.3 | 0.989 |
| livegraph | 5.44 | 5.39 | 0.990 | 5.32 | 5.29 | 0.994 | 129.7 | 127.7 | 0.984 |
| livemap | 4.71 | 4.82 | 1.023 | 4.61 | 4.69 | 1.018 | 180.9 | 178.2 | 0.985 |
| binarytrees | 11.48 | 11.39 | 0.992 | 11.24 | 11.13 | 0.990 | 485.4 | 479.6 | 0.988 |

**Memory.** Lower in every program in both modes. nbodies is 39.1 against 7.1 MiB in both. fasta is 158.0 against 31.5 MiB in stw and 164.3 against 38.8 in incremental. The others drop by 0.3% to 6%.

**Time.** fasta is 17-18% faster in wall time. Two programs were more than 3% slower in wall time in the 5 runs, both in stw:

| Program | Ratio | Load at start, old | Load at start, new | Instructions, new/old |
|---|---|---|---|---|
| quicksort | 1.037 | 2.60, 2.59, 2.59, 2.78, 3.20 | 2.55, 2.55, 2.94, 2.94, 3.20 | 1.000 |
| livegraph | 1.053 | 2.79, 2.86, 2.81, 2.92, 3.43 | 2.82, 2.67, 2.98, 2.83, 3.35 | 0.998 |

The old and new times overlapped (livegraph: 6.46-7.43 s old, 6.45-7.49 s new), so these two were run again, 15 runs per variant with the same rules (load 2.23 to 3.41; `recheck/` in the raw results). Neither slowdown repeated:

| Program | Wall old (s) | Wall new (s) | Ratio | User CPU ratio |
|---|---|---|---|---|
| quicksort | 2.69 | 2.68 | 0.997 | 0.995 |
| livegraph | 6.37 | 6.40 | 1.004 | 1.007 |

In incremental mode no program is more than 3% slower. The largest wall ratios are livemap (1.023) and nbodies (1.016; user CPU 1.029). These were not run again.

#### Proof rules
- No admits or assumes. rlimit at most 40, each proof under 75% of its limit.
- Seeds 0, 1 and 2, no retries, with `--force` and a non-zero goal count.
- No theorem's text is weakened. `pages_ok` itself does change: a free page may lie inside the reserve block.

#### Risks
- `pages_ok` and the page shape are used in about 30 of our spec modules. This is the main cost.
- Top proofs may fail even with unchanged text. Step 1 tests this early. This happened in step 3, to `live_in_use` at seed 2.
- Allocation gets one extra branch, plus at most one header write each time it takes pages from the reserve.
