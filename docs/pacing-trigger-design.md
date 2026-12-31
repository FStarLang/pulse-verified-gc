# Verified stop-the-world trigger: design

**Goal.** Prove `trigger_rule` (`GC.Spec.Pacing.Steady`) for the bridge
instead of assuming it, by moving the pacing decision out of `alloc_gen.c`
into Pulse.

**Scope.**  Stop-the-world with `VERGC_FF=1` or pages mode only.  The default
mode shares the C code and will call the same four functions, but no result is
claimed for it (§5 says why).

Status, 2026-12-30: step T1 is done.  `GC.Spec.Pacing.Trigger`, `Bridge` and
`BridgeWitness` prove §3's lemma, with `calls_ok` as hypothesis.  No Pulse and
no C yet: the Pulse signatures of §1 have only passed a `--lax` check.  Line
numbers are `alloc_gen.c` at `bbc5eac0`.

**Decided 2026-12-30**

| Question | Decision |
|---|---|
| Scope | `VERGC_FF=1` and pages only |
| A block whose allocation ran a collection | never pending (§4) |
| `Gc.set` changes `o` | no forced collection; the guarantee restarts (§3) |
| Room check | stays in C (§4) |
| Who writes the mark counter contract | open; the alternative is in §5.2 |

New modules, all under `mark-and-sweep/`:

| Module | Holds |
|---|---|
| `spec/GC.Spec.Pacing.Trigger.fst` | the state and the four transitions, on `nat` |
| `impl/GC.Impl.Pacing.fst(i)` | the four Pulse functions |
| `spec/GC.Spec.Pacing.Bridge.fst` | the lemma on runs |

## 1. State and functions

```fstar
type pst = {                       (* T.pst; the Pulse record has U64.t fields *)
  live: nat;     (* words the last collection marked *)
  since: nat;    (* words promoted or allocated directly since *)
  pending: nat;  (* direct words since the last test *)
  freed: nat;    (* words the last collection freed *)
  due: bool;     (* a test fired: collect at the next chance *)
  skip: nat;     (* the block whose allocation ran the last collection *)
  tested: bool;  (* the current direct allocation was tested *)
  fresh: bool }  (* a collection has just ended *)

let used s = s.live + s.since
let pst_ok n s = n <= w_max /\ used s <= n /\ s.live + s.freed <= n /\
                 s.pending <= s.since /\ s.skip <= s.since
```

The last three fields are additions to the five asked for.  `skip` is the
theorem's `runner`: without it the exact test would fire before today's float
test after a large block.  `tested` and `fresh` replace the C local `sliced`,
so C passes no flags.

The transitions (`quiet` is §2's test):

```fstar
let after_minor_s o s p advice =
  { s with since = s.since + p; pending = 0; fresh = false;
           due = s.due || advice || not (quiet o s p) }

let before_direct_s o ny s w =                       (* Go | Tested | Collect *)
  let s0 = { s with tested = false; fresh = false } in
  if s.due then (Collect, s0)
  else if s.pending + w < ny then (Go, s0)
  else ((if quiet o s w then Tested else Collect), { s0 with pending = 0; tested = true })

let after_direct_s s w =
  { s with since = s.since + w; skip = (if s.fresh then w else s.skip);
           pending = (if s.tested || s.fresh then s.pending else s.pending + w);
           tested = false; fresh = false }

let after_full_s s own marked =
  let before = used s + own in
  { live = marked; freed = (if before > marked then before - marked else 0);
    since = 0; pending = 0; skip = 0; due = false; tested = false; fresh = true }
```

The Pulse functions refine them exactly.  `paces r n s` is
`exists* v. R.pts_to r v ** pure (view v == s /\ pst_ok n s)`, and `o_ok o` is
`1 <= o <= 2^31`.  `n` and `s` are erased.

```pulse
fn after_minor (r: R.ref pace_state) (o promoted: U64.t) (advice: bool)
  requires paces r n s ** pure (o_ok o /\ used s + v promoted <= n)
  ensures  paces r n (after_minor_s (v o) s (v promoted) advice)

fn before_direct (r: R.ref pace_state) (o ny words: U64.t)
  requires paces r n s ** pure (o_ok o /\ v words <= w_max)
  returns  d: U8.t                          // 0 Go, 1 Tested, 2 Collect
  ensures  paces r n (snd (before_direct_s (v o) (v ny) s (v words))) **
           pure (decision_of d == fst (before_direct_s (v o) (v ny) s (v words)))

fn after_direct (r: R.ref pace_state) (words: U64.t)
  requires paces r n s ** pure (used s + v words <= n)
  ensures  paces r n (after_direct_s s (v words))

fn after_full (r: R.ref pace_state) (own marked: U64.t)
  requires paces r n s ** pure (used s + v own <= n /\ v marked <= n)
  ensures  paces r n (after_full_s s (v own) (v marked))
```

`own` is what the collection's own minor collection promoted.  The state is
updated even when `before_direct` answers `Collect`; `after_full` then
overwrites it.

## 2. The integer test

```fstar
let quiet o s w =
  375 * (100 + o) * (s.since + w)
    <= 375 * (100 + o) * s.skip + o * (100 + o) * s.live
       + 150 * o * (s.live + s.since + w + s.freed)
```

This is `A.not_fired o skip live (live + since + w + freed) (since + w)`
word for word, so no arithmetic lemma links the two.

**Range.**  Use `FStar.UInt128` (`mul_wide`, `add`, `lte`), unchecked at run
time because the bounds are proved.

| Quantity | Bound | From |
|---|---|---|
| a word count | `n <= 2^54` | `heap_size < 2^57` bytes |
| `since + w`, and `live + since + w + freed` | `< 2^56` | `pst_ok`, `w <= 2^54` |
| `o` | `<= 2^31` | C clamps `caml_percent_free`, and reads 0 as 1 |
| `o * (100 + o)` | `< 2^63`, fits `mul_wide` | |
| largest product, and the whole sum | `< 2^118`, `< 2^119` | |

The snapshot already ships `fstar_uint128_gcc64.h`, which uses the native
`unsigned __int128`.  Nothing in the snapshot uses it yet, so the first
extraction has to confirm that it links.

**The float test is advice.**  It can only make a collection come earlier,
which `trigger_rule` always allows.
- After a minor collection it is the argument `advice`, an arbitrary `bool` in
  the proof.
- At a direct allocation it needs no argument.  On `Tested`, C runs the float
  test and may collect anyway.

On paper the float test always fires first: `docs/pacing-theorem-draft.md`
§5.4 derives `not_fired` from "the float test has not fired".  So the exact
test should only catch rounding and mistakes in the C.  A small Python model
agrees: over 537,747 tests on random runs, the exact test never fired alone.

## 3. The lemma

In `GC.Spec.Pacing.Bridge`.  `choices` are what the event list does not show:

```fstar
type choices = {
  own:    nat -> bool;   (* this EMinor belongs to a full collection *)
  ran:    nat -> bool;   (* this EAlloc ran the collection just before it *)
  advice: nat -> bool;   (* the float test's answer *)
  pf:     nat -> nat;    (* the clamped o that the call at this event reads *)
  marked: nat -> nat }   (* the mark counter when the cycle ends *)
```

`bridge_at c n ny es ch i` folds the four transitions over the first `i`
events, with `alloc_at` as the word counts and `ch.pf` as `o`.  `calls_ok` says that the calls
were made in order and obeyed:

| Event | `calls_ok` asks |
|---|---|
| `EMinor`, own | `own_minor es i` |
| `EMinor`, not own | the state is not `due` |
| `EAlloc sz`, `ran` | the event before is `EEnd` |
| `EAlloc sz`, not `ran` | `before_direct_s` at `sz + 1` is not `Collect` |
| `EEnd` of cycle `s..i` | `marked i <= live_words (at c n ny es s)` |

```fstar
val bridge_trigger (c: comps) (n ny: nat) (es: list event) (s0 o: nat) (ch: choices)
  : Lemma (requires stw_pre c n ny es /\ n <= T.w_max /\ calls_ok c n ny es ch /\
                    (forall (k: nat). s0 <= k ==> ch.pf k == o))
          (ensures trigger_rule c n ny es s0 o)
```

If `o` never changes, take `s0 = 0`.  A corollary feeds the result to
`steady_bound_local`, which does not need `room_rule`.

**When `o` changes.**  `Gc.set` does not force a collection.  **The guarantee
stops at the change and restarts after the next full cycle with the new `o`**:
`s0` is the first `EStart` after the change.
- *The trigger rule* then holds with no further condition.  It speaks only of
  points after a cycle that started at or after `s0`, and `after_full` clears
  everything decided under the old `o`.
- *The bound* has one more condition, already in `steady_bound_local`: the
  words freed by the cycle at `s0` are `within` the bound for the new `o`.
  That garbage built up under the old `o`, so after a large decrease this can
  fail.  Then `s0` must be a later cycle.  By `solve_for_a` (Arith), each cycle
  carries over at most `2o / (500 + 3o)` of what the one before freed, less
  than 2/3, so the excess dies out.  That last step is on paper only.
- Between the change and the end of that cycle, nothing is claimed.

**Invariant** at point `i`, with `s1..j1` the last cycle, and `s1 >= s0` for
the last item:
- `live <= live_words(s1)` and `live + freed <= used_words(s1)`;
- `since == alloc_words (j1+1) i`, and `skip <= runner j1`;
- some `t` has `quiet_since ... t`, with `direct_words t i <= pending`, and
  `promotions t i` is 0, or at most 1 if `due`.

The collection's own minor collection is then the second promotion that
`quiet_since` allows.  `t` moves to `i + 1` at each test that does not fire,
and to `j1 + 2` after a runner.

**The mark counter only needs `<=`.**  A counter that is too low only makes
the trigger fire earlier.  One that is too high breaks the lemma.

**Reused:** `cycle_used`, `between`, `direct_alloc` (Balance); `alloc_append`,
`quiet_since`, `own_minor` (Steady); `not_fired` (Arith); `minor_alloc`
(Nursery).

**New, small:**
- `not_fired` is monotone in `live` and `u`, and survives lowering `a` and `u`
  together, for an allocation that was tested and then failed;
- a direct allocation that succeeds brings in **exactly** `sz + 1` words.
  `direct_alloc` has only `<=`; clause (2) of Top (`alloc_step`) has the size.

**Checked by simulation, not proved.**  The Python model ran the four
functions on 2,955 random runs (180,571 collections, live data changing in
half of them, failed allocations, low mark counters) and looked for `t` at
every point.  No violation.  Dropping `runner`, or letting the counter exceed
live words, gives violations at once.  That was for the earlier statement,
with one `o` for the whole run.

**Vacuity.**  `GC.Spec.Pacing.BridgeWitness`: a run of 19 events on the toy
collector, with concrete `choices`, checked by normalisation.  Three tests do
not fire and one does; `o` changes once, before `s0`.  Step 3's toy run
(`GC.Spec.Pacing.Witness`) cannot serve: it meets `trigger_rule`, but these
functions would have asked for a collection at its first event, where `live`
is 0, and at its event 16.

## 4. Changes in `alloc_gen.c`

| Where | Now | After |
|---|---|---|
| 255, 1104, 1106-1108 | five `stw_*` statics | one `pace_state *pace`, zeroed in `ensure_heap` |
| 1105, 1110-1126 | `stw_p`, `stw_slice` | `stw_advice(words, extra)`: the same float sum, reading `pace`, writing only `stw_p` and `model_heap` |
| 2705-2708 | `stw_due`, `stw_live + stw_since` | read `pace`; the room check stays in C |
| 2738-2739 | `stw_slice(promoted)`, `stw_since +=` | `adv = stw_advice(...)`, then **`after_minor(pace, o, promoted, adv)`** |
| 3050-3057 | `before`, `freed`, and the resets | **`after_full(pace, promoted_full, marked)`**; C resets `stw_p` and the extra resources |
| 3271-3283 | `sliced`, `stw_due`, the nursery test, `stw_slice` | **`before_direct(pace, o, ny, words)`**: `Collect` runs the paced collection; else the room check; else on `Tested`, `stw_advice` |
| 3309-3310 | `stw_since +=`, `stw_pending +=` | **`after_direct(pace, words)`** |
| 3353-3355 | `stw_due = 0`, a minor collection, `stw_due = 0` | stop-the-world: only `do_full_gc`, which runs its own minor collection |
| 2178, 3076 | `stw_since`, `stw_live` | read `pace` |

- `stw_advice` needs the pending words from **before** the verified call, which
  zeroes them.  C reads them first.
- `ny` is `minor_heap_size_u64 / 8`, as at 3278.
- About 45 lines of code go, plus their comments.  About 15 lines of
  `stw_advice` stay.  `model_heap_fit` and `slice_p` stay in any case: the
  incremental mode uses them.
- `generational/Makefile` gains `GC.Impl.Pacing` in `CUSTARD_ENTRY_MODS` and
  the bundle, and `GC.Gen.Impl.Extract` names it.

**Behaviour changes**
1. **Accepted.**  A block whose allocation ran a collection is never pending.
   Today that holds only if the block's own test fired (`sliced`).  After a
   collection run for `stw_due`, for room, or for a failed allocation, the
   block is pending, so the next test can come slightly later than now.
2. `Gc.full_major` runs one minor collection inside the full one, not one
   before it.
3. If the exact test and the room check both ask for a collection, it is
   counted as paced, not as room.

**The room check stays in C.**  It reads `live` and `since` from `pace` and is
not verified.  It can only make a collection come earlier, which
`trigger_rule` allows.

## 5. What stays trusted, and the live count

### 5.1 Trusted

| Trusted | Detail |
|---|---|
| Call order | `calls_ok`: the four calls at the places of §4, and their answers obeyed.  In particular no direct allocation runs while `in_full_gc` is set, since the test is skipped there (3272) |
| Promoted words | `promoted_words` equals the model's `alloc_at` of that `EMinor`.  **Exactly**: too low breaks the test, too high breaks the next `freed` |
| Direct words | `wosize + 1`, exactly, and only for allocations that succeed |
| Nursery size | `ny` is the run's nursery and never changes |
| `o` passed | each call gets the current `caml_percent_free`.  It may change (§3) |
| `o` clamped | the theorem speaks of the clamped value, `1 <= o <= 2^31` |
| Mark counter | `marked <= live_words` at the cycle's start, until §5.3 is proved |

### 5.2 Alternative: words in use after the collection

**Can the bridge get this number from verified code today?  No, in both
modes.**  The idea itself is sound: `cycle_used` (`Balance.fst:206`) gives
`used_words` at `j + 1` = `live_words` at `s`.  But nothing computes
`used_words`.  Paths are under `mark-and-sweep/impl/`.

| | `VERGC_FF=1` | Pages |
|---|---|---|
| Allocator state | `phase_state`: kind, cursor, two sweep caches (`GC.Impl.Allocator.fsti:41-45`).  No count | per page, the number of free **slots** (`GC.Impl.Pages.State.fst:75`).  No words |
| Sweep returns | cursor, tail, fragment, list head (`GC.Impl.FusedSweepCoalesce.fst:277`) | per page, the list head and the number of free slots (`GC.Impl.Pages.SweepPage.fst:170, 174`); for a run, nothing (`GC.Impl.Pages.SweepRun.fst:661`) |
| `full_rt` returns | a `bool` (`GC.Impl.FFRt.fst:700`) | a `bool` (`GC.Impl.Pages.TopRt.fst:656`) |

**Deriving it from what exists gives a number that is too high**, the unsafe
direction:
- First-fit, heap minus the free list: free blocks of size 0 are not on the
  list (`FusedSweepCoalesce.fst:149, 157-163`), so each counts as one used word.
- Pages, used slots times slot size: a 9-word block in a 10-word slot leaves a
  one-word blue filler (`fill_at`, `GC.Impl.Pages.Pool.fst:451`), which counts as
  used.  A run's record has only its length in pages.
- `pages_measure_space` in the bridge is C, and counts whole pages.

**What the lemma would need instead.**  Only the `EEnd` row of `calls_ok`
changes, with `usedw` in place of `marked`:

```fstar
usedw i <= used_words (at c n ny es (i + 1))      (* i is the EEnd *)
```

`cycle_used` turns this into today's row, so the rest of the proof is the same.

**What would have to be written**, one of:
1. *A counter in the sweeps*: add `wosize + 1` where a block is kept.  That is
   three branches: `FusedSweepCoalesce.fst:111` (Akhil's), `SweepPage.fst:142`
   and `SweepRun.fst:483`.  Each needs a new loop invariant, and the count has
   to pass through every wrapper up to `full_rt`.
2. *A separate walk after `full_rt`*, adding up the blocks that are not blue.
   It changes no existing module, but reads every block header again at each
   collection.  Its cost is not measured.

**Recommendation: keep the mark counter.**  It is already computed, one module
serves both modes, and it costs nothing at run time.  The used count has a
simpler contract, about the final heap only, but needs new code in both sweeps,
one of them also Akhil's.

### 5.3 The mark counter contract

`GC.Gen.Impl.MarkSlice` says of `mw` "nothing is claimed of it" (fsti:24-26).
Needed:

1. `black_words g`: the sum of `wosize + 1` over the black objects of `g`.
2. `mark_slice` ensures
   `v m2 - v m == black_words s2 - black_words s`, given that this does not
   overflow.  The code already does it: three `add_mod` lines, each next to a
   `blacken` (`MarkSlice.fst:259, 321, 340`).
3. The start of a cycle ensures `mw == 0`, and no object is black.  First-fit
   calls Akhil's `start_cycle` (`GC.Impl.FFGen.fst:1346`); pages has its own
   (`GC.Impl.Pages.TopMark.fst:1376`).
4. The sweep leaves `mw` alone.
5. Both `full_rt` expose `mw`, now hidden in `mark_state` (first-fit) and
   `mstate` (pages): at the end it is `black_words` at the end of marking.

**No reachability proof is needed from Akhil.**  Top's run invariant already
has it: while sweeping, a black block in use is live (`r_col`, `col_sweep` in
`GC.Spec.Top.RInv`), and `rinv_at` (`GC.Spec.Top.Point.fst:71`) gives the
invariant at every point.  Stop-the-world allocates nothing during the cycle,
so live means reachable at its start.  With 5 this gives `marked <= live_words`.

So only item 2 must be in Akhil's `MarkSlice`, and item 3 in Akhil's `start_cycle`.
The rest is in our wrappers and spec.

**Why the default mode is out of scope.**  Read from the code, not tested: with
akhil's minor collection (`VERGC_MINOR` unset),
`collect_minor_roots_and_refs` (1439) adds the target of every remembered slot
as a root, and `full_gc` darkens that whole array.  A slot in a **dead** major
block then keeps its target marked, and everything the target reaches.  So
`marked` can exceed `live_words`, by an amount the nursery does not bound.  The
used count of §5.2 would include the same blocks.  `VERGC_FF=1` and pages mode
darken only the real roots (`ff_major_roots`, `pages_major_roots`).

## 6. Size

Estimates, in lines.

| Piece | Lines |
|---|---|
| `GC.Spec.Pacing.Trigger` | 120 |
| `GC.Impl.Pacing` (fst and fsti), mostly 128-bit range facts | 220 |
| `GC.Spec.Pacing.Bridge`: definitions 80, invariant and steps 300, corollary 20 | 400 |
| Witness | 120-150 |
| Mark counter contract (§5.3), partly in Akhil's modules | 150-250 |
| `alloc_gen.c` | about -45, +40 of code |
| Makefile, Extract, snapshot | 10, plus generated C |

Order: Trigger and Impl; then Bridge and witness; then the C change with tests
and a benchmark; then the mark contract.  Until the last, `marked <=
live_words` is a hypothesis.

## 7. Open question

Who writes items 2 and 3 of the mark counter contract (§5.3), Akhil or us?
The alternative of §5.2 is possible but does not avoid Akhil's modules, unless
we accept a second walk of the heap at each collection.

## 8. Against steps 1 and 2

Nothing in the proofs is wrong for this use.  Differences:

- **`runner` is wider than its comment.**  `Steady` says the runner's words
  are "in no P".  In today's C that is true only if the block's own test
  fired.  The bound still holds.
- **`steady_bound` needs `room_rule`**, which this work does not prove.  Use
  `steady_bound_local`.
- **`F` differs in kind.**  `quiet_since` uses the words really freed; the
  code computes `before - marked`.  They agree when the counts are exact, and
  `marked` too low is still safe.
- **`direct_alloc` is `<=`**; the lemma needs equality (§3).
- **Strictness.**  The C fires on `>=`; `not_fired` is `<=`.  The exact test
  allows equality, as the theorem does.
