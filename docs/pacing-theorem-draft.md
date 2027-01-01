# Pacing theorem: first informal draft

**Goal.** In steady state, with live data at most `L` words, the major heap
stays within about `L·(1 + o/100)` words, `o = space_overhead`.

Status: informal.  Nothing here is proved in F*.  Written 2026-12-24.
Updated 2026-12-30: §2.3, A4, §5.4 and question 6 corrected.  The
stop-the-world statement is in `docs/pacing-steady-stw.fst` (not in the
build).  `AG` lines in §2.3 and §5.4 are at `3e8c2c40`; the others are still
at `43f7094d`.

**Sources read**
- `main`: `origin/main` at `43f7094d`.
- `#68`: `origin/akhil/pacing-reuse` at `89f276cf` (the PR's head; open, not
  merged), and the PR's description on GitHub.
- `4.14`: stock `runtime/major_gc.c`, `runtime/minor_gc.c`, `runtime/caml/config.h`.

**Who says what.**  Each claim carries one of these marks:

| Mark | Meaning |
|---|---|
| **[Akhil]** | notes or code by Akhil in #68's tree (a few lines he wrote before the PR) |
| **[#61]** | text or code by sheera (PR #61, `d36f8097`), kept by #68 |
| **[4.14]** | stock OCaml 4.14's code or comments |
| **[main]** | the code on `origin/main` |
| **[Top]** | `GC.Spec.Top.*` on `origin/main` |
| **[derived]** | arithmetic done for this draft from the marked sources; not in any note, not machine-checked |
| **[guess]** | a guess |

**File names.**  `INT` is
`generational/ocaml-integration/verified_gc/OCAML_INTEGRATION.md`, `AG` is
`generational/ocaml-integration/verified_gc/alloc_gen.c`, `PATCH` is
`generational/ocaml-integration/patches/runtime_gen.patch`, `Run` / `Iface` /
`Heap` / `StwBuild` are `mark-and-sweep/spec/GC.Spec.Top.*.fst`.

**Notation.**  `x = o/100`.  `H` is the heap size the pacing formulas read.
All sizes are in words, headers included.

---

## 1. Akhil's pacing notes in #68

**There is no steady-state heap bound in #68.**  The notes give the rate of
collection work per allocated word, and an estimate of the words in use.  The
bound has to be derived from these (§5).

### 1.1 How long a cycle takes

Length is measured in words allocated, not in time.

| Formula | Where | Mark |
|---|---|---|
| Each allocated word buys `750/(2o)` words of marking | #68 `INT:1061-1064`, `AG:760-763`; commit `6c904ca9` | [Akhil] |
| Each allocated word buys `5(100+o)/(2o)` words of sweeping | same | [Akhil] |
| The model's size cancels, so the rates depend on `o` only | same | [Akhil] |
| A cycle marks for the first `0.4·L/MW` of `P`, sweeps for the next `0.6`, and ends after about that share of `G` words is allocated | #68 `INT:986-988` | [#61] |
| On a heap with much free space the sweep ends before `P` sums to 0.6, because a large free block costs one step | #68 `INT:1064-1068` | [Akhil], reusing [#61] |

At `o = 120` the rates are 3.125 words marked and 4.58 words swept per
allocated word [derived].

### 1.2 How much heap a cycle uses

| Statement | Where | Mark |
|---|---|---|
| Words in use at a cycle's end ≤ words it marked + words allocated during it | #68 `INT:1049-1053`, `AG:608-616`, `AG:824` | [Akhil] |
| Words in use now ≤ that + words allocated since | #68 `INT:1052-1053`, `AG:626-628` | [Akhil] |
| Words in use peak when marking ends, since nothing is freed before the sweep | #68 `INT:1053-1055`, `AG:796-799` | [#61] for the use in the model |
| 4.14's heap is modelled by `model_heap`: it starts at 4.14's initial size, grows by 4.14's steps when the words in use exceed it, never shrinks | #68 `INT:994-1002`, `AG:635-683` | [#61] |

The third row holds only if the sweep frees at least as fast as the program
allocates.  §5.3 returns to this.

### 1.3 What the notes assume

- `FM` is 4.14's alone, on the model heap.  #68 drops the cap at our heap's
  measured free space (commit `6c904ca9`; `INT:1061-1064`).  [Akhil]
- When our fixed heap runs short, "finish the cycle, then a full collection"
  stands in for 4.14's heap growth (`INT:1071-1072`, `AG:765-767`).  [Akhil]
- Cycles run back to back: the end of the sweep requests a minor collection,
  which starts the next cycle (`AG:828-831`, commit `aa830374`).  [Akhil]
- Allocation while idle is paid for by the next cycle's first slices
  (commit `aa830374`).  [Akhil]
- Both collectors lose what is left of a slice's budget at a phase change
  (`INT:1091-1094`).  [Akhil]
- A sweep slice goes at most one block over its budget (`INT:1057-1061`).
  [Akhil]

"Steady state" and "constant allocation rate" are not Akhil's words.  They
are 4.14's (`major_gc.c:948-952`): under them, 4.14 divides `FM` into 2/3
garbage and 1/3 free list, and says `G = 2·FM/3` is what a cycle allocates.

---

## 2. The pacing rules the runtime uses now

`origin/main` does not have #68's incremental pacing.  It has only #68's
stop-the-world room check (`8ac037ce`).

### 2.1 Shared formulas (both modes)

| Quantity | Formula | `main` | Stock 4.14 |
|---|---|---|---|
| `o` | `caml_percent_free`, default 120; 0 is read as 1 | `AG:1036-1038` | `config.h:239` |
| `FM` | `H·o/(100+o)` | `AG:1041-1045` | `major_gc.c:945-946` |
| `MW` | `H·100/(100+o)` | `AG:1048-1051` | `major_gc.c:968` |
| `SW` | `H` | `AG:1203` | `major_gc.c:971` |
| `P` | `1.5·allocated/FM`, at least the shares of the extra resources | `AG:1074-1086` | `major_gc.c:1003-1012` |
| `H` | `model_heap`; grows to fit the words in use; capped at our heap's size; never shrinks | `AG:1054-1066` | `stat_heap_wsz` |

### 2.2 Incremental mode on `main`

| Rule | `main` |
|---|---|
| `FM` is also capped by what our heap had free when the cycle started (at least 1/64 of the heap) | `AG:1181-1184`, `1192-1197` |
| Mark slice `P·MW/0.4` words; sweep slice `P·H/0.6` words | `AG:1200-1207` |
| `P ≤ 0.3` per slice, the rest is a backlog; smoothed over the window (default 1) | `AG:1274-1288` |
| One slice after each minor collection | `AG:2734-2739` |
| A slice also runs once a nursery's worth of words is allocated directly | `AG:3178-3180` |
| A cycle starts at the first minor collection that finds the collector idle | `AG:2734-2736` |
| A cycle also starts at a direct allocation when idle, after a nursery's worth of words, or at half our heap | `AG:3170-3177` |
| Words allocated while idle are **not** paid for | `AG:2633-2636` |
| Failed allocation: finish the cycle, then a full collection, then `Out_of_memory` | `AG:3184-3198` |
| Before a promotion that may not fit, finish the cycle | `AG:1353-1367` (first-fit), `2690-2699` (pages) |

First-fit and `VERGC_FF=1` count sweep budget in words.  Pages mode converts
it to `budget/page + 1` steps (`AG:2481`), and a step skips free pages
(`GC.Spec.Top.PagesSweep.fst:85-88`).

### 2.3 Stop-the-world mode on `main`

| Rule | `main` |
|---|---|
| Sum `P` at each minor collection, and at a direct allocation once a nursery's worth of direct words is pending; the trigger fires when the sum reaches `0.4·Llast/MW + 0.6·min(U,H)/H` | `AG:1113-1126`, `2738`, `3278-3280` |
| `Llast` is what the last collection marked.  `U = Llast + allocated since + F·(1 − s)`: `F` is what the last collection freed, `s` the share 4.14's sweep would have done | `AG:1114-1125`, `3048-3057` |
| Fired by a **minor collection**: the collection runs at the next minor collection or direct allocation | `AG:2733-2738`, `2705-2708`, `3273-3274` |
| Fired by a **direct allocation**: the collection runs **at once**, before the block is allocated | `AG:3278-3280` |
| That block is then in no `P`: the collection resets the sum, and the block is not made pending | `AG:3055-3056`, `3309-3310` |
| Room check at a minor collection: collect unless **two promotions** fit (this one and a whole nursery) | `AG:2703-2710` [Akhil] |
| Room check at a direct allocation: collect unless **the block and one nursery** fit | `AG:3275-3277` [Akhil] |
| No 0.3 cap and no backlog | `AG:1113-1126` |

### 2.4 What #68 would change (incremental only)

- 4.14's own `caml_major_collection_slice` computes the slice
  (#68 `PATCH:551-680`).
- The free-space cap on `FM` is gone.
- A slice when the nursery is half full, a minor collection when it is full.
- Idle allocation is paid for.

`main`'s pages mode calls the `paced_slice` that #68 removes, so #68 needs
merging work there.  A trial three-way merge shows 8 conflict hunks.

---

## 3. What `GC.Spec.Top` gives, and what is missing

### 3.1 Available

| Needed for the theorem | In Top | Where |
|---|---|---|
| Cycle from `EStart` at `s` to `EEnd` at `j` | `is_cycle` | `Run:404-406` |
| Phases | `Idle`, `Marking`, `Sweeping p`; `enabled` fixes the order | `Run:159-168` |
| Allocation events | `EAlloc` (direct), `EMinor` (promotion) | `Run:61-72` |
| Snapshot and words allocated in a cycle, as sets | ghost `snap`, `allocd`, both reset at `EStart` | `Run:55-56`, `142-144` |
| Survivors of a cycle are exactly `snap ∪ allocd` | clause (3b) | `Run:428` |
| Set freed by a cycle = what a stop-the-world collection at its start frees | clause (4) | `Run:430`, `413-414` |
| Garbage made in cycle `k` is gone by the end of cycle `k+1` | clause (3c), `concl_two_cycles` | `Run:434-437` |
| Only `ESweep` frees; only `EAlloc` and `EMinor` use up free words | clause (5) | `Run:387-390` |
| Every word is kept, pending or free, exactly one | `partition` | `Run:309-313` |
| Words freed by one sweep step, as a number | `freed_words = sum … swept_words` | `Iface:272-274`, `301` |
| A sweep step's region is non-empty and never swept again | `sweep_step_post` | `Iface:285-288` |
| Mark moves, one per field scanned | `move`, `ESlice mvs` | `Iface:356-359`, `Run:145-147` |
| Sums and counts over `[0,n)` | `sum`, `cnt` | `Heap:265`, `StwBuild:87` |

**On "C_two".**  I found no definition of that name on `origin/main`, #68 or
any other remote branch.  I take it to mean clause (3c),
`concl_two_cycles` [guess].  The bound in §5 uses (3b), which is stronger
for this purpose; (3c) is not needed.

### 3.2 Missing

| Missing | Why it is needed |
|---|---|
| **Words in use as a number**, `U(i)` | Top has the set `in_use_c`, not its size |
| **Words allocated between two events**, `A(i,j)` | `allocd` is a set, not a count |
| **Live words**, the size of `snap` | `L` bounds it |
| **Mark work of a slice, in words** | `ESlice` has a move list but no cost |
| **"Marking costs at most the snapshot's words"** | `mark_dec` and `mm` only prove termination: `mm` is a lexicographic encoding, not a linear count (`StwBuild:116`) |
| **Sweep work of a step, in words** | `step_result.units` exists, but `sweep_step_post` says nothing about it (`Iface:231`, `282-302`) |
| **A pacing hypothesis on runs** | `run_ok` allows any order of events, so a run may allocate forever in a cycle.  Policy is listed as outside the proof (`docs/theorems-summary.md:905-907`) |
| **Fragmentation** | `NoRoom` depends on `room`; no bound relates it to the number of free words |

A clock is not needed [derived].  The rates in §1.1 are per allocated word, so
the time between allocations drops out.  What replaces "constant allocation
rate" is a bound on the words allocated between two slices (A4 below).

---

## 4. Definitions

All are new.  They are stated for a run `es` of `GC.Spec.Top.Run`.

```
words(S, i)   =  Σ over blocks o ∈ S of (wz o + 1), read in the heap at event i
U(i)          =  words(in_use_c at i, i)                 words in use
A(i, j)       =  words allocated by EAlloc and EMinor in events i .. j−1
Live(i)       =  words(reachable at i, i)                live words
Mwork(i, j)   =  number of MGrey and MBlack moves in events i .. j−1
Swork(i, j)   =  words of all blocks, free or not, swept in events i .. j−1,
                 a block that overruns its slice's budget counting only up to the budget
S_k           =  Swork of the whole of cycle k           the swept extent
B             =  the most words allocated between two consecutive slices
ρm = 375/o    =  750/(2o)        words marked per allocated word    [Akhil]
ρs = 5(100+o)/(2o)               words swept per allocated word     [Akhil]
```

**Paced run**, `paced es`, the new hypothesis:

```
while marking since event i:   Mwork(i, j) ≥ ρm · A(i, j) − e     unless marking has ended
while sweeping since event i:  Swork(i, j) ≥ ρs · A(i, j) − e     unless the sweep has ended
between EEnd and the next EStart:  A ≤ e
```

`e` collects the rounding: allocation since the last slice, budget lost at a
phase change, the idle stretch.  I expect `e` to be a small multiple of `B`,
scaled by the rates [guess], plus the work carried past the 0.3 cap (A4).
It is not computed here.

`Mwork` follows the budget's units: a word per field scanned (`MGrey`) and a
header per object popped (#68 `INT:1057-1060`).  I charge the header at
`MBlack`, because a no-scan object has no `MBegin`.  `Swork` caps an oversized
block because a large free block costs one step, whatever its size.

---

## 5. The statement

### 5.1 Theorem (informal)

> Let `es` be a legal run of a correct collector (`components_ok`, `run_ok`)
> that meets assumptions A1-A8.  Then at every event `i`
>
> `U(i)  ≤  L·(1 + (14/15)·x)  +  c·B + 3·Q`,  with `x = o/100`, `Q` as in A4
>
> for a constant `c` that depends only on `o`.  So `U(i) ≤ L·(1 + o/100)`
> as soon as `c·B + 3·Q ≤ x·L/15`.

The factor 14/15 and the condition are [derived].  At `o = 120` the bound is
`2.12·L + c·B`, against the goal's `2.2·L`.  The room left for `c·B` is
`0.08·L`.

"Heap" here means **words in use**.  It is not the size of our heap, which is
fixed, nor `model_heap`, which never shrinks.

### 5.2 Assumptions

| | Assumption | Source |
|---|---|---|
| A1 | Live data is at most `L` words at every cycle start. | goal; 4.14's "steady state" [4.14] |
| A2 | The run is paced (§4): each allocated word buys `ρm` words of marking or `ρs` of sweeping, up to `e`. | rates [Akhil] |
| A3 | Cycles run back to back, up to `e`. | [Akhil] `aa830374`; [main] `AG:2734-2736` |
| A4 | At most `B` words are allocated between two slices, and the work carried past the 0.3 cap on `P` is at most `Q` words of allocation (below). | cap [4.14], `AG:1274-1276`; `Q` is [derived] |
| A5 | Each object is scanned at most once per cycle: no rescans after a mark-stack overflow. | [derived]; rescans exist (`AG:1247-1248`) |
| A6 | The swept extent `S_k` is at most `L·(1+x)` words, free blocks included as §4 counts them. | [derived]; 4.14 has `SW = H` |
| A7 | At every point of a sweep, the words freed so far are at least the words allocated since the sweep began, up to `e`. | [derived]; implicit in "the words in use peak when marking ends" [#61] |
| A8 | No allocation fails, and `caml_major_window = 1` (the default). | [guess] that this is the right simplification |

**`e` must cover the carried work.**  A slice pays for at most
`0.3·FM/1.5 = 0.2·FM` allocated words.  The rest is carried to the next slice.
With `w` words allocated before a slice, the carried words follow
`Q' = max(0, Q + w − 0.2·FM)` [derived].  So `e` of §4 has a term `ρ·Q`, with
`ρ` the phase's rate, and the bound of §5.1 gains `3·Q`: `a_m` counts twice
and `a_s` once.  `Q = 0` if every `w ≤ 0.2·FM`.  One large direct allocation
breaks that.  `Q` is bounded only if slices get at most `0.2·FM` words on
average.  On `main` nothing resets the backlog, so it crosses phases and
cycles.

An early finish (failed allocation, low room, `Gc.full_major`) only shortens a
cycle, so it should not hurt the bound [guess].  `main`'s cap on `FM` only
raises the rates, so A2 still holds with it [derived].

### 5.3 Why it should hold [derived]

Rounding terms are dropped.  `a_m` and `a_s` are the words allocated while
marking and while sweeping in one cycle.

1. Marking costs at most the snapshot's words, so at most `L` (A1, A5).
   With A2, `a_m ≤ L/ρm = (4/15)·x·L`.
2. Sweeping costs at most `L·(1+x)` (A6).
   With A2, `a_s ≤ L·(1+x)/ρs = (2/5)·x·L`.
3. A cycle therefore allocates at most `(2/3)·x·L`.  With `FM = x·L` this is
   4.14's `G = 2·FM/3`.
4. By (3b), the words in use when a cycle ends are
   `words(snap) + words(allocd) ≤ L + a_m + a_s`.
5. The next cycle allocates `a_m` more before it frees anything, so at the
   end of marking `U ≤ L + 2·a_m + a_s = L·(1 + (14/15)·x)`.
6. During the sweep `U` does not rise above that (A7).

The empty initial heap meets step 4's bound, so the argument needs no warm-up
[derived].

**A7 is a real assumption.**  If all the garbage lies at the far end of the
heap, the sweep frees nothing until its end.  Then step 6 gives only
`U ≤ L + 2·a_m + 2·a_s = L·(1 + (4/3)·x)`, which is `2.6·L` at `o = 120`,
**above the goal**.  A7 holds if a cycle frees as much as it allocates and the
garbage is spread evenly over the swept extent.

**A6 has little slack.**  The goal needs `S_k ≤ (7/6)·L·(1+x)`.  Our heap is
fixed and often far larger than the live data (`main` `INT:990-994`).  A
large free block counts for at most one slice's budget, so a heap whose free
space is in a few large blocks should be fine [guess].  A fragmented one is
not covered.

### 5.4 Stop-the-world, Theorem 1 (steady state)

**In words.**  From some cycle on, live data is `L` words whenever a
collection starts.  So the words allocated between two collections are the
words that die between them, and each collection frees exactly those.

> From the end of the first steady cycle, `used ≤ L·(1 + k·x) + e`, with
>
> `k = (10 + 4x)/(15 + 3x)`
>
> `e = (D·(1+x) + 3·N·(1 + 0.6x)) / (1 + 0.2x)`

`N` is the nursery and `D` the largest direct allocation, in words with
headers.  At `o = 120`: `k = 0.796`, `used ≤ 1.955·L + e`, and
`e = 1.77·D + 4.16·N`.  `k ≤ 1` exactly when `o ≤ 500`.

**Derivation.**  `A` is the words allocated since the last collection.

| | Step | From |
|---|---|---|
| 1 | `FM = H·x/(1+x)`, `MW = H/(1+x)` | code, `AG:1041-1051` |
| 2 | A slice adds at least `1.5·w/FM` for `w` words; extra resources only add more | code, `AG:1074-1087` |
| 3 | `H` never shrinks, so the sum is at least `1.5·(A − d)/FM` with the current `FM` | code, `AG:1054-1066`; arithmetic |
| 4 | `d ≤ D` is the block whose allocation ran the last collection; it is in no `P` | code, `AG:3278-3280`, `3309-3310` |
| 5 | Not fired means `1.5·(A − d)/FM < 0.4·L/MW + 0.6·min(U,H)/H` | code, `AG:1122-1125` |
| 6 | `H` cancels: `A − d < (4/15)·x·L + 0.4·U·x/(1+x)` | arithmetic |
| 7 | `U ≤ L + A + F`, taking `s = 0` | code, `AG:1119-1120` |
| 8 | In steady state `F` is the words allocated in the previous cycle | code, `AG:3050-3053`, with **assumed** steadiness |
| 9 | After the last slice that did not fire, at most `3·N` more words arrive: unsummed direct words, the minor collection that fires, the collection's own minor collection | code, `AG:3278`, `2733-2738`, `2901-2960` |
| 10 | If `F ≤ k·x·L + e`, steps 6-9 give the same bound for `A` | arithmetic |
| 11 | The first steady cycle has `F ≤ k·x·L + e` | **assumed** |
| 12 | Room checks, failed allocations and explicit collections only collect earlier | code, `AG:2705-2707`, `3275-3277`, `3286-3288` |

"Code" means read by hand.  The bridge is C and is not verified.  Rounding in
the C arithmetic is ignored.

**The draft's `k = 2/3` against the trigger.**  Step 6 is #68's trigger,
`(4/15)·x·L + 0.4·U·o/(100+o)`.  It is right: it is what the code computes.
`2/3` is the same formula with `U = L·(1+x)` put in.  That value was assumed,
not derived.  It is a valid upper bound only while `H ≤ L·(1+x)`, since the
code caps `U` at `H`.  Nothing keeps `H` there: `H` starts at 126,976 words by
default and never shrinks.  So the theorem needs `0.796`, not `0.667`, at
`o = 120`.

| Model heap at `o = 120` | `k` |
|---|---|
| `H = U` when the trigger fires, `(10+4x)/(15+9x)` [derived] | 0.574 |
| `H` grown from the default, `L` = 10M words [simulated] | 0.60 |
| `H = 50·L` [simulated] | 0.78 |
| `H` unbounded, `(10+4x)/(15+3x)` [derived] | 0.796 |

"Simulated" is a small Python copy of the policy, not the runtime.  On 1,233
random steady programs it never exceeded the bound, and came within 0.5% of it.

**Step 11 is needed.**  If live data fell just before, `F` is large, the
trigger counts it in `U`, and the next cycle is longer.  The excess shrinks by
`0.4x/(1+0.6x)` each cycle, `0.28` at `o = 120`.  If live data never fell
before, step 11 holds, by the same induction from the empty heap [derived].

---

## 6. Open questions

**About the statement**
1. Which "heap" do we want to bound: words in use, the highest address used,
   or the smallest `MIN_EXPANSION_WORDSIZE` with which the program runs?  The
   last two need a fragmentation bound.
2. Is A7 acceptable, or should the theorem claim the weaker
   `L·(1 + (4/3)·x)`, which needs no assumption on where garbage lies?
3. Can A6 be proved for pages (used pages only) or for first-fit, or does it
   stay an assumption on the program?
4. Is `L` the live words at cycle starts (enough for §5.3), or at all times?

**About the pacing**

5. Which pacing do we state it for: `main`'s, #68's, or `paced` as a
   hypothesis that both should meet?  I suggest the last.
6. What is `c`?  It depends on the budget lost at phase changes and on idle
   allocation.  #68's half-nursery trigger does not halve the backlog.  The
   nursery trips twice, but mid-cycle the half trip runs only a slice and the
   full trip only a minor collection (4.14 `caml_gc_dispatch`, kept by #68).
   Promoted words are counted at the minor collection.  So one slice still
   pays for a whole nursery's promotion, half a nursery later than on `main`,
   where it follows the minor collection at once.
7. How should a slice's overshoot of up to one block be treated?  It does
   extra work, so it should help the bound [guess].
8. `model_heap` never shrinks.  The incremental rates do not depend on it, but
   the stop-the-world trigger does (§5.4).

**About the F\***

9. Should `paced` be a predicate on event lists next to `run_ok`, leaving Top
   unchanged?  I think it can be [guess].
10. "Marking costs at most the snapshot's words" needs a new linear measure.
    Can it follow from the invariant that `allocd` blocks are always black and
    colours only darken while marking?
11. Should `units` get a contract, or should `Swork` be defined from `region`?
    The second changes no contract.
12. How does the C budget link to `Mwork` and `Swork`?  First-fit's sweep has
    `slice_evs es budget` (`mark-and-sweep/impl/GC.Impl.FFTop.fst:247`).  The
    pages `sweep_rt` contract only promises an end when the budget exceeds the
    number of pages (`GC.Impl.Pages.TopRt.fst:552-558`).
13. Vacuity: the theorem needs a witness run that is paced, runs at least two
    cycles, and gets close to the bound.

**To ask Akhil**

14. Does he have a heap bound in mind beyond what #68 says?  I found none in
    the PR's text, commits or comments.
15. Does he see the peak at the end of marking as a fact about real programs
    (A7), or as an approximation for the model?

---

## 7. Which parts come from Akhil's notes

- The rates `ρm` and `ρs`, and the fact that the model's size cancels.
- The estimate "words in use ≤ marked + allocated during the cycle".  Top
  proves the matching set equality as (3b).
- Back-to-back cycles, and paying for the idle stretch.
- The work units, and budget lost at a phase change.
- Fallback collections in place of heap growth.
- The stop-the-world room check.

Not from Akhil's notes: the formulas `FM`, `G`, `P`, `MW`, `SW` and the words
"steady state" (4.14); the model of 4.14's heap and the stop-the-world trigger
(#61); the bound itself, the constants 14/15, 4/3 and `k` of §5.4, and assumptions
A4-A7 (derived for this draft).
