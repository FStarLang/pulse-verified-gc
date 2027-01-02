# Plug-and-play verified GC components: interfaces and generic theorems

Sections 1–6 are design only. Section 7 is built: the top-level
specification in F* (`GC.Spec.Top.*`), and its validation. They are written against branch
`sheera/pages-incremental` at `94441bb4` (plan §30 committed), with main
at `5623c7f6`. Module names without a directory are in
`mark-and-sweep/spec/`; `GC.Gen.*` modules are in `generational/spec/`.

**Goal.** Build a collector from verified parts:
- an **allocator** (first-fit, pages, ...);
- a **minor collection** (Cheney promotion) over any allocator;
- a **major collection**, sequential or incremental, over any allocator and
  any sweep.

Each part is proved once against an **interface**. The correctness
theorems are stated over the interfaces, so they hold of every combination
of parts that meets them. A new allocator then costs its own contract and
nothing else.

**Where we start from.**
- `AllocIface` v2 is an allocator interface.
- `Pages.Promote` is a minor collection over any allocator.
- The page cycle (`Pages.Cycle`, `Pages.Cycle.Carried`) restates akhil's
  incremental-cycle theorems for pages, word for word.

The theorems exist twice: akhil's (`GC.Gen.Cycle`) for first-fit, ours
for pages. The incremental-cycle proofs are copies, specialised to each
allocator. This design makes them one proof, with two instances.

Contents:
1. The four interfaces
2. The generic theorems
3. What exists, what is missing
4. The page results as an instance; first-fit as an instance
5. Staged plan and estimates
6. Open questions
7. The top-level specification, formalised (`GC.Spec.Top.*`)

---

## 1. The four interfaces

Common vocabulary, all existing:
- `heap`, `obj_addr` and `objects zero_addr g` (`GC.Spec.Base`, `Heap`,
  `Fields`).
- `free_def`, what a collector counts as free; `in_use free g x`;
  `free_stw` (blue); `free_def_ok` (`GC.Spec.Fields`).
- `phase = Idle | Marking | Sweeping` (`AllocIface.phase`).
- `well_formed_heap_with free g`.

### 1.1 The allocator, `A`

The interface is v2's record (`AllocIface.allocator`) plus a tag, a split
invariant and a capacity condition. Call it v3, as in plan §22.3, but
narrower: the sweep's progress stays out of it (it belongs to the sweeper,
§1.4).

```
noeq type allocator3 = {
  ast     : Type0;                                   (* its own state *)
  shape   : phase -> heap -> ast -> prop;            (* its own structures; reads no field of a block in use *)
  alloc   : phase -> heap -> ast -> nat -> tag_t -> GTot (heap & ast & U64.t);
  unswept : ast -> hp_addr -> prop;                  (* decides the colour mid-sweep *)
  pending : ast -> hp_addr -> prop;                  (* words it must not touch *)
  room    : phase -> heap -> ast -> nat -> prop;     (* its capacity condition *)
}
```

**The contract, `allocator_ok3 a free`.** `free ph s` is what the collector
counts as free in that phase and state. For every `ph g s wz tag` with
`a.shape ph g s`, `well_formed_heap_with (free ph s) g` and
`tag <> infix_tag`, write `(g', s', o) = a.alloc ph g s wz tag`.

| | Clause | Meaning |
|---|---|---|
| A1 | **capacity, exactly** | `o <> 0 <==> a.room ph g s wz` |
| A2 | failure changes nothing | `o == 0 ==> g' == g /\ s' == s` |
| A3 | the object | `o` is an object of `g'` of wosize `wz`, tag `tag`, colour `colour_at a s ph o`, and was not in use in `g` |
| A4 | **only it comes into use** | `in_use (free ph s') g' y <==> in_use (free ph s) g y \/ y == o` |
| A5 | frame | `others_unchanged g g'`, and every `pending` word is unchanged |
| A6 | carved from free space | a word of `o`'s extent, or of a block free in `g'`, lay in a block free in `g` |
| A7 | the walk | `heap_objects_dense g'` (W, §22.3); optional per instance W+: `walk_end g' == walk_end g` |
| A8 | **the caller's writes** | every heap `g''` made from `g'` by writing `o`'s fields with storable values (`fields_written_with`) has `a.shape ph g'' s'` and `well_formed_heap_with (free ph s') g''` |
| A9 | phases | `shape Idle ==> shape Marking`; recolouring a block in use to any colour but blue keeps `shape Marking` (v2's `phase_ok`) |

**The colour rule** is v2's `colour_at`, unchanged:
- `Marking`: black;
- `Sweeping`: black if the header is in `unswept` memory, white otherwise;
- `Idle`: white.

It is what makes a new object survive the cycle it is born in (§2.3).

**Capacity, per allocator.** `room` is the allocator's own statement of
"there is space for this request". It is not a global "the heap is
full":
- fragmentation is the allocator's business;
- mid-sweep, only memory the allocator can see counts.

A1 is **both directions**: the allocator never fails when its condition
holds, and never succeeds when it does not. The second direction rules
out a degenerate `room = False` that would make A1 vacuous for failures.

| | First-fit (main) | Pages |
|---|---|---|
| `room ph g (fp, c) wz` | a blue block on the free list from `fp` that `alloc_search`'s fit test accepts for `wz` (to be stated with that test, including the split rule) | `~(Th.no_fit g st (wz + 1))`: for a small block, a free slot on a swept page of its class, or a `Free` page; for a large one, a listed block of at least `wz + 1` words, or `pages_for (wz + 1)` consecutive `Free` pages |
| Mid-sweep reading | the list is exact at every point of the sweep (`sweep_inv_incremental`), so the same predicate | only swept pages count: an unswept page's dead slots are not room until a sweep step reaches them |

What exists for A1 is in §3.1.

**Out of the allocator:**
- sweeping on demand (pages' `pool_find`, a sweep step before an
  allocation): that is the sweeper's step (§1.4), taken by the runtime
  before `alloc`;
- the retry policy after a failure (collect, then allocate again): that is
  the runtime's.

### 1.2 The mutator, `M`

The mutator is not verified. Its behaviour enters as **trusted premises**:
the hypotheses of the run's events. Everything the theorems conclude is
conditional on them. These are the obligations akhil's runs already state
(OCaml's type safety, and the runtime's write barrier). They are listed
here as one interface, so that each obligation is named once.

**Events:**

| Event | Phase | Parameters |
|---|---|---|
| `Alloc` | any | `wz`, `tag`; then the initialising writes of the new object's fields (`init_writes`) |
| `Write` | any | `x`, `a`, `v`: store `v` in the body word `a` of `x` |
| `Roots` | at the start of a cycle, and at a minor collection | the root set `rs`, given to the collector |

Reads are not events. They do not change the heap. What the program may
read is constrained by M2.

**Obligations, `mutator_ok`:**

| | Obligation | Where it is stated today |
|---|---|---|
| M1 | **only reachable objects are touched**: `Write` targets a block in use, not a closure's code pointer, inside its body | `SPM.program_write free g x a v`; `GB.modify_ok` while marking |
| M2 | **stored values are storable**: not a pointer, or a pointer to a block in use (through a valid interior pointer) | `field_ok_with free`, `SPM.storable free` |
| M3 | **snapshot discipline while marking**: a value stored, or used to initialise a new object, is in the snapshot (reachable at the start, or allocated since) | `MPC.cycle_write`, `SPM.fields_storable (outside_snapshot …)` |
| M4 | **the barrier**: an overwritten pointer field while marking greys the old target (SATB) | `MM.marking_write_barrier` inside `GB.modify_heap Ph.Marking` |
| M5 | **the nursery discipline**: every nursery pointer held in the major heap is recorded (the remembered set is sound and covers) | `ref_table_sound_with`, `ref_table_covers_with` (`GC.Gen.RefTable`) |
| M6 | **roots**: the roots given to a collection are valid (`roots_valid_for_minor_collection`, `mark_pre`), and the program holds nothing else | the `Minor` events' hypotheses, `MP.outside_refs_reached` |

M4 is the one obligation the runtime, not the program, discharges:
`caml_modify` runs the barrier. It is a premise because the barrier's C
code is not verified.

**What is trusted and what is checked.**
- The runs take M1–M6 as hypotheses (`squash` in each constructor).
- A theorem about a run never assumes more than these, plus the
  collector's own events.
- `Pages.Cycle.Carried` already carries the allocator's invariant itself;
  only M1–M6 and akhil's marking invariant remain hypotheses.
- The design keeps that split: the mutator interface is exactly the
  premises, and nothing about the allocator or the sweeper is a premise.

### 1.3 The minor collection, `N`

A promotion through **any allocator meeting a contract**. This already
exists as `Pages.Promote.tal` and `contract`. That contract is the minor
collection's view of A: one phase, one colour, one `free`:

```
noeq type tal (s: Type0) = { inv; alloc: heap -> s -> nat -> tag_t -> …; free: free_def; col: color }
contract a = free_def_ok a.free /\ (inv ==> well_formed_heap_with a.free) /\
             (inv /\ tag <> 249 ==> alloc_ok a …) /\ (update_walk keeps inv)
```

**The interface:**
- `collect a minor major st roots` (`Pages.Promote.collect`), giving the
  major heap, the allocator state, the reset nursery, the rewritten roots
  and the forwarding map;
- preconditions `L.cpre a minor g st` (the allocator's invariant and
  contract, the nursery's shape, `minor_major_fields_not_free a.free`), M5
  and M6.

**What it guarantees** (`Pages.Promote.Collect`, the facts of §22.5's table):

| | Guarantee | Today |
|---|---|---|
| N1 | the allocator's invariant after | `collect_inv` |
| N2 | blocks in use before keep their header and major pointers; the made blocks are exactly the copies | `collect_old`, `collect_new` |
| N3 | every forwarded pointer targets a block in use, through a valid interior pointer for infix | `fwd_targets` |
| N4 | made blocks have the allocator's colour (black while marking) | `alloc_ok`'s colour, at `mark_tal` |
| N5 | **marking**: the account and the marking invariant are kept (`account_minor`, `minor_keeps_marking_inv_with`) | `Pages.Promote.Mark` |
| N6 | **sweeping**: the account and its converse are kept, with the copies added to `since` | `Pages.Promote.Sweep`, `Promote.Idle` |
| N7 | the Pulse implementation computes `collect` | `Impl.Pages.Minor.minor_collect` (§30) |

**From A to N.** A `tal` is an `allocator3` frozen at one phase and state
kind: `alloc g st wz tag = a.alloc ph g st wz tag`, `free = free ph st`,
`col = colour_at`. This needs the colour to be uniform over the phase:
- it is in `Marking` and `Idle`;
- mid-sweep it is not, since `colour_at` reads `unswept`.

Pages' copies always land in swept memory, so `col = White` there
(`sw_tal`). A generic lemma `tal_of a ph` gives `contract (tal_of a ph)`
from `allocator_ok3` (A3, A4, A8; A1 is not needed). Mid-sweep it needs an
instance fact, "copies land in swept memory" (pages), or a `tal` whose
`col` is per object (first-fit, which can place a copy above its cursor).
See question Q2.

### 1.4 The major collection, `C`

Two forms over the same parts.

**Marking** is allocator-free:
- the mark state is akhil's `MP.marking_inv`, `scan_pos` and the grey
  stack;
- slices are `S.mark_steps`;
- the barrier is M4.

No interface is needed for it. It is one fixed component, `C.mark`, used
by both forms.

**The sweeper, `W`** (plan §22.2's record, unchanged in shape):

```
noeq type sweeper (a: allocator3) = {
  free_of   : a.ast -> free_def;                          (* free mid-sweep *)
  start     : heap -> a.ast -> a.ast;                     (* the hand-over *)
  step      : heap -> a.ast -> GTot (heap & a.ast);       (* one unit (pages: a page; first-fit: a block) *)
  done      : a.ast -> bool;
  sweep_inv : heap -> a.ast -> prop;                      (* the collector's sweeping state *)
}
```

A slice is a sequence of steps, and a budgeted slice is a prefix. So
slices need not be in the record.

**Its contract, `sweeper_ok a w`**, the clauses S1–S7 of §22.2:
- S1: `free_def_ok`;
- S2: `free_of` agrees with the colour rule;
- S3: start, from the marked heap;
- S4: a step keeps `sweep_inv`, the account `acct` and `reclaimed_was_dead`;
- S5: at `done`, the `Idle` shape, `well_formed_heap`, and `free_of`
  agreeing with `free_stw`;
- S6: the program's events and the minor collection do not move the sweep;
- S7: an unbounded sweep reaches `done` (liveness).

**Phases.** `Idle → (start, roots) Marking → (nothing grey) Sweeping →
(done) Idle`.
- The allocator sees only the phase (§1.1).
- The sweeper's progress lives in the allocator's state (§22.2's decision),
  so `unswept` and `free_of` read the same state.

**The two forms:**
- **Sequential** (stop-the-world): `collect_stw a w g st rs = sweep_all w
  (mark g rs) (w.start st)`. It has no program events.
- **Incremental**: a run `gcycle a w n g0 rs : heap -> a.ast -> phase ->
  (obj_addr -> prop) -> Type`. Its constructors are:
  - `Start`;
  - `MarkSlice`;
  - `Write` (M);
  - `Alloc` (A, then M's writes);
  - `Minor` (N at the current phase);
  - `Handover`;
  - `SweepStep` (W);
  - `End`;
  - `IdleMinor` (N after the sweep, as §29.1).

  The last index is `since`: the addresses handed out during the cycle,
  by `Alloc` or by `Minor`'s copies. It is the generic form of
  `Pages.Cycle.Carried.ccycle`. The allocator's and sweeper's invariants
  are **carried by the run**, not hypotheses of its events. Only M's
  obligations and akhil's marking invariant are hypotheses.

---

## 2. The generic theorems

Each is stated for any `a`, `w`, `n` meeting their contracts. Write
`reach0 x` for `GMC.reachable_at_start g0 rs x`. An object of `g0` that is
not `reach0` is **dead at the start**.

### 2.1 Allocation

**Theorem `alloc_correct`.** For `allocator_ok3 a free`, `a.shape ph g s`
and `well_formed_heap_with (free ph s) g`:
- the allocation succeeds exactly when `a.room ph g s wz` (A1);
- on success it meets A3–A8;
- on failure nothing changes.

**Corollaries, per instance:**
- first-fit after a full collection: a failure means no free block fits
  (akhil's `fused_oom_no_fit`), so `room` after `collect_stw` is
  "some block of the swept heap fits";
- pages: a failure means `Th.no_fit`, with only swept pages counted
  mid-sweep.

### 2.2 The sequential collection

**Theorem `gc_correct_generic a w`.** For `allocator_ok3`, `sweeper_ok`,
`a.shape Idle g st`, `well_formed_heap g` and `mark_pre g rs`, write
`(g', st') = collect_stw a w g st rs`.

- **Safety:**
  - `well_formed_heap g'`;
  - the mark is exact (`Corr.full_gc_correctness g g' rs`);
  - the survivors' subgraph is unchanged
    (`Corr.major_gc_live_subgraph_isomorphism`);
  - `a.shape Idle g' st'`: the allocator can run again;
  - no pointer to free memory.
- **Liveness:**
  - every word of a dead object lies in a block free in `g'`
    (`unreachable_reclaimed`);
  - **lossless**: a word lies in a free block of `g'` exactly when it lay
    in a dead object or a free block of `g`.

What is generic here is the shape of the statement. Each allocator adds
its own corollaries about its structures:
- `lists_sound` and `free_listed` for pages;
- `fl_sound` and `fls_complete` for first-fit.

These are instance theorems, not part of the generic one.

### 2.3 Incremental equivalence

The central theorem. A run `r : gcycle a w n g0 rs g st Idle since`
interleaves, in any order allowed by the phases:
- mutator events (meeting M1–M6);
- minor collections (N, at any phase);
- mark slices and sweep steps of any size.

**What "the same result" means.** The stop-the-world collection at the
cycle's start, `collect_stw a w g0 st0 rs`, frees exactly the dead objects
of `g0`. The incremental run cannot produce the same heap:
- the program has written fields;
- it has allocated, and promoted;
- the free structures differ (block order, page lists, coalescing).

So "same result" is about **which objects are freed and which survive**,
not about bytes. It is stated over addresses and over words.

Garbage created **during** the cycle is **not** freed by it, which is the
SATB snapshot's floating garbage. It comes in two kinds:
- (i) an object reachable at the start that the program drops during the
  cycle;
- (ii) an object allocated or promoted during the cycle (in `since`),
  reachable or not.

Both survive this cycle and are freed by the next one, if still
unreachable at its start. This is exactly what an STW collection at the
start would do to them: (i) was live at the start, and (ii) did not
exist.

**Theorem `incremental_equiv r`**, once the run is idle again:

| | Clause | Statement | Status for pages |
|---|---|---|---|
| E1 | **frees exactly the STW set** | `forall x. ~(since x) ==> (freed g x <==> (Seq.mem x (objects g0) /\ ~(reach0 x)) \/ ~(Seq.mem x (objects g0)))`. Equivalently, on the objects of `g0`: freed by the run ⇔ freed by `collect_stw` at `g0` | `cycle_addresses_lossless` gives `~since x ==> (reach0 x <==> ~freed g x)`; the link to `collect_stw`'s freed set (from `gc_correct_generic`'s exactness) is **missing** |
| E2 | **survival** | `reach0 x ==>` `x` is a block of `g` in use, at its `g0` size, and `~(since x)` | `cycle_survives` |
| E3 | **new objects survive** | `since x /\ Seq.mem x (objects g) ==> ~(is_blue x g)`: the floating garbage of kind (ii) is kept | **missing as a theorem**. It follows from the colour rule (S2, `colour_at`) and the account; it is not stated today, since the cycle theorems quantify over `~since x` |
| E4 | **word-lossless** | `forall p < heap_size. unreachable_covered g0 rs p <==> blue_covered g p \/ new_covered since g p` | `cycle_lossless` (pages: every word, the last included, by layout L1) |
| E5 | **safety, at every state** | every object the program can reach from its current roots is in use: M3 keeps what the program holds inside the snapshot, and the account keeps the snapshot in use | the account is `cycle_account` / `ccycle_inv`; the reachability statement "reachable from the current roots ⇒ in use" is **missing**, as a corollary of the account and M3/M6 |
| E6 | **the next cycle may start** | `a.shape Idle g st`, `well_formed_heap g` | `ccycle_correct` (pages) |

**Minor collections inside the cycle.**
- Nursery objects are outside the major heap. Their death is the minor
  collection's business: an unreachable nursery object is never copied.
- A copy is a new major block, so it enters `since` (`with_new_blocks`,
  `with_made`).
- So E1–E4 are about the major heap, and nursery garbage is reclaimed by
  the reset (N).

**Why E1 is the right "exactly".**
- The STW collection at `g0` frees `D = {x ∈ objects g0 | ~reach0 x}`.
- E1 says the incremental run frees exactly `D`, except at addresses it
  handed out again, where the old dead object's space now holds a new
  object (E4 accounts for those words as `new_covered`).
- Nothing reachable at the start is freed (E2), and nothing dead at the
  start is kept (E1, E4).

---

## 3. What exists, what is missing

### 3.1 Per interface

| Interface | Exists | Missing |
|---|---|---|
| **A** allocator | `AllocIface` v2: the record (state, `inv` per phase, `alloc` per phase, `unswept`, `pending`); `alloc_post_with`/`allocator_ok_with` (A2, A3 without tag, A5, A8 as "every write-out satisfies `inv`"); `colour_at`; `phase_ok` (A9). Pages instance: `Pages.Allocator.pages_allocator_ok`, `pages_allocator_sw_ok` (§21). Tag: `Pages.AllocTag.alloc_tag` (pages only) | the record with tag and `room` (`allocator3`); A1 in both directions (pages has failure ⇒ `no_fit`: `alloc_no_fit`; success ⇒ `~no_fit` is unproved; first-fit has failure ⇒ no fit on an exact list: `alloc_spec_oom_no_fit`, `sweep_inv_incremental_oom_no_fit`, not as an interface clause); A4 and A6 as clauses (pages has them per phase in `NewOnly`, `MidSweepAlloc.use_eq`, `Replace`; `Marking`'s A4 is done for the tagged allocator in `PromoteInst`/`Cycle.AllocTagged`); A7 at `Marking` for pages; the `shape`/well-formedness split (§22.3 change 2) |
| **M** mutator | every obligation, as hypotheses of akhil's runs and of `Pages.Cycle.Carried`: `GB.modify_ok`, `MPC.cycle_write`, `SPM.program_write`, `SPM.fields_storable`, `init_writes`, `roots_valid_for_minor_collection`, `outside_refs_reached`, RefTable soundness | one named interface `mutator_ok` collecting them; the statement that they are the **only** premises (a check that no run constructor takes anything else, except akhil's marking invariant) |
| **N** minor | `Pages.Promote` (`tal`, `contract`, `collect`), `Promote.Loop`, `.Collect`, `.Mark`, `.Sweep`, `.Idle`, `PromoteInst` (`mark_tal`, `sw_tal`), `Promote.Sim`, `TwoPass`; Pulse `Impl.Pages.Minor` equal to `collect` in every phase (§30) | `tal_of a ph` from `allocator3` (§1.3); N5/N6 stated over the generic account (today `Pages.Promote.Mark`/`Sweep` are stated over the page cycle's invariants); a first-fit `tal` |
| **W** sweeper | pages: `Pages.Allocator`'s sweep section (`sweep_start`, `sweep_step_inv`, `sweep_end`, `sweep_all_correct`), `MidSweepStep` (`sw_start`, `step_sw`, `sw_end`), `SweepAll.step`, `Incr.slice_from`; first-fit: akhil's `SL.phase_slice`, `phase_account_start/slice`, `freed_by_end` | the `sweeper` record and `sweeper_ok`; for pages, S3/S4's account clauses in the generic `acct` form (they exist inside `Pages.Cycle.Sweep`, specialised); for first-fit, the record over `(fp, c)` from akhil's lemmas |
| **C** major | marking: akhil's `MP`, `S.mark_steps`, `MM`, `GMC` (allocator-free, used read-only today); sequential: `GC.Impl.Correct.gc_correct` (first-fit), `Pages.GcCorrect.gc_correct_pages`/`gc_correct_gen` (pages); incremental: `GC.Gen.Cycle` (first-fit), `Pages.Cycle`, `Pages.Cycle.Carried`, `Pages.Cycle.Incr` (pages) | `col_shape` (§22.1: the collector's state without the free list); the generic run `gcycle`; the generic sequential `collect_stw` |

### 3.2 Per theorem

| Theorem | First-fit | Pages | Generic |
|---|---|---|---|
| `alloc_correct` (A1) | half: failure ⇒ no fit (`GC.Spec.Allocator.Oom`) | half: failure ⇒ `no_fit` (`alloc_no_fit`) | missing |
| `gc_correct_generic` | `GC.Impl.Correct.gc_correct` | `gc_correct_pages`, `gc_correct_gen` (any marked heap) | missing; `gc_correct_gen` is already generic in the mark |
| E1 (as "frees D") | `GC.Gen.Cycle.cycle_addresses_lossless` | `Pages.Cycle.cycle_addresses_lossless` | missing (both are copies of one proof); the link to `collect_stw` missing in both |
| E2 | `cycle_survives` | `cycle_survives` | missing |
| E3 | missing | missing | missing |
| E4 | `cycle_lossless` (walk-end form) | `cycle_lossless` (every word) | missing; §22.4's density form |
| E5 | account only (`major_cycle` invariants) | account only (`ccycle_inv`) | missing |
| E6 | (main's runs take `phase_shape` as hypotheses) | `ccycle_correct` | missing |
| Vacuity | SPOT runs (`MarkPhaseCycleAlloc`, `SweepPhaseCycleAlloc`, `SweepPhaseFreedByEnd`) | `Cycle.Vacuity`, `VacuityDark`, `CarriedVacuity`, `IdleVacuity`, `MinorVacuity{,2}`, `IncrVacuity`, `PulseVacuity` | through the instances |

### 3.3 akhil's lemmas used read-only

Already used unchanged by the page modules. The generic modules would use
the same ones:
- **Marking, allocator-free:**
  - `GC.Gen.MarkPhase.{Start,Safety,Completeness,Cycle,Walk}`;
  - `MPC.account_steps/barrier/alloc/fresh_close`;
  - `S.mark_steps_inv`, `MM.marking_write_barrier`, `MP.marking_inv`.
- **The sweep account, generic in `free`:**
  - `GC.Spec.SweepPhase.Completeness`: `survivor`, `with_new`,
    `reclaimed_was_dead`, `reclaimed_was_dead_transfer`, `idle_account`,
    `covered_at_idle`, `lossless_at_idle`, `survived_at_idle`, `freed`;
  - `SPM.program_write`, `storable`.
- **The minor collection:**
  - `GC.Gen.Promote` (the forwarding map, `update_pointers_with`,
    `rewrite_roots`);
  - `GC.Gen.CheneyGeneric` (`cheney_promote_fwd_targets_not_free`,
    `cheney_promote_preserves_wf_with`,
    `update_pointers_with_preserves_wf`);
  - `GC.Gen.Cheney.Sim`, `TwoPassEquiv`, `RefTable`, `ForwardingArray`,
    `PromoteUpdate.Aux`;
  - the Pulse `MinorHeap`, `UpdatePtrs`.
- **The cycle words:**
  - `GC.Gen.Cycle`'s private word lemmas (`parts`, `start_words`,
    `reach_words`, `handover_words`, `new_words`), copied into
    `Pages.Cycle` because they are private.
  - The generic cycle would own the one copy.

---

## 4. Instances

### 4.1 Pages: the existing results as corollaries

**The instance:**
- `A_pages`:
  - `ast = pstate`, `shape` = the page invariant without
    well-formedness (§22.3 change 2: `Scrub.core` with each phase's colour
    facts; today `PA.inv` includes well-formedness);
  - `alloc = AT.alloc_tag`, `unswept = MP.unswept`;
  - `pending = unswept`, `room = ~no_fit`.
- `W_pages`:
  - `free_of = MS.free_sw st.pm`, `start = StartSweep.start_sweep`;
  - `step` = `SweepAll.step` at the cursor's page, `done = all_swept`;
  - `sweep_inv = MS.pages_ok_sw` (with `map_ok` for the Pulse slice).
- `N_pages = Pages.Promote.collect` at `tal_of A_pages ph` (= `mark_tal`,
  `sw_tal`, `idle_tal`).

**The current theorems, kept as corollaries.** Every current statement
stays, with its name and module. Its proof becomes the generic theorem at
the instance:
- `Pages.Cycle.Carried.ccycle` maps into `gcycle A_pages W_pages N_pages`
  by a total `to_generic`, event for event. `ccycle` has the same
  constructors, with the allocator and sweeper invariants carried, as the
  generic run.
  - `ccycle_inv` and `ccycle_correct` are then the generic E-theorems and
    E6 at the instance.
  - `Pages.Cycle`'s `cycle_*` theorems follow through the existing
    `to_pcycle` in reverse. They are stated over `pcycle`, whose events
    take the invariants as hypotheses, so `pcycle` maps into `gcycle` by
    discharging nothing.
- `cycle_lossless`'s every-word form is the generic density form (§22.4)
  plus the instance fact of layout L1: the walk ends at `heap_size` in
  every page state (`TailWalk`). No weakening.
- `gc_correct_pages` is `gc_correct_generic` at the instance, plus the
  page corollaries (`lists_sound`, `free_listed`, `heap_classified`).
- `pages_allocator_ok` is `allocator_ok3` restricted to tag 0, minus A1
  and A6.
  - A5 at `pending = unswept` is v2's frame.
  - A3's tag is `AllocTagOk`.
  - A4 is `NewOnly`/`use_eq`/`PromoteInst`.
- The Pulse results (`Impl.Pages.*`) are unchanged: they compute the
  spec functions the instance is built from.

**What is new for pages:**
- A1's success direction (allocation succeeds ⇒ `~no_fit`): per path, from
  the path taken;
- A6 as one lemma over the paths;
- A7 at `Marking`;
- the `shape` split (does `Scrub.core` read live fields? `core_fill_objs`
  says no for dead ones; a per-write form for live ones is new, §22.3 F);
- S3/S4 in the generic `acct` form (the content exists in
  `Cycle.Sweep`).

### 4.2 First-fit, with akhil's modules unchanged

**The instance**, in new modules (`GC.Spec.FirstFit.*`), using only his
statements:
- `A_ff`:
  - `ast = U64.t & U64.t` (`fp` and the cursor `c`);
  - `shape Idle (fp, _) = fl_ascending g fp /\ alloc_ok g fp`;
  - `shape Sweeping (fp, c) = sweep_inv_incremental g fp c` (with the
    well-formedness part split off: `GenInv.major_shape_with` is opaque
    with `_intro`/`_elim`);
  - `alloc ph g (fp, c) wz tag = AP.alloc_at (to_gc_phase ph c) g fp wz
    tag`, `unswept (_, c) b = b >= c`;
  - `pending = the words of pending_free c blocks` (heap-dependent; §22.3
    change 3: `pending` takes the heap);
  - `room` = a fitting block on the list.
- `W_ff`:
  - `free_of (_, c) = free_incremental c`;
  - `start = (fp, sweep_start.cursor)`;
  - `step = SL.phase_slice` at budget 1, `done = sweep_done c`;
  - `sweep_inv = sweep_inv_incremental`.
- `N_ff` = `Pages.Promote.collect` at a first-fit `tal`, or akhil's
  `Promote` itself (see below).

**The clauses from his lemmas:**

| Clause | His lemma |
|---|---|
| A1 (failure) | `alloc_spec_oom_no_fit`, `sweep_inv_incremental_oom_no_fit` |
| A1 (success) | `alloc_at_obj_valid`, `Exact.reachable_valid_cell` (the cell found is on the list and fits) |
| A3 | `alloc_at_obj_in_objects`, `alloc_at_obj_wosize`, `alloc_phase_new_block`, `marking_alloc` (tag) |
| A4 | `Mut.alloc_in_use`, `alloc_keeps`; Marking/Idle through `alloc_at_recoloured` |
| A5 | `alloc_at_preserves_objects`, `others_unchanged` from `Allocator.Lemmas` |
| A6 | `Mut.alloc_carved` |
| A7, W+ | `MW.alloc_reaches`, `Mut.alloc_walk_end` |
| A8 | `MPA.marking_alloc`, `marking_fresh_write`, `marking_fresh_close`; `alloc_sweep_phase`, `fresh_write`, `fresh_close` |
| A9 | `recoloured_facts`, `recoloured_fl`, `recoloured_wf` (`Allocator.Phase`) |
| S1–S7 | `free_incremental_ok`; `pending_free` (S2); `phase_account_start` (S3); `phase_account_slice`, `GI.phase_slice_shape` (S4); `GI.sweep_end_shape`, `freed_by_end` (S5); `alloc_sweep_phase`, `write_sweep_phase` (S6); `GI.phase_slice_finishes` (S7) |
| N (marking) | `GMC.account_minor`, `GMM.minor_keeps_marking_inv_with`, `minor_keeps_block`, `minor_new_block_black`, `MW.minor_reaches` |
| N (sweeping) | `SPC.survivor_or_new_minor_made`, `reclaimed_was_dead_minor`, `GI.minor_keeps_phase_shape` |

**His theorems as corollaries.** A total `to_generic` from his run types
(`MC.marking`, `SC.cycle`, `GC.Gen.Cycle.major_cycle`) into `gcycle A_ff
W_ff N_ff` (§22.6). Then:
- each of his conclusions is the generic theorem applied to `to_generic
  r`, with his statement;
- his `cycle_lossless` (walk-end form) follows from the generic density
  form plus W+, which first-fit has;
- his modules are not edited; the map and the instance live in new
  modules.

**Two risks.**
1. **The minor event.** His `Minor` constructors run his `Promote`
   (`AP.alloc_at`), not `Pages.Promote.collect`.
   - So `N_ff` must be his promotion, with N1–N6 from his lemmas, as in
     the N rows of the table; the generic run takes `n` as a record (§22.5
     `minor_event`), not as `Pages.Promote` fixed.
   - Proving that his `Promote` equals `Pages.Promote.collect` at a
     first-fit `tal` would let both share one N. It is not needed for the
     theorems, and it is likely long (his promotion hard-wires
     `alloc_at`).
2. **The mid-sweep colour.** First-fit can place a promoted copy above its
   cursor (black) or below (white), so a uniform `tal.col` does not hold
   mid-sweep. Either `tal` gets a per-object colour, or the first-fit
   minor event stays his.

---

## 5. Staged plan

Estimates are in working days at the pace of plans §23–§30, each of which
took about one to two working days for 1,500–3,000 new lines. The rules
throughout:
- new modules only, akhil's read-only;
- no theorem weakened;
- seeds 0–2 without `--retry`, rlimit ≤ 40;
- a constructive witness per theorem.

| Stage | Content | New modules (est. lines) | Days |
|---|---|---|---|
| 0 | Agree this document, and §6's questions, with akhil | – | – |
| 1 | **A v3**: `allocator3`, `allocator_ok3`, `room`; generic `alloc_correct`; v3 ⇒ v2 lemma | `GC.Spec.AllocIface3` (~300) | 1 |
| 2 | **Pages A**: A1 success direction, A6 as one lemma, A7 at Marking, the `shape` split; `pages_allocator3_ok`; v2 statements as corollaries | `Pages.Allocator3` (+ helpers, ~900) | 3 |
| 3 | **W**: `sweeper`, `sweeper_ok`, generic `acct`; pages instance (S3/S4 from `Cycle.Sweep`) | `GC.Spec.Sweeper`, `Pages.Sweeper` (~800) | 3 |
| 4 | **N from A**: `tal_of`, N5/N6 over the generic account; pages instance from `Promote.Mark/Sweep/Idle` | `GC.Spec.Minor`, `Pages.MinorInst` (~600) | 2 |
| 5 | **M**: `mutator_ok`, one record of the obligations; check every run constructor takes only M and the marking invariant | `GC.Spec.Mutator` (~200) | 0.5 |
| 6 | **The generic run and E-theorems**: `col_shape`, `gcycle`, E1–E6 (E3, E5 and E1's link to `collect_stw` are new proofs; the word proofs moved here from `Pages.Cycle`) | `GC.Spec.Cycle.*` (~2,500) | 6 |
| 7 | **Pages as an instance**: `to_generic` for `ccycle` and `pcycle`; every current theorem re-proved as a corollary under its own name; witnesses carried over | `Pages.Cycle.Generic` (~700) | 2 |
| 8 | **The generic sequential collection**: `collect_stw`, `gc_correct_generic`; pages' `gc_correct_pages` as corollary | `GC.Spec.Stw` (~800) | 3 |
| 9 | **First-fit as an instance**: `A_ff`, `W_ff`, `N_ff` (his promotion), from his lemmas (§4.2's table); `to_generic` for his runs; his theorems as corollaries; witnesses via his SPOT runs | `GC.Spec.FirstFit.*` (~2,000) | 6 |
| 10 | Docs, audit (vacuity, rlimits, seeds), `gmake verify` | – | 1 |

**Total:** about 27 working days, and about 9,000 new lines. The ranges
that could move most:
- stage 6 (the density form of `reclaimed_was_dead_transfer` and
  `lossless_at_idle`, §22.4's risk);
- stage 9 (first-fit's heap-dependent `pending`, and the mid-sweep colour
  of copies).

**Order and checkpoints:**
- After stage 4, the pages instance of A, W and N exists.
- After stage 7, every page theorem is a corollary of a generic one: the
  first useful end point.
- Stage 9 is independent of stage 8, and can go first if first-fit
  matters more than the sequential theorem.

No implementation (Pulse, C) changes in any stage. The Pulse code already
computes the spec functions the pages instance is built from (`AllocInc`,
`SweepInc`, `Minor`).

---

## 6. Open questions

- **Q1. `room` in the record**, or a separate per-instance capacity
  lemma? In the record, A1 is checked once per instance. Outside it,
  allocators without a clean condition can still plug in.
- **Q2. The mid-sweep colour of a promoted copy** (§1.3, §4.2): a per-object
  colour in `tal`, or a minor-collection record per instance (§22.5's
  `minor_event`)? The record is the smaller change and lets first-fit keep
  his promotion.
- **Q3. E3 and E5**: state them as new generic theorems (recommended), or
  leave them implicit in the account?
- **Q4. The STW link in E1**: state it against `collect_stw` (needs stage
  8 first), or against the set `D` of dead objects of `g0` (no
  dependency)? Recommended: against `D` in stage 6, then a one-line
  corollary against `collect_stw` in stage 8.
- **Q5. Where the sweep's progress lives**: in the allocator's state
  (§22.2, assumed here), or in the phase (main's `Sweeping c`)? This is
  akhil's question 1a of §22.7, still open.
- **Q6. The marking invariant as a premise**: today akhil's
  `MP.marking_inv` is a hypothesis of each marking event, even in
  `Carried`. Carrying it (making the run prove it from M and the mark
  steps) would leave M as the only premise. That is worth doing, but it
  is a stage of its own (about 3 days), not in the plan above.

---

## 7. The top-level specification, formalised (`GC.Spec.Top.*`)

Specification stage. The top-level theorem `gc_correct` is a **proposition**:
it is stated and type-checked, not proved. Everything else listed below is
proved, with no admit and no assume, rlimit at most 40, and checked
without `--retry` at Z3 seeds 0, 1 and 2. akhil's modules are untouched.

### 7.1 Modules

| Module | Content | Proof status |
|---|---|---|
| `GC.Spec.Top.Heap` | The heap model: words, blocks (header wosize/tag/colour), values (bytes, major/young pointers, infix headers), `resolve`, `fields`, `outside_ref`, `reachable` (major), `yreachable` and `minor_live` (young), `fill`, `well_formed` (the walk tiles the heap) | definitions, plus `fields_of_spec` |
| `GC.Spec.Top.Iface` | Shared types (`phase`, `result`, `size_t`), the colour rule, and the components with their contracts: allocator, sweep, mark, minor collection, barrier | definitions |
| `GC.Spec.Top.Run` | Collector = `comps`; events; the semantics `step`; `mutator_ok`; runs; the conclusions (0)–(6); `gc_correct`, `gc_correct_local` | definitions; `hyps_of_ok`, `gc_correct_local_implies` proved |
| `GC.Spec.Top.Toy` | Bump allocator `toy` and its sweep `tsweep` | `toy_allocator_ok`, `toy_nontrivial`, `toy_room_capacity`, `toy_sweep_ok` |
| `GC.Spec.Top.ToyMark` | Mark `tmark` (grey outside refs; scan lowest grey) and barrier `tbarrier` | `toy_mark_ok`, `toy_barrier_ok` |
| `GC.Spec.Top.ToyMinor` | Minor collection `tminor`: promotes through `toy.alloc`, then forwards | `toy_minor_ok` |
| `GC.Spec.Top.ToyComps` | The toy collector `tc`; `reach_within`, an unreachability rule (reachability stays inside any set that holds outside_refs and is closed under edges) | `toy_components_ok : components_ok tc` |
| `GC.Spec.Top.Broken` | Nine broken components | each proved rejected (§7.5) |
| `GC.Spec.Top.Vacuity` | One run per style | every hypothesis proved (§7.6) |

### 7.2 The model

The specification is stated over an **abstract heap**, not the byte-level
heap of `GC.Spec.Base`. In it:

- A block at `o` has its header at word `o` and its fields at
  `o+1 .. o+wz`.
- The blocks tile `[0, size)`. This is "the heap walk reaches heap_size".
- Allocation status is not in the heap. It is the allocator's
  `free : state -> heap -> addr -> bool`.
- A pointer to an infix object is the address of its infix header inside
  the closure. `resolve` maps it to the closure.
- The nursery has the same shape and its own address space.

An instance over the byte-level heap (pages, first-fit) needs an
abstraction function, read from the heap walk. That function is not built
(gap G17).

### 7.3 The specification

**Shared types.**
- `phase pr = Idle | Marking | Sweeping of pr`, where `pr` is the sweep's
  progress.
- `result = Ok of addr | NoRoom`.
- `size_t`: wosize at least 1.
- A Fill is a `list value`.
- `colour_at`: Marking gives black; `Sweeping p` gives black if
  `unswept p o`, otherwise white; Idle gives white.

**Allocator** `{ state; init; inv; free; room; alloc }`.
`allocator_ok a` is the conjunction of:

| Clause | Statement |
|---|---|
| `init_at` (0) | The initial heap of `n` words is well formed, satisfies `inv Idle`, and has nothing in use |
| `alloc_at` / `alloc_post` | Given `inv ph h st`, `well_formed h` and `tag <> 249`. **NoRoom**: nothing changed, and `room = false`. **Ok o**: `room = true`; `o` is a block with header `(sz, tag, colour_at ph o)`; o's words were free; exactly `o` comes into use; every other in-use block is unchanged; `well_formed h'`; `inv` holds after Fill with any values of length `sz` |
| `free_hd_at` | Allocation status is read from the headers only (G4) |
| `inv_frame_at` | Writes to fields of in-use blocks, and recolouring in-use blocks while marking, keep `inv` and `free` (G4) |
| `inv_start_at` | `inv Idle` implies `inv Marking` |
| `free_white_at` | Free blocks are white, the model's blue (G5) |

`nontrivial a`: on some initial heap, some request has room. Each
allocator adds its own capacity lemma. The toy's is `toy_room_capacity`:
room holds exactly when the tail has `sz + 1` words.

**Sweep** `{ start; step; done }`, over a `sweep_kind = { progress;
unswept }` that it shares with the allocator. `sweep_ok` is:

- **start**: given `inv Marking`, well formed and nothing grey, it moves
  `inv` to `Sweeping p`, frees nothing, and every in-use block is unswept
  (G6).
- **step**: when not done:
  - `unswept` only shrinks, and strictly (a finite measure);
  - in the region swept, white becomes free and black becomes white with
    its contents unchanged;
  - outside the region nothing changes;
  - nothing comes into use and nothing free leaves it;
  - the free words grow by exactly the words of the white blocks swept,
    and `freed_words` is their count, `sum size (swept_words …)`;
  - `inv` holds at the new progress.
- **done**: `inv Idle`, no in-use block is unswept (pending is empty), and
  every block is white (G7).

**Mark** `{ mstart; mslice }`. It is allocator-free; its state is the
colours. `mark_ok` is:

- **start**: from an all-white well-formed heap, it changes only colours,
  darkens every `outside_ref`, and establishes `tricolour h (reachable w) ∅`.
- **slice**: when something is grey, it keeps `tricolour` (given `closed`)
  and changes only colours. It strictly decreases the measure: the
  white-live, then grey-live, objects below `size`, ordered
  lexicographically (G9).

`tricolour h snap allocd` is the snapshot invariant:
- every non-white block is in `snap ∪ allocd`;
- every `allocd` block is black;
- every white `snap` object is reached from a grey object through white
  objects (`grey_reached`).

From it, `mark_done` (nothing grey) gives black = `snap ∪ allocd` exactly.
The barrier, allocation and minor collections keep `tricolour`. That is a
conclusion of the theorem (6), not a clause of the mark.

**Minor collection** `{ collect }`, which returns `Done h st roots fwd` or
`OutOfRoom`. `minor_ok` says, under the allocator's invariant, a
well-formed heap, a well-formed nursery and `rem_covers` (every
old-to-young pointer is a remembered slot):

- **Done**:
  - `fwd` is defined on exactly the young blocks that are `minor_live`
    (reachable from the roots and the remembered slots), and is injective;
  - each copy lies on words that were free, has header
    `(wz, tag, colour_at)`, and holds the forwarded young fields;
  - in-use becomes old in-use plus the copies;
  - every old in-use block keeps its header, and its fields are equal up
    to `fwdv` (no-scan fields are not forwarded);
  - the roots are forwarded;
  - `inv` and `well_formed` hold.
- **OutOfRoom**: `oor_justified`. Some order of live young objects makes
  `A.alloc` refuse one (G3).

**Barrier** `{ bwrite; binit }`. `barrier_ok`:

- **write**: stores the value; blocks and other words are unchanged.
  While marking, the overwritten target goes from white to grey and no
  other colour changes; otherwise nothing is recoloured (G12). `rem` only
  grows, and an old-to-young store is remembered.
- **init** (Fill of a new major block): `fill`, with every young pointer
  of the Fill remembered (G10).

**Mutator** (trusted, `mutator_ok`):
- Every pointer value stored, used as a root, or put in a Fill resolves to
  an object **reachable now**: a major object in `reachable`, or a young
  one in `yreachable` (G1).
- Write targets are reachable blocks, with the field in range and not an
  infix header (G11).
- No infix header is stored, except a closure's own infix headers in its
  Fill.
- No-scan fields hold any bytes.
- Weak references, ephemerons, finalisers and `Obj.truncate` are not
  events of the model. There is one mutator thread: a run is one
  sequence.

**Runs.** A configuration holds:
- the world (major heap, nursery, roots, remembered set);
- the phase and the allocator's state;
- ghost bookkeeping kept by the semantics: `hs` (the heap at the cycle's
  start), `snap = reachable(s)`, `allocd` (allocated, or promoted, since
  `s`);
- `stopped`, set by OutOfRoom.

The events are:
- `EAlloc` (Alloc;Fill, atomic: the new object is pushed as a root, the
  register);
- `EYoungAlloc`, `EWrite`, `ERoots`, `EMinor`;
- `EStart`, `ESlice`, `EHandover`, `ESweep`, `EEnd`.

`enabled` makes:
- `ESlice` possible only when something is grey (G8);
- `EHandover` possible only at mark_done;
- `ESweep` possible only when not done, and `EEnd` only when done.

`Sequential` style forbids mutator events while a cycle runs.

**The theorem** (`conclusions`), for every run:

| | Clause | Where |
|---|---|---|
| (0) | Nothing is in use initially; the partition and `inv Idle` hold at 0 | `conclusions`, `concl_point` |
| (1a) | Every kept object (in use, and in `snap ∪ allocd`, or all of in use while idle) stays in use; its contents change only by the program's write to it, and up to `fwd` at a minor collection | `concl_step`, `contents_step` |
| (1b) | `reachable ⊆ kept`; no held pointer dangles; the heap and nursery are well formed; `inv` holds at every point | `concl_point` |
| (2) | `EAlloc` succeeds iff `room`; on success: a new block in use with header `(sz, tag, colour_at)` and fields `vs`, and nothing else comes into use; on failure: nothing changes | `alloc_step` |
| (3a) | At the end of cycle k, the words of every object in use at `s` and not in `snap_k` are free, or covered by an object of `allocd_k` | `concl_cycle` |
| (3b) | The survivors are exactly `snap_k ∪ allocd_k` | `concl_cycle` |
| (3c) | An object unreachable at any point of cycle k is not in use at some later point, by the end of cycle k+1 | `concl_two_cycles` |
| (3d) | A minor collection promotes only `minor_live` young objects (G2) | `concl_step` |
| (4) | The set freed in cycle k is `in_use(h_s) \ reachable(s)`, which is what a stop-the-world collection at `s` frees | `concl_cycle`, `stw_freed` |
| (5) | The partition (kept / pending / free, exactly one per word) holds at every point; words move from in use to free only by `ESweep`, and from free to in use only by `EAlloc` or `EMinor` | `partition`, `concl_step` |
| (6) | While marking, a slice strictly decreases the mark measure, and no other event increases it. While sweeping, a step strictly shrinks the unswept set, and no other event changes the progress. With `enabled` this gives: if slices keep being scheduled, the cycle completes, and it ends in `inv Idle` | `concl_step` |

`gc_correct c sty` is `components_ok c ==> forall runs. run_ok ==> conclusions`.
`components_ok` is `allocator_ok ∧ nontrivial ∧ sweep_ok ∧ mark_ok ∧
minor_ok ∧ barrier_ok`.

`gc_correct_local` needs the contracts only at the steps the run takes
(`run_hyps`). It is the stronger statement:
`gc_correct_local_implies : gc_correct_local c sty ==> gc_correct c sty`
is proved.

### 7.4 Satisfiable

**The toy instance.** Every contract is proved for a toy component, for
all inputs, not only on a run:

- **Allocator** (`toy`): bump allocation from a free tail; the sweep frees
  blocks by marking them dead.
  - `toy_allocator_ok`, `toy_nontrivial`, `toy_room_capacity`.
- **Sweep** (`tsweep`): progress `(p, e)` with `e` the cursor at the
  hand-over.
  - Objects allocated mid-sweep lie at or above `e`. So they are swept
    memory, and white.
  - `toy_sweep_ok`.
- **Mark** (`tmark`): `toy_mark_ok`. This is the full snapshot argument for
  the start and every slice.
- **Minor** (`tminor`): live set chosen classically, promotion through
  `toy.alloc`, then forwarding of every in-use pointer field. `toy_minor_ok`
  includes the OutOfRoom justification.
- **Barrier** (`tbarrier`): `toy_barrier_ok`.

**Pages and first-fit.** The table below records, per clause, the existing
lemmas that discharge it, or the nearest statement and what differs. All
are read-only; the names were checked with grep.

These gaps apply to many rows of both tables. The "close" notes in the
rows assume them.

- **Free is blue, not white.** Both allocators mark a free block **blue**.
  `free_white_at` reads the model's white as blue.
- **Unswept white blocks already count as free.** Both sweeps use a free
  predicate that includes them: pages `MidSweep.free_sw` (:68), first-fit
  `SweepPhase.Intrinsic.free_incremental` (:161). So their step lemmas say
  "the in-use set is unchanged", and this specification says "a step
  frees". This is gap G16, the largest.
- **No tag and no `room` in the old interface.** v2 (`AllocIface.alloc_post_with`)
  is stated per object (`~(live g x)`), not in words, and the tag is
  proved outside it.

**Pages** (`GC.Spec.Pages.*`):

| Clause | Existing lemma(s) | Status |
|---|---|---|
| `init_at` | `Allocator.init_inv` (:187), `Alloc.init_alloc_pre` (:408), `Init.init_pages_ok` (:296), `Init.init_all_blue` (:217) | close: "nothing in use" only through all-blue |
| NoRoom: nothing changed | `pages_allocator_ok` (Allocator.fsti:102), `alloc_post_with`'s `obj == 0` | exact |
| NoRoom: room false | `Allocator.alloc_no_fit` (fsti:114) to `Th.no_fit` | close: needs `wz+1 < pow2 54` |
| Ok: room true | only `RoomAfter.room_after` (one case) | **missing** |
| header (wz, tag, colour_at) | `pages_allocator_ok`, `alloc_post_new_old` (fsti:107); tag: `AllocTagOk.alloc_tag_marking` (:422), `alloc_tag_sweeping` (:469), `AllocTag.alloc_col_tag_wz` (:125) | exact, split across modules |
| o's words were free | `alloc_post_with` (`~live`); `Replace.replace_ok`/`replaces` (:418/:121) | close: per header, not per word |
| only o comes into use | `NewOnly.alloc_new_only` (:354, Idle), `MidSweepAlloc.use_eq` (:367), `AllocTagOk.r_in_use` (:96) | close: one lemma per phase |
| others unchanged | `others_unchanged` (AllocIface:81), `Th.alloc_ok` (:247) | exact |
| well formed after | `Replace.replace_ok`, `TailWalk.shape_walk_end` (:70) | close: walk end at Marking missing |
| inv after Fill | `alloc_post_with` (`fields_written_with`), `pages_allocator_sw_ok` (MidSweepAlloc:609) | exact (storable values) |
| `free_hd` | `MidSweep.free_sw_ok` (:71) | close |
| `inv_frame` | `phase_ok` (AllocIface:232); `Cycle.Write.write_idle` (:128), `write_mark_inv` (:185), `write_sw` (:288); `AllocTagOk.mark_inv_update` (:604), `sw_update` (:622) | close: per write, not relational |
| `inv_start` | `phase_ok` clause 1 (AllocIface:231) | exact |
| `free_white` | blue by construction | **missing** as a lemma |
| nontrivial / capacity | `Alloc.init_alloc_succeeds` (:436), `init_alloc_large_succeeds` (:447); capacity is the contrapositive of `alloc_no_fit` | close |
| sweep start | `StartSweep.start_ready` (:202), `SweepingStart.sweeping_at_start` (:101), `MidSweepStep.sw_start` (:586) | close: "frees nothing" false under `free_sw` (G16) |
| step: progress | `Allocator.sweep_step_inv` (fsti:172), `MidSweepStep.step_sw` (:450) | exact |
| step: white freed, black whitened | `SweepUnits.unit_ok` (:44), `Survive.black_survives` (:95), `dead_covered` (:266) | close: per unit, or at the end |
| step: outside unchanged | `step_sw` `use_kept` (:248), `Cycle.Sweep.step_acct` (:202) | close (`free_sw` form) |
| step: free words exactly, `freed_words` | `SweepPage.dead_count` (:123) counts slots only | **missing** |
| step: inv kept | `step_sw`, `Cycle.Sweep.step_acct` | exact |
| done | `MidSweepStep.sw_end` (:484), `Allocator.sweep_end` (fsti:181), `sweep_all_correct` (:189) | close: "all white" not stated |
| minor: promoted set | `Pages.Promote.collect` (:202) over `GC.Gen.CheneyBFS.cheney_promotes_all_reachable` | close: ⊇ only, not in the remembered-set form |
| minor: copies' colour | `Promote.Collect.collect_blocks` (:399), `Promote.Mark.m_new_black` (:113) | exact per `tal` |
| minor: others, inv | `Promote.Collect.collect_inv` (:362), `PromoteInst.mark_contract` (:69), `sw_contract` (:148), `Promote.Idle.idle_contract` (:167) | exact per phase |
| minor: OutOfRoom justified | — | **missing** |
| barrier: SATB | `Cycle.Write.barrier_mark_inv` (:245), `Cycle.State.darken_mark_inv` (:112) | exact |

**First-fit** (akhil's modules, read-only):

| Clause | Existing lemma(s) | Status |
|---|---|---|
| `init_at` | only the definition `Allocator.init_heap_spec` (fsti:295) | **missing** |
| NoRoom: nothing changed | `MarkPhase.Alloc.marking_alloc` (fsti:132), `SweepPhase.Mutator.alloc_sweep_phase` (:111) | exact |
| NoRoom: room false | `Allocator.Oom.alloc_spec_oom_no_fit` (:136), `sweep_inv_incremental_oom_no_fit` (:197), `fused_oom_no_fit` (:169) | exact |
| Ok: room true | `Allocator.Phase.alloc_at_obj_valid` (:174), `Exact.reachable_valid_cell` (:117) | close: derivable from `alloc_carved` |
| header | `Allocator.Phase.alloc_at_recoloured` (:152), `alloc_at_obj_wosize` (:208), `Mutator.alloc_phase_new_block` (:81) | exact |
| o's words were free | `Mutator.alloc_carved` / `carved_from` (:133) | exact while sweeping; other phases through `alloc_at_recoloured` |
| only o comes into use | `Mutator.alloc_in_use` (:239), `MarkPhase.Alloc.alloc_in_use` (:121) | exact |
| others unchanged | `Mutator.alloc_keeps` (:227), `Allocator.Phase.alloc_at_preserves_objects` (:181) | exact |
| well formed after | `Mutator.alloc_walk_end` (:257), `GC.Gen.MarkPhase.Walk.alloc_reaches` (:40) | exact |
| inv after Fill | `Mutator.fresh_write`/`fresh_close` (:181/:199), `MarkPhase.Alloc.marking_fresh_write`/`_close` | close: storable values only |
| `free_hd` | `SweepPhase.Intrinsic.free_incremental_ok` (:165) | close |
| `inv_frame` | `Mutator.write_sweep_phase` (:217), `MarkPhase.Mutator.marking_write` (:173), `Allocator.Phase.recoloured_*`, `GC.Gen.Barrier.modify_phase_shape` (:91) | close: storable values |
| `inv_start` | `GC.Gen.MarkPhase.Start.mark_start_shape` (:42) | close: after the roots are darkened |
| `free_white` | blue by definition | **missing** as a lemma |
| capacity | `Allocator.Exact.alloc_spec_fits_succeeds` (:824), `alloc_succeeds_when_a_block_fits` (:1053) | exact at Idle; other phases missing |
| sweep start | `Intrinsic.sweep_inv_incremental_start` (:475), `MarkPhase.marking_done_sweep_start` (:287), `Completeness.phase_account_start` (:409) | close (G16) |
| step: progress | `SweepPhase.Slice.sweep_slice_phase` (:89), `GC.Gen.Incremental.phase_slice_finishes` (:190) | close: strict only with a positive budget |
| step: black whitened | `Intrinsic.marked_survive`, `sweep_inv_stw` (:298/:312), `behind_swept` (:175) | close: stop-the-world relation |
| step: outside unchanged | `sweep_slice_phase` | close (G16) |
| step: free words exactly, `freed_words` | `Slice.swept_words` (:39) counts words visited | **missing** |
| step: inv kept | `sweep_slice_phase`, `Completeness.phase_account_slice` (:415), `GC.Gen.Incremental.phase_slice_shape` (:183) | exact |
| done | `Intrinsic.End.sweep_inv_incremental_end` (:34), `GC.Gen.Incremental.sweep_end_shape` (:115), `Completeness.freed_by_end` (:332) | exact (white or blue) |
| mark start | `GC.Gen.MarkPhase.Start.mark_start_shape` (:42), `darkened_roots_dark` (:50), `MarkPhase.Completeness.account_start` (:156) | exact |
| slice keeps inv, colours only | `MarkPhase.Slice.mark_steps_inv` (:176), `mark_steps_darker` (:213), `Completeness.account_steps` (:190) | exact |
| slice decreases the measure | `MarkPhase.Slice.mark_weight` (:228), `GC.Gen.MarkSlice.slice_measure_lt` (:234) | close: weight over all blocks, not live ones |
| done: black = snap ∪ allocd | `Completeness.account_marked` (:292), `cycle_complete` (:347); ⊇ via `GC.Gen.MarkPhase.Safety` | close |
| minor: promoted set | `GC.Gen.CheneyBFS.cheney_promotes_all_reachable` (:415), `MinorCollectForwarding.Edges.combined_reachable_minor_has_fwd` (:64) | close: ⊇ only |
| minor: copies' colour | `GC.Gen.MarkPhase.Minor.minor_new_block_black` (:140), `GC.Gen.Promote.promote_object_recoloured` (:164) | close: mid-sweep colour depends on position |
| minor: others, inv | `MarkPhase.Minor.minor_keeps_block` (:123), `minor_keeps_marking_inv_with` (:101), `Incremental.minor_keeps_phase_shape` (:198) | exact per phase |
| minor: OutOfRoom | `GC.Gen.Promote.promote_object_oom` (:134) | close |
| barrier: SATB | `MarkPhase.Mutator.marking_write_barrier` (:206) | exact (storable values) |
| barrier: remembered set | `GC.Gen.Barrier.write_ref_table` (:139), `modify_ref_table` (:153), `initialize_ref_table` (:176) | exact |

**Missing in both:**
- `freed_words`, and "the free words grow exactly";
- `free_white` as a lemma;
- the minor's "promoted ⊆ `minor_live`" in this form;
- "o's words were free", per word.

### 7.5 Strong enough: broken components

Each is proved to violate the specification (`GC.Spec.Top.Broken`), on a
concrete heap:

| Broken component | Rejected by | Lemma |
|---|---|---|
| Allocator handing out a block in use | `alloc_ok` (o's words were free) | `bad_inuse_rejected` |
| Allocator whose room is always false | `nontrivial` only: it **meets** `allocator_ok` (`bad_noroom_meets_allocator_ok`), so without `nontrivial` it would be accepted | `bad_noroom_rejected` |
| Sweep freeing a black object | `sweep_ok` (black stays in use) | `bad_black_rejected` |
| Sweep re-sweeping swept memory (frees the white survivors behind it) | `sweep_ok` (outside the region unchanged) | `bad_resweep_rejected` |
| Mutator setting a root to a garbage object | `mutator_ok` (`value_ok`: not reachable). The prompt's snapshot reading **accepts** it (`bad_root_accepted_by_snapshot_reading`, the garbage object being in the snapshot): gap G1 | `bad_root_rejected` |
| Minor collection skipping the remembered slots | `minor_ok` (exactly the live young objects) | `bad_norem_rejected` |
| Mark not greying old objects held only by young objects | `mark_ok` (outside_refs darkened) | `bad_roots_only_rejected` |
| Minor collection always reporting OutOfRoom | `minor_ok` (`oor_justified`): accepted by the prompt's "OutOfRoom: the run stops", gap G3 | `bad_oor_rejected` |
| Barrier not remembering a Fill's young pointers | `barrier_ok` (`binit`): gap G10 | `bad_init_rejected` |

### 7.6 Non-vacuity

`GC.Spec.Top.Vacuity` proves two concrete runs of the toy collector (heap of
12 words, nursery of 4), one per style. For each run it proves every
hypothesis of `gc_correct` and of `gc_correct_local`:

- `vacuity_sequential`: `components_ok tc ∧ run_ok tc Sequential … ∧ run_hyps …`.
- `vacuity_incremental`: the same for `Incremental`.

The two runs:
- **Shared prefix.**
  - A (root), B (A.0 = B) and C are allocated.
  - Young Y is allocated (Y.0 = A, then Y.0 = B).
  - The roots are cut to {A}.
- **Sequential.** A full cycle:
  - start;
  - two slices;
  - hand-over;
  - three sweep steps, in which C is freed;
  - end.

  Then a minor collection.
- **Incremental.** The same, with mutator events interleaved:
  - while marking: an allocation (D, black), and an overwrite of A.0 that
    goes through the barrier;
  - while sweeping: an allocation (E, white, at or above the hand-over
    cursor), a write, and a root change.

Each event's obligations (enabled, style, `mutator_ok`) are checked on the
concrete configurations with `assert_nbe`, which is normalisation by
evaluation. Plain `assert_norm` re-evaluates the heap closures once per use,
which is exponential in the number of mark slices (37 s for the hand-over,
then worse). Reachability witnesses are built as terms (`RBase`, `YRoot`).
The step contracts follow from `toy_components_ok` (`hyps_of_ok`).

The non-triviality lemmas are:
- `every_event_occurs`: all ten events occur in each run.
- `incremental_interleaves`: the mutator events of the incremental run
  happen during marking and during sweeping.
- `c_unreachable_at_start`: at the cycle's start there is a root; A and B
  are reachable (B only through a field and the young object); C is in use
  and unreachable.

**Pages.** No run, because there is no abstraction function from the
byte-level heap (G17). The existing page witnesses (`Cycle.CarriedVacuity`,
`MinorVacuity{,2}`, `IncrVacuity`) are runs of the byte-level cycle, not of
this specification.

### 7.7 Gaps found, and how the specification was changed

| | Gap in the specification as first written | Found by | Fix |
|---|---|---|---|
| G1 | `mutator_ok` allowed values in `snapshot_k ∪ allocated_k`. A program could then resurrect an object that was dropped during cycle k: it is unreachable at some point, but reachable at `s_{k+1}`, so (3c) is false. In Idle the clause was undefined (no snapshot). | broken mutator (5): the snapshot reading accepts it | Values, roots and targets must be **reachable now** (`value_ok`). This is what OCaml's type safety gives: a program holds no pointer to an unreachable object. |
| G2 | (3d) "never promotes an unreachable young object" is false for any remembered-set minor collection. A stale slot of a garbage major object keeps its young target alive. | writing (3d) against `minor_ok` | (3d) states: promotes only `minor_live` objects (reachable from roots ∪ remembered slots). Exact reachability would need the remembered set restricted to live objects, which no OCaml runtime does. |
| G3 | "OutOfRoom: the run stops" accepts a minor collection that always gives up | broken minor (8) | `oor_justified`: some order of live young objects makes `A.alloc` refuse one |
| G4 | `alloc_post` gives `inv` after the Fill, but nothing kept `inv` (or the in-use set) across the program's writes, the mark's recolouring or the minor collection's pointer rewrites | checking (1b)/(5) by hand | `inv_frame_at`, `inv_start_at`, `free_hd_at` |
| G5 | The mark is allocator-free. If a free block could be grey or black, `mark_done` would not give black = `snap ∪ allocd` | checking the mark's exactness | `free_white_at` (pages and first-fit: blue) |
| G6 | `sweep start` did not require every in-use object to be unswept. A pending object in "already swept" memory would never be freed, so (3a)/(3b) fail | checking (3b) | Clause added to `sweep_start_at` |
| G7 | `done ⇒ pending empty` does not give an all-white heap, which the next `mark_start` needs | checking cycle k+1 | `sweep_done_at` adds: every block white |
| G8 | A slice when nothing is grey, and a sweep step when done, were unconstrained | writing `enabled` | Only enabled when not done |
| G9 | "Each slice decreases a measure": a component-chosen measure says nothing if other events may increase it | writing (6) | Spec-defined measure (white-live, then grey-live, sets); (6) says no other event increases it |
| G10 | `barrier_ok` named only writes. The Fill of a new major object with young pointers (OCaml's `caml_initialize`) must also be remembered, or `rem_covers` fails at the next minor collection | broken barrier (9) | `binit` clause |
| G11 | `mutator_ok` did not stop a write over a closure's infix header, or the storing of one; either breaks `resolve` | writing `value_ok` | Excluded |
| G12 | "the overwritten value is darkened": blackening without scanning breaks the snapshot invariant | proving the toy mark | `darkened`: exactly white → grey |
| G13 | `alloc_ok`'s precondition "the partition" cannot be stated by the allocator, which does not see the snapshot | writing `alloc_at` | Dropped. The allocator's view of the partition (in use / free) is total by definition. |
| G14 | The prompt's "(6) if slices keep being scheduled" is a liveness property of infinite runs | writing (6) | Stated as strict decrease of finite measures plus non-increase by other events, plus `enabled` |
| G15 | The minor collection must not forward no-scan fields (bytes) | writing `minor_post` | `fwd_field` |

**Residual gaps** (not fixed in this stage):

- **G16 (partly fixed in §8.3; word level in §9.6). Allocation status mid-sweep.** Pages' `free_sw` and first-fit's
  `free_incremental` count unswept white blocks as free. Their step lemmas
  then say "the in-use set is unchanged". This specification's `free` is
  allocation status: a sweep step frees, and `freed_words` counts. To
  instantiate it, `free` must be "blue" for both, with their step lemmas
  restated. `freed_words`, and "free words grow exactly", are missing in
  both (§7.4 tables).
- **G17 (partly fixed in §8.2; the representation and its faithfulness in §9). No abstraction function** from the byte-level heap to this
  model. So neither pages nor first-fit is an instance yet, and there is no
  pages run here. The tables of §7.4 are the per-clause plan for those
  instances.
- **G18 (fixed in §8.1). `nontrivial` is weak.** It is one initial request. An allocator
  whose room holds only on the initial heap passes it. Only the
  per-allocator capacity lemma, which is not a generic clause, rules it
  out. A generic form would need "free space of its kind", which is per
  allocator by design.
- **G19. The mark and minor contracts are proved only for the toy.**
  akhil's mark and `Pages.Promote` meet them only "close" (§7.4: the ⊇
  direction of the promoted set, the measure over all blocks rather than
  live ones). The toy minor chooses its live set classically; it is a
  specification of Cheney's result, not of its scan.
- **G20. The theorem is not proved.** Clauses (1a)–(6) were checked by
  hand against the contracts while writing them; that check found G1–G15.
  The proof is the next stage.

### 7.8 How to check

**Trust.**
- No admit and no assume.
- The toy minor and some proofs use ulib's classical choice,
  `FStar.IndefiniteDescription`: `strong_excluded_middle` and
  `indefinite_description_ghost`. These are ghost functions.
- `assert_nbe` trusts F*'s normaliser, as `assert_norm` does.

The modules depend only on ulib. Each was checked from an empty cache,
without `--retry`, at `--z3seed 0`, `1` and `2`:

```
fstar.exe --cache_checked_modules --cache_dir <empty> --z3version 5.3.0 --z3seed N \
  --include mark-and-sweep/spec mark-and-sweep/spec/GC.Spec.Top.<M>.fst
```

| Module | Seed 0 | Seed 1 | Seed 2 |
|---|---|---|---|
| Heap, Iface, Run | 8 s | 7 s | 7 s |
| Toy | 101 s | 123 s | 99 s |
| ToyMark | 6 s | 6 s | 5 s |
| ToyMinor | 39 s | 35 s | 39 s |
| ToyComps | 1 s | 1 s | 1 s |
| Broken | 11 s | 12 s | 12 s |
| Vacuity | 8 s | 8 s | 9 s |

`GC.Spec.Top.Vacuity` and `GC.Spec.Top.Broken` are in `ROOT_MODULES`, so
`gmake verify` checks all nine. That is the only change outside the new
modules and this document.

---

## 8. G18, and the bridge to the byte-level heap (G17, G16): stage 2a

Specification work again: `gc_correct` is still not proved. The rules are
the same as in §7: no admit, no assume, rlimit at most 40, no `--retry`,
seeds 0–2 from empty caches. akhil's and the page modules are read-only.
Nothing is committed.

### 8.1 G18: non-triviality over every reachable state

**The change.**
- **A capacity condition per collector.** A collector `comps` now carries
  `fits : capacity k a.state`: the allocator's "enough free space of its
  kind" for a request of `sz` fields.
  - It is part of the specification, fixed per allocator, not chosen by
    the component:
    - first-fit: a free-list block of at least `sz + 1` words;
    - pages: a swept page of the class with a free slot, or an empty page,
      or a run of empty pages;
    - the toy: the free tail.
  - If each component chose its own condition, an allocator could declare
    "the initial heap" as its condition and pass.
- **`nontrivial c = fits_init c.a c.fits ∧ room_complete c`**:
  - `fits_init`: the condition holds on some initial heap, so it is not
    vacuous;
  - `room_complete`: for every style, every run allowed by `run_ok`, and
    every state of that run (through every event: allocations, the
    program's writes and root changes, mark slices, minor collections,
    sweep steps), room holds whenever the condition does.
- **Where it sits.** `nontrivial c` is a conjunct of `components_ok`. It is
  no longer in `run_hyps`, because it is not a correctness hypothesis.

**Validation.**

| | Result | Lemma |
|---|---|---|
| Toy | meets it: `toy_fits` is "a free block at the cursor reaching the end of the heap, with at least `sz + 1` words", and room holds whenever it does | `toy_collector_nontrivial`, `toy_fits_room`, `toy_fits_init` |
| Allocator with room only on the initial heap (`bad_once`) | meets `allocator_ok` (`bad_once_meets_allocator_ok`); passes the old check, room on some initial heap (`bad_once_initial_room`); **rejected**: a one-allocation run reaches a state where the tail has room for one field and the allocator refuses | `bad_once_rejected` |
| Allocator with room always false (`bad_noroom`) | rejected at the initial state of the empty run | `bad_noroom_rejected` |

**Residual.** The capacity condition is per allocator, so its adequacy is
reviewed, not checked. A collector could still declare a narrow condition.
What is checked is that room never fails while the declared condition
holds, in any reachable state.

### 8.2 The model gains `Blue`; the abstraction function (G17, 2a)

**Blue in the model.** The byte heap marks free blocks blue, and pages and
first-fit read free status from the header. The model's colours are now
`White | Grey | Black | Blue`, and the abstraction keeps blue. Clauses that
said "white" for free blocks now say "not grey or black" (`dark`):

- `free_white_at`: a free block is not dark, and a blue block is free.
- `inv_frame_rel`: a colour change is to a dark colour, while marking, on a
  block in use.
- `tricolour`: every dark block is in the snapshot or allocated.
- `mark_start_at`:
  - requires: no dark block, and every reachable object is a white block;
  - ensures: outside_refs become dark.
- `sweep_done_at`: no block is dark.

The toy keeps white free blocks; its invariant adds "never blue". Every
earlier result is re-proved unchanged, including the vacuity runs and all
the broken components.

**`GC.Spec.Top.Abs`** (`abs : heap -> mheap`):

- **Words and blocks.**
  - Model word `m` is the byte word at `zero_addr + 8m`. The model has
    `(heap_size - zero_addr)/8` words.
  - A block starts at `m` exactly when the heap walk from `zero_addr` lands
    there and can step (`GC.Spec.Walk.reaches`, `can_step`). These are
    total, so the model's header function is total.
- **Headers.** The decoded header: wosize, tag, colour (blue kept).
- **Values.**
  - an `is_pointer` word becomes a major pointer to the model address of
    that object's header;
  - a word whose low byte is the infix tag becomes `VInfix (wosize)`, its
    offset in words from the closure, as in OCaml's `Infix_offset`;
  - any other word becomes bytes.

The lemmas, all proved:

| Lemma | Statement |
|---|---|
| `abs_is_block` | a model block at `m` ⇔ `obj_of m ∈ objects zero_addr g` |
| `abs_header` | the model's wosize, tag and colour are the object's `wosize_of_object`, `tag_of_object`, `color_of_object` |
| `abs_blue` | model blue ⇔ `is_blue` |
| `abs_field` | field `i` of the model block is the abstraction of the byte word `i` past the object |
| `abs_tiled` | if the walk reaches `heap_size`, the model is tiled (blocks in bounds, every word covered, no overlap) |
| `abs_well_formed` | tiled, plus `no_infix_block`, gives `well_formed` |

For pages, the walk reaches `heap_size` in every page state
(`TailWalk.shape_walk_end`, from `pages_ok_sw`).

### 8.3 The page sweep with "free" meaning blue (G16, 2a)

**`GC.Spec.Top.PagesFree`**:

- `free_true = free_stw`: blue.
- **`step_frees_white`**:
  - **requires:** `pages_ok_sw g st`, and page `p` heads an unswept pool
    page or large run.
  - **ensures:** after `SweepAll.step g st p`, a block is in use (not blue)
    exactly when it was in use and was not a white block of the step's unit
    `[page_base p, page_base (p + span))`. Nothing else changes status.
  - This is the restatement. The page modules' `step_sw` says "the in-use
    set is unchanged" because `free_sw` counts unswept white blocks as free.
- **`freed_words_of g pm p`**: the words, headers included, of the white
  in-use blocks of the unit before the step. `freed_words_counts`: those
  blocks are exactly the ones the step frees.
- **`abs_in_use`**: through the abstraction, a model block is in use
  exactly when it is not blue.

The unit's facts (`MidSweepStep.swept_unit`) were needed and are not
exported by `step_sw`; they are only asserted inside `pool_step_sw` and
`run_step_sw`. `pool_unit` and `run_unit` derive them again with the same
steps from the same exported lemmas. The page modules are not edited.

**Facts learned from the page sweep:**
- **A step re-lays out free space inside its unit.** A dead slot merges
  with its filler, an empty page becomes one blue block, and a run's dead
  stretches coalesce. Its free-list links overwrite the first field of free
  blocks.
  - The sweep contract allows this: it constrains blocks in use and free
    words, not the shape of free blocks.
  - A word-level "free words grow exactly" lemma has to go through the
    tiling of both heaps (both walks reach `heap_size`). It is not done.
    Only the block-level form, `step_frees_white`, is.
- **Unswept is page-level** (`G.uw`). For pages, the model's
  `unswept p o` is "the page of `o` is unswept", with the page map as the
  sweep's progress.

### 8.4 Open for 2b, with a decision needed

**The instance shape (decision).** The specification's components act on
model heaps. The page functions act on byte heaps, and `abs` is not
invertible: it drops the non-offset bits of infix headers. Two ways
forward:

- **(a) Recommended. Make the specification generic in the heap type.**
  - A collector carries its own heap type `H` and `abs : H -> mheap`.
  - Its components act on `H`, and the mutator's writes and Fill are
    functions on `H` that commute with `abs`.
  - The contracts are stated through `abs`.
  - The toy instance is `H = mheap`, `abs = id`. Pages is `H = heap`, with
    the page functions as they are.
  - Cost: a refactor of `Iface` and `Run` and the toy proofs (about one
    day). Then the pages clauses follow §7.4's table.
- **(b) Keep the model heap and prove a simulation.** Byte-level page runs
  abstract to model runs that meet the contracts. The components on the
  model would only be relations, so the instance is not a component
  record. That is heavier, and it does not give a reusable pages
  component.

**Also open for 2b:**
- The pointer and edge correspondence through `abs` (`resolve` against
  `resolve_object`, `major_edge` against `points_to`). It needs
  `interior_pointers_valid`.
- The abstraction of the nursery and young pointers.
- The word-level freed-words lemma.
- The clause-by-clause pages instance.
- A pages run.

### 8.5 Files and checks (stage 2a)

- **New modules:**
  - `mark-and-sweep/spec/GC.Spec.Top.Abs.fst`
  - `mark-and-sweep/spec/GC.Spec.Top.PagesFree.fst`
- **Changed modules:** `GC.Spec.Top.{Heap,Iface,Run,Toy,ToyMark,ToyComps,Broken,Vacuity}`.
- **Checks:** every module checked from fresh caches at seeds 0, 1 and 2
  without `--retry`. The byte-level dependencies' `.checked` files were
  copied from the repository's `_cache`.

| Module | Seed 0 | Seed 1 | Seed 2 |
|---|---|---|---|
| Heap, Iface, Run | 5 s | 4 s | 5 s |
| Toy | 118 s | 119 s | 105 s |
| ToyMark, ToyMinor | 40 s | 43 s | 44 s |
| ToyComps, Broken | 25 s | 24 s | 24 s |
| Vacuity | 8 s | 7 s | 10 s |
| Abs | 6 s | 7 s | 7 s |
| PagesFree | 21 s | 20 s | 21 s |

`GC.Spec.Top.PagesFree`, which pulls in `Abs`, is added to `ROOT_MODULES`.

## 9. Generic in the heap: representation relations and faithfulness (stage 2b, first part)

The decision of §8.4 was option (a), adjusted to follow McCreight, Shao,
Lin and Li, "A General Framework for Certifying Garbage Collectors and
Their Mutators" (PLDI 2007). Each collector brings its own heap type. Its
link to the model is a **representation relation**, not a function, and
every contract is lifted through that relation. This section covers the
refactor and the faithfulness conditions. It stops at the checkpoint before
the clause-by-clause pages proofs.

### 9.1 The shape

- **`GC.Spec.Top.Rep`.** A collector's heaps are a major heap type `t` and a
  nursery type `yt`. Their `rep t yt` holds:
  - `repr m h`: model heap `m` represents concrete heap `h`; likewise
    `yrepr` for the nursery;
  - the instance's own **reads**: `rsize`, `rhd h o` (the header at `o`, if a
    block starts there) and `read h o i` (field `i` of the block at `o`);
    the same for the nursery;
  - its sizes (`size_ok`, `ysize_ok`), the words a field can hold
    (`storable`), and the largest young object (`ymax`);
  - the program's nursery operations `yinit`, `yalloc`, `ywrite` and
    `yreset`.
- **Lifting** (`lifted`, `forall_repr`, `forall_repr2`, `some_repr`, and
  `forall_views` in `Iface`). Each contract is a named model contract (a
  precondition on the model heap, a guarantee relating it to the next one)
  wrapped in one of these:
  - a **precondition** holds of `h` when some model heap representing it
    satisfies it;
  - a **guarantee** holds when every model heap that represents the input
    and satisfies the precondition has a represented successor related to
    it by the guarantee;
  - where the model step is a function (the Fill, a store into the
    nursery), the guarantee is that its result represents the output:
    `r.repr (fill m o vs) h'`.
- **`GC.Spec.Top.Iface`.** The components act on `t` (and the minor
  collection and mark on `cworld t yt`).
  - The allocator's `free`, `inv` and `room` read the concrete heap.
  - `in_use a st h m o` takes the model heap that represents `h`.
- **`GC.Spec.Top.Run`.** A configuration holds the concrete heaps.
  - `views x w`: a model world represents it.
  - The conclusions read one of them, `vw x` (chosen classically), and
    `concl_point` says one exists. By faithfulness all of them agree on
    blocks, headers and fields (`repr_agree`), and reachability reads
    nothing else.
  - The mutator's obligations hold of `vw x`: a precondition holds when
    some represented state satisfies it.
  - `components_ok` adds `faithful c.r`. `gc_correct_local` assumes it.

### 9.2 Faithfulness

`faithful r = rich r /\ faithful_major r /\ faithful_young r`. The
specification fixes it; the instance does not choose it.

- **What is read is the model.** If `repr m h`, then `m` has an admissible
  size and the instance's reads of `h` are those of `m` (`reads_model`):
  - the same size;
  - the same header at every address (so the same blocks);
  - the same value in every field.

  So two model heaps that represent one concrete heap agree on blocks,
  headers and fields (`repr_agree`). A relation can hide only what the
  instance's reads never show.
- **Nothing missing.** Every `representable` model heap represents some
  concrete heap. Such a heap is well formed, of an admissible size, with
  every block having a field and every field storable.
- **The nursery.** The reads condition holds for the nursery too, and the
  program's operations are the model's, lifted:
  - `yinit` represents `empty_heap n`;
  - `ywrite` represents `set_field`;
  - `yreset` represents the empty nursery;
  - `yalloc` returns an address with room (`young_free`) and a nursery
    represented by `young_alloc`. It fails only when `sz > ymax` or no
    address has room.
- **`rich`.** The instance stores at least what OCaml puts in a field:
  - every odd word (immediates, and infix headers);
  - a pointer to every block of the major heap and of the nursery;
  - at least one size of each heap, and `ymax ≥ 1`.

**Rejected.** Each of these representation relations relates every heap to
the empty heap:
- `Broken.bad_rep_rejected`, on the toy's heaps;
- `ByteRep.bad_byte_rep_rejected`, on the byte heap.

Both fail "nothing missing": a well-formed heap with one block is
represented by no heap. Under such a relation every lifted contract would
be about a heap with no block, and so would say nothing.

### 9.3 Instances

**The toy (`GC.Spec.Top.ToyRep`, `GC.Spec.Top.IdRep`).**
- The relation is equality, and the reads are the model's.
- The nursery allocates at the first address with room (`yfind`, which
  the runs compute).
- `toy_rep_faithful`.
- `IdRep`: for an equality relation, each lifted form is the model
  contract at the heap itself: `lifted_id`, `forall_repr_id`,
  `forall_repr2_id`, `some_repr_id`, `forall_views_id`, `alloc_fold_id`.
  The toy components keep their proofs on model heaps and are lifted by
  these lemmas. The broken components are rejected through them.

**The byte heap (`GC.Spec.Top.{Word,Abs,Young,ByteRep}`): `byte_rep_faithful`.**

- **Words (`Word`).** A 64-bit word is read as follows:
  - a major pointer when `is_pointer`; its model address is that of the
    object's header;
  - a young pointer when it is an aligned nursery offset past a header.
    `GC.Gen.Base` reads such words the same way (`to_minor_offset`,
    `is_minor_addr`; `absv_young`, `young_is_minor`);
  - otherwise a word of bytes, kept whole.

  On the words it produces, the reading has an inverse (`absv_concv`).
  Headers decode and encode exactly (`abs_hdr_enc`).
- **The major heap (`Abs`).**
  - `brepr m g`: `m` agrees with the heap read by the walk from
    `zero_addr`. Bytes below `zero_addr`, and the body of a header word,
    are not described.
  - Blocks are `objects zero_addr g` (`abs_is_block`).
  - Headers are `wosize_of_object`, `tag_of_object` and `color_of_object`
    (`abs_header`), and blue is `is_blue` (`abs_blue`).
  - Field `i` is the word at `obj + 8 i` (`abs_field`), and the reads are
    those of every represented heap (`brepr_reads`).
  - A model major pointer is exactly an `is_pointer` word (`absv_major`).
  - A pointer resolves the same way in both readings:
    `resolve_block_bytes` for a block, and `resolve_infix_bytes` for an
    infix header, which gives the same closure as
    `GC.Spec.Object.resolve_object`.
  - **Nothing missing.** `conc m` is the byte heap whose words are the
    model's (`Seq.init` over bytes), and `conc_repr` shows it represents
    `m`. The proof shows the walk lands exactly on the model's blocks
    (`rep_walk`, `rep_on_walk`).
- **The nursery (`Young`)** is GC.Gen.MinorHeap's `minor_state`.
  - A block starts where the walk from 0 to the bump pointer lands (`yat`).
  - `yrepr m ms`: that walk is well formed, and `m` agrees with the
    nursery's reading.
  - The operations:
    - `yinit` is `minor_init` of a zeroed nursery;
    - `yreset` is `minor_reset`;
    - `ywrite` is `minor_write_word` at the field;
    - `yalloc` bump-allocates a white header and the fields, for objects
      up to `max_young_wosize`.
  - Each operation is proved lifted (`yinit_ok'`, `ywrite_ok'`,
    `yalloc_free`, `yalloc_repr`, `yalloc_none`, `yreset_ok'`).
  - The walk's positions are exactly GC.Gen.MinorHeap's `minor_objects`,
    and the walk gives `minor_wf` (`young_objects`).
  - A young pointer resolves as `resolve_minor` does, through infix
    headers included (`young_resolve`).

### 9.4 Infix headers are words

Gap **G21** (fixed). The model had a value `VInfix k`, which was wrong in
two ways:
- the abstraction dropped the infix header's colour bits;
- reading a word by its bits misread OCaml integers whose low byte is 249
  (for example, the integer 124 is the word 249) as infix headers.

The fix: `value` is now `VInt | VPtr`, and an infix header is a word of
bytes (`VInt`). `resolve` reads a word as an infix header only when a
pointer points at it (`infix_hdr`), which is how OCaml reads it.
- `fill_ok` needs no closure clause.
- The write obligation is "not over a word that reads as an infix header".
- Nothing is dropped, so the byte reading is lossless on what it produces.

### 9.5 The mutator reads

`ERead p i` loads field `i` of the object `p` points to (major or young)
into a new root, through the instance's own `read` or `yread`.
- Obligation: the object is a block, reachable, and `i` is in range.
- Conclusion (`concl_step`): the value read is the model's field.
- Both vacuity runs contain a read (events 15 and 21), and
  `every_event_occurs` checks for it.

### 9.6 The word-level freed-words lemma

`PagesFree.step_frees_words`: `SweepAll.step` on an unswept pool page or
large run.
- Inside its unit, a byte is covered by a blue block after the step
  exactly when, before it, it was covered by a blue block (free) or a
  white block (freed).
- Outside the unit, the words are unchanged (`unit_step`).
- The proof uses, inside the unit:
  - the walk's covering and uniqueness (`cover_exists`, `cover_unique`);
  - every non-blue block after the step is a black block whitened in
    place;
  - every black block survives;
  - nothing is grey.

So the free words grow by exactly the words of the white blocks.
`freed_words_of` is the sum of the sizes of those blocks.

What remains for the instance (2b) is reindexing that sum. It must become
the model's `sum size (swept_words …)`, which is a sum over model
addresses rather than over the `objects` sequence.

### 9.7 Gaps found by the refactor

| | Gap | Fix |
|---|---|---|
| G21 | Infix headers as a separate value: lossy, and misreads integers (§9.4) | Infix headers are words |
| G22 | `EYoungAlloc o …` let the program choose the address. A bump nursery (OCaml's, GC.Gen.MinorHeap's) cannot place an object anywhere | The representation's `yalloc` chooses; it fails only without room |
| G23 | Contracts used model-heap equality (`h' == fill h o vs`, and the store fixing every word, header bodies included) | Functional steps: `repr (op m) h'`. The store fixes field words only |
| G24 | `init_at` for every size `n`; a byte heap has one size | `size_ok`/`ysize_ok`; `run_ok` requires them |
| G25 | The program could store any value, but a concrete heap holds words | `storable` in the mutator's obligations, with the `rich` lower bound |
| G26 | `oor_justified` folded `fill` on the model; with concrete heaps that is not a heap | `alloc_fold` goes through the relation (`some_model`, `some_heap`) |
| G27 | Nothing tied the model to the concrete heap a component returns | Every guarantee gives a represented successor; faithfulness ties the representation to the instance's reads |

**Residual.**
- GC.Gen.MinorHeap's `minor_alloc_spec` writes its header with
  `make_minor_header`, which its interface does not expose. `yalloc`
  writes the white header itself. That the two words are equal is not
  proved.
- The instance's reads are its own declaration. That they are the reads
  the verified implementation performs holds by construction for the byte
  heap (`read_word` at `obj + 8 i`; GC.Gen.MinorHeap's `minor_read_word`).
  It is not a theorem of the generic specification.

### 9.8 How this relates to McCreight et al. (PLDI 2007)

**Adopted:**
- **A representation relation** between the abstract state and each
  implementation's concrete state, which need not be a function (§9.1).
- **Abstract specifications of the operations.** The mutator's
  operations (allocate, read, write, root changes) and every collector
  component are specified on the abstract heap.
- **Lifting the contracts through the relation.** A precondition holds if
  some represented abstract state satisfies it. A guarantee holds if every
  represented abstract state has a represented successor related to it.
- **gcStep-style coercion.** A collector step (mark slice, sweep step,
  minor collection) may change the concrete heap freely. It is constrained
  only by a represented successor and the step's guarantee. The program
  sees the abstract state only (its reads are the model's).

**Beyond the paper's framework:**
- **Liveness.** The conclusions go past safety:
  - the partition of words (5);
  - what a cycle frees: exactly what a stop-the-world collection at its
    start frees (3a), (3b), (4);
  - anything unreachable during cycle k is freed by the end of cycle k+1
    (3c);
  - strictly decreasing measures for marking and sweeping (6);
  - non-triviality of allocation: room holds wherever the allocator's
    capacity condition does, in every state a run reaches.
- **A pluggable allocator.**
  - The allocator is a component with its own state and invariant.
  - Allocation status belongs to the allocator.
  - The sweep frees, and counts what it frees (`freed_words`).
  - The specification fixes a capacity condition per allocator.
- **Generational collection.** It has a nursery with its own
  representation and operations, a remembered set, and a write barrier
  (including the Fill of a new object). Promotion goes through the
  allocator, forwarding infix pointers, with `OutOfRoom` justified.
- **Incremental collection.** Snapshot-at-the-beginning marking with an
  allocation colour rule, and incremental sweeping. Allocation runs
  during both.
- **Faithfulness.** The paper takes the representation as given. Here
  every instance proves that its reads are the model's, that nothing
  representable is missing, and that its nursery operations are the
  model's. A degenerate relation is rejected (§9.2).

### 9.9 Files and checks

- **New modules** (`mark-and-sweep/spec/`): `GC.Spec.Top.Rep`, `IdRep`,
  `ToyRep`, `Word`, `Young`, `ByteRep`.
- **Rewritten:** `Abs` (the byte relation, reads, pointer correspondence,
  surjectivity).
- **Changed:** `Heap`, `Iface`, `Run`, `Toy`, `ToyMark`, `ToyMinor`,
  `ToyComps`, `Broken`, `Vacuity`, `PagesFree`.
- `ByteRep` is added to `ROOT_MODULES`.
- **Rules:** no admits and no `assume`; local rlimits ≤ 40.
- **Checks:** every module checked from a fresh cache (copied from the
  repository's `_cache`, without `GC.Spec.Top.*`) at seeds 0, 1 and 2,
  without `--retry`:

| Module | Seed 0 | Seed 1 | Seed 2 |
|---|---|---|---|
| Heap, Rep, Iface, Run, IdRep, ToyRep | 13 s | 13 s | 12 s |
| Toy | 87 s | 89 s | 88 s |
| ToyMark, ToyMinor, ToyComps | 40 s | 48 s | 39 s |
| Broken | 58 s | 56 s | 57 s |
| Vacuity | 11 s | 12 s | 11 s |
| Word, Abs | 24 s | 26 s | 23 s |
| Young | 49 s | 72 s | 54 s |
| ByteRep | 2 s | 2 s | 2 s |
| PagesFree | 22 s | 16 s | 22 s |

One seed-1 timeout, in `ToyMinor.ps_use` (a chain of equivalences made
heavier by the refactor), was found by these runs and fixed by stating the
links one by one.

## 10. The page allocator and sweep as an instance (stage 2b, second part)

The page allocator and page sweep of `GC.Spec.Pages.*` (incremental mode,
plan §28) are proved to meet every clause of the allocator and sweep
contracts, over the byte representation. The page modules are called
unchanged, and akhil's modules are not touched. Worktree `pgc-plug`, branch
`sheera/gc-plug`.

### 10.1 The components

- **Allocator** `PagesAlloc.pa`:
  - `alloc` is `AllocTag.alloc_tag` in the phase's colour, from the phase's
    page invariant `MidSweepAlloc.inv_sw`;
  - `free` is "blue", read from the header;
  - `room` is "`Alloc.alloc` succeeds";
  - the state is the page state plus the bytes below `zero_addr`;
  - the progress of the sweep is the page map and a cursor, and a model
    word is unswept when its page is (`Graft.uw`).
- **Bytes below `zero_addr`.** The representation does not read them, but
  the page invariants are stated on the whole heap. So the allocator keeps
  them in its state and runs on `set_low g lo` (`Top.Low`). The clauses
  that quantify over every represented heap (the invariant after the Fill,
  the frame) then need no byte-frame lemma for the page operations.
- **Sweep** `PagesSweep.psweep`:
  - `start` is `StartSweep.start_sweep`, with the cursor at 0;
  - a step sweeps the next unswept unit (pool page or large run) at or
    after the cursor, with `SweepAll.step`. This is `Incr.slice_from` with
    a budget of one unit;
  - `done` means every page is swept.

### 10.2 Clause by clause

| Clause | Proof | Page lemmas used |
|---|---|---|
| `init_at` | `PagesInst.init_ok` | `Alloc.init_alloc_pre`, `Init.init_all_blue`, `Cycle.State.ok_walk` |
| `free_hd_at` | `free_hd_ok` | (blue is read from the header) |
| `alloc_at`: room, header, colour | `PagesInst.alloc_m`, `PagesAllocOk.new_block`, `colour_ok` | `AllocTagOk.alloc_tag_marking`/`_sweeping`, `Promote.Idle.idle_sw`/`idle_is_sweeping`, `AllocTag.alloc_col_tag_wz` |
| o's words were free (per word) | `PagesAllocOk.words_free` | from tiling and `others_unchanged` |
| only o comes into use | `use_rel` | `NewOnly.new_only` (via `MidSweep.alloc_facts` mid-sweep), header rewrite at the same size |
| other blocks unchanged | `kept_block` | `others_unchanged` |
| well formed after | `wf_after` | the heap with the new fields cleared meets the invariant; `Fill.obj_same`, `Cycle.State.fill_back` |
| invariant after the Fill | `PagesAllocOk.fill_inv`, `PagesInst.fill_m` | `AllocTag.fields_written_away` of every phase |
| `inv_frame_at` | `PagesFrame.frame_ok` | `Cycle.Write.write_idle`/`write_mark_inv`/`write_sw`, `MarkPhase.mark_inv_recolour`, word by word |
| `inv_start_at`, `free_white_at` | `inv_start_ok`, `free_white_ok` | `AllocPhase.mc_of_ok` |
| sweep start | `PagesSweep.start_m` | `Allocator.start_ready`, `MidSweepStep.sw_start`/`start_unswept`, `Wf.wfh_old_parts_one`; tricolour from the model (`tri_of_dark`) |
| step: progress | `PagesStepOk.clause_progress` | `MidSweepStep.swept_unit` (`PagesFree.pool_unit`/`run_unit`) |
| step: white freed, black whitened, outside kept | `clause_blocks` | `PagesFree.step_frees_white`, `SweepUnits.unit_ok`, `MidSweepStep.unit_obj_out` |
| step: free words exactly | `clause_words` | `PagesFree.step_frees_words`, read in the model (`PagesStep.covered_iff`) |
| step: `freed_words` | `clause_freed` | `PagesFree.freed_words_of`, reindexed (`PagesFreed.freed_reindex`) |
| step: invariant, cursor | `clause_inv` | `MidSweepStep.step_sw`, `Incr.cursor_step` |
| sweep done | `PagesSweep.done_m` | `MidSweepStep.sw_end`, `Darken.idle_white` |
| capacity | `PagesFits.pfits_room`, `pfits_init` | `Allocator.alloc_no_fit`, `MidSweepAlloc.alloc_sw_ok` |

The results are `PagesFrame.pages_allocator_ok : allocator_ok byte_rep pa`,
`PagesStepOk.pages_sweep_ok : sweep_ok byte_rep psweep`, and
`PagesFits.pfits_room` / `pfits_init` (the two halves of `nontrivial` for
the allocator).

**The freed-words sum.** The page sweep counts freed words over the objects
of the walk, a sequence. The model counts them over addresses.
`PagesFreed.freed_reindex` proves the two are equal. The walk's objects are
distinct (`HeapModel.objects_is_vertex_set`), and each object is the block
at its model address. Summing over a distinct sequence equals summing an
indicator over addresses.

### 10.3 Gaps found, and how the specification was changed

| # | Gap | How it showed | Change |
|---|---|---|---|
| G28 | The frame relation and the Fill let the program store **any** value in a block in use. The pages invariant reads pointer fields (`no_pointer_to_blue`, `well_formed_heap`), so storing a pointer to a free block breaks it. `inv_frame` was false for pages. | `Cycle.Write` needs `program_write` (`storable` values) | `Iface.sound_value`: a stored major pointer resolves to a block the program may use (`live_target`). This is required in `inv_frame_rel` and for the Fill's values. The mutator's `value_ok` (reachable) implies it. |
| G29 | The program could write the fields of a closure. Pages forbids this (`program_write`: `~is_closure`). Infix headers live there. | `Cycle.Write` precondition | `Run.mutator_ok_w`: no write into a closure (OCaml closures are immutable). This replaces "the field written is not an infix header". `inv_frame_rel` asks the same. |
| G30 | Mid-sweep, the frame let the program write into a white block of an unswept page, which the sweep will free. Pages counts such a block as free (`free_sw`). | `Cycle.Write.write_sw` precondition | `live_target`: while sweeping, written blocks and pointer targets are not "white and unswept". `gc_correct` must show reachable objects are never such blocks. |
| G31 | The model's `resolve` accepted infix offsets `k = 1` and `k = wz`. The byte heap's `infix_addr_conds` rejects them: `k >= 2`, and the pointer is inside the closure. | pointer correspondence (`ByteFacts.ptr_resolve`) | `Heap.resolve`: `2 <= k < wz`. |
| G32 | The sweep's start assumed only "no grey block". The page sweep's mid-sweep invariant needs the mark's safety (`Mark.tri_color_invariant`: no black-to-white pointer). | `MidSweepStep.sw_start` precondition | `Iface.dark_closed` is added to `sweep_start_m`. It follows from tricolour plus closure at the end of marking. |
| G33 | The byte relation related many model heaps to one byte heap (`agree`), differing in words that are neither headers nor fields. Every lifted contract then had to be proved for each of them. | design of the run's components | `byte_rep` is now functional, model from concrete: `brepr m g = heq m (cabs g)`, with `cabs` the canonical reading, in which words outside fields read as 0. `Rep.representable` requires canonical heaps (`Rep.canonical`). The nursery is likewise (`Young.ycabs`). It is still a relation, and not invertible: the bytes below `zero_addr` are free. |
| G34 | The capacity condition is not vacuous only if there is a page. `n_pages` is a function of the abstract `heap_size`. | `pfits_init` | Stated under `n_pages > 0`, as the page modules' own witnesses assume their sizes (`big_enough`, `roomy`). |

### 10.4 Residuals

- **One unit per step.** A step sweeps one unit. Larger budgets (`Incr.slice_from` with `n > 1`) would need the clauses composed across units. That is not done.
- **The pages run is not built** (see 10.5).
- `gc_correct` is not proved (stage 3).

### 10.5 The pages run: what it needs

A run of `Run` needs a full `comps` record. For pages, the mark, the minor
collection and the barrier on the byte heap are not yet components.
Allocator and sweep are done. The run also needs every hypothesis at each
of its steps. What is missing:

- **Barrier on bytes.** A field write (plus darkening while marking, plus
  the remembered slot) and the Fill as byte writes, with
  `cabs (write g) = set_field (cabs g)` pointwise. Moderate.
- **Mark on bytes.** Recolour the headers to the colours the model mark
  chooses on the canonical reading. Its contract is then the toy's
  (`ToyMark`) moved through `heq`. The inductive predicates (`reach`,
  `wpath`) need transfer lemmas across pointwise-equal heaps.
  Alternatively: the page modules' own mark (`Pages.Cycle.Mark`), proved
  against the model tricolour. This is the user's choice.
- **Minor collection.** The page modules' promotion (`Pages.Promote.*`) as
  a component is a large instance of its own. The toy run collects with no
  young object reachable from roots or remembered slots. A minor collection
  that promotes nothing meets the contract at such a step, but that is a
  weak witness.
- **The run itself.** Page parameters and `heap_size` are abstract, so
  addresses and unit counts are not computable. Every event needs lemmas,
  under a size assumption like the page witnesses' `big_enough`. Because a
  step sweeps one unit, the number of `ESweep` events equals the number of
  units in use at hand-over. The run must fix it, for example by keeping
  every object in one pool page, which needs a class with enough slots: a
  further parameter assumption.

### 10.6 Files and checks

- **New modules** (`mark-and-sweep/spec/`): `GC.Spec.Top.Low`, `ByteFacts`,
  `PagesAlloc`, `PagesAllocOk`, `PagesInst`, `PagesFrame`, `PagesSweep`,
  `PagesStep`, `PagesFreed`, `PagesStepOk`, `PagesFits`.
- **Changed:** `Heap` (G31), `Rep` (`heq`, `canonical`, G33), `Abs` (`cabs`,
  functional `brepr`), `Young` (`ycabs`), `ByteRep` (canonical witness),
  `Iface` (G28, G30, G32), `Run` (G29), `Toy` (`tframe_gen`), `ToyMinor`,
  `Broken`, `Vacuity`.
- `PagesFrame`, `PagesStepOk` and `PagesFits` are added to `ROOT_MODULES`.
- **Rules:** no admits, no `assume`, local rlimits ≤ 40, akhil's modules
  untouched.
- **Checks:** fresh cache, seeds 0, 1 and 2, without `--retry`. See the
  table below.

| Module | Seed 0 | Seed 1 | Seed 2 |
|---|---|---|---|
| Heap | 2 s | 2 s | 2 s |
| Rep | 2 s | 2 s | 3 s |
| Word | 1 s | 2 s | 1 s |
| Abs | 23 s | 23 s | 23 s |
| Low | 3 s | 2 s | 2 s |
| ByteFacts | 8 s | 9 s | 9 s |
| Young | 50 s | 44 s | 55 s |
| ByteRep | 5 s | 5 s | 5 s |
| Iface | 2 s | 2 s | 2 s |
| IdRep | 1 s | 1 s | 1 s |
| ToyRep | 4 s | 5 s | 4 s |
| Toy | 93 s | 100 s | 87 s |
| ToyMark | 6 s | 6 s | 5 s |
| ToyMinor | 32 s | 35 s | 29 s |
| Run | 5 s | 5 s | 5 s |
| ToyComps | 2 s | 2 s | 2 s |
| Broken | 22 s | 22 s | 22 s |
| Vacuity | 12 s | 12 s | 11 s |
| PagesFree | 22 s | 22 s | 23 s |
| PagesAlloc | 4 s | 4 s | 3 s |
| PagesAllocOk | 32 s | 46 s | 70 s |
| PagesInst | 20 s | 24 s | 29 s |
| PagesFrame | 83 s | 79 s | 77 s |
| PagesSweep | 23 s | 24 s | 22 s |
| PagesStep | 34 s | 30 s | 29 s |
| PagesFreed | 3 s | 3 s | 3 s |
| PagesStepOk | 18 s | 16 s | 11 s |
| PagesFits | 2 s | 1 s | 2 s |

One seed-1 timeout (`PagesAllocOk.fill_written`) and one seed-2 timeout
(`PagesFreed.reindex`) were found by these runs and fixed by splitting the
steps; the table gives the times after the fix.

## 11. Stage 2b, part 3: the real components on the byte heap

The user's decisions (2026-11-22): the mark is akhil's incremental mark (the
one the pages-only cycle runs, `GC.Spec.Pages.Cycle.Mark`); the minor
collection is the generic promotion `GC.Spec.Pages.Promote` with its idle,
marking and sweeping instances; the barrier is akhil's write barrier.  None
depends on the allocator except the minor collection, which takes the
allocator's instance of the promotion.

### 11.1 The components

- **Barrier** (`GC.Spec.Top.ByteBarrier`, `byte_barrier_ok`): `bwrite` is
  `caml_modify` (akhil's `GB.modify_heap`): while marking the old value's
  target is darkened, then the word is written; the slot is remembered when
  the block is scannable and the value young.  `binit` writes the fields in
  order (`caml_initialize`).  `bwrite_marking_real`: wherever akhil's barrier
  runs (a body word of a scannable block in use, in a well-formed heap),
  `bwrite` is `GB.modify_heap`.  The proof reads the byte result as the toy
  barrier's model result (`GC.Spec.Top.ByteWrite`: a field write is
  `set_field`, a recolouring is `set_col`).
- **Mark** (`GC.Spec.Top.ByteMark`, `byte_mark_ok`): the start is akhil's
  root darkening (`MStart.darkened`) of the major pointers the model
  resolves, in the roots and in the nursery's fields; a slice takes the
  lowest grey block and makes akhil's moves on it (`S.scan_field` for each
  field, then `makeBlack`).  `bslice_moves`: under the slice's
  precondition, a slice is `S.mark_steps` from no partly scanned object back
  to none.  The proofs read the byte results as the toy mark's
  (`ToyMark.tmslice_with`, now stated for any grey block, and `tmstart`).
- **Minor collection** (`GC.Spec.Top.PagesMinor`, `PagesMinorOk.pages_minor_ok`):
  `Promote.promote` with the page allocator's instance for the phase
  (`PagesReplay.ptal`: `idle_tal`, `mark_tal`, `sw_tal`), on the page heap
  `gl h st`, forwarding the young pointers the model resolves among the
  roots and the remembered slots (`PagesLive.roots_of`).  It reports
  `OutOfRoom` exactly when the promotion refused a live object
  (`PromoteRun.wit`); otherwise it returns akhil's pointer update of the
  promoted heap (`Promote.collect`), the page state, the roots forwarded,
  and the forwarding map read on the model: the lookup in the list of
  promotions (young block, copy) the queue records (the contract asks for a
  total map; one computed from the promotion's ghost map would be ghost).
  - `PromoteRun` (any allocator of `Promote.contract`): along the loop the
    queue lists each forwarded object once, the heap and state are the
    replay of the queue's promotions, every queued object is live, and either
    some live object was refused after the first `k` promotions (`wit`) or
    every root and every field scanned is covered (`promote_done`).
  - `YoungInfix`: akhil's `minor_infix_wf` and `minor_wf` follow from the
    nursery's representation and the model conditions of G38.
  - `PromoteCopy`: `copy_fields` is the model's Fill of the copy with the
    young block's fields.
  - `Canon`: two byte heaps with the same tiled reading and the same low
    bytes are equal, so the page allocator does the same on every byte heap
    representing a model heap (what the contract's `alloc_fold` needs).
  - `PagesReplay`, `PagesQueue`: each promotion is an allocation of the page
    allocator component (`palloc`) and a Fill; `ri_step`, `ri_queue` carry,
    by the allocator contract at each allocation, the page invariant, the
    blocks in use (the old ones and the copies), the old blocks kept, each
    copy's header, colour, fields and free words, and the soundness of the
    nursery's major pointers.
  - `PagesOor`: a refused promotion after `k` queued ones makes the
    contract's `alloc_fold` over those young blocks and the refused one end
    in `None`: each byte heap `alloc_fold` picks has the replay's page heap
    (`Canon.same_gl`).  `PagesMinor.oor_ok` justifies `OutOfRoom`.
  - `PagesLive`: the roots are justified and liveness is closed under the
    fields the scan reads; `YoungInfix.young_resolve_back`: an address the
    bytes resolve to an object is one the model resolves.
  - `PromoteUpdate`, `PagesRw`: akhil's pointer update keeps blocks and
    headers and rewrites a field word exactly in a scannable block in use;
    the rewrite is the model's `fwdv` of the value when its young pointer
    was covered (`rw_ok`).
  - `PagesDone`, `PagesDone2`, `PagesMinorOk`: the `Done` post, clause by
    clause: the forwarding map is exactly the live young blocks, each once
    (completeness by induction on the model's tracing, from the closure of
    the promotion); the copies' headers, colours, free words and forwarded
    fields; the blocks in use; the old blocks' headers and, for those the
    program may use, forwarded fields (their young pointers are remembered
    slots, so roots); the roots; the page invariant after the update
    (`collect_inv`, read back from the instance); a well-formed reading.
- **The collector** (`GC.Spec.Top.PagesComps`): the record `pc` and
  `pages_components_ok : components_ok pc`, when there is a page
  (`n_pages > 0`, G34).

### 11.2 Gaps

- **G35 (barrier, darkening).** The contract's `darkened` is exact: only the
  model's `old_target` may turn grey.  akhil's `MM.darken` darkens through
  any word that looks like an infix header, which the model need not
  resolve (an int field with tag 249, a pointer into the middle of a block).
  The byte barrier darkens the block the model resolves the old value to;
  on akhil's heaps (his `modify_ok`) that is `MM.darken`'s target
  (`bwrite_marking_real`).
- **G36 (minor, young pointers into the major heap).** A promoted copy is a
  Fill of the allocator, whose invariant reads pointer fields (pages:
  `no_pointer_to_blue`).  `minor_pre` said nothing of the nursery's major
  pointers; it now requires them to be values the program may store
  (`young_sound`).  The promotion's own precondition is the same
  (`GenInv.minor_major_fields_not_free`).
- **G37 (minor, dead blocks).** `minor_post_done` asked every block in use
  to have its young pointers rewritten.  Mid-sweep the promotion (rightly)
  leaves the white blocks of unswept pages alone, which the sweep will free.
  The clause now asks it of the blocks the program may use
  (`live_target`); the other blocks in use keep their header.
- **G38 (minor, akhil's trust assumption on the nursery).** The promotion
  (like akhil's Cheney collection, and his pointer update, which it calls)
  assumes `minor_infix_wf`: every nursery word whose tag is the infix tag
  is the infix header of a closure.  Ordinary data breaks it: a field
  holding the OCaml int 124 is the word 249, which makes the next address
  look infix with offset 0; bytes past the bump pointer are not read by the
  model at all.  Two changes make it hold: (a) the nursery's representation
  records that the words past the bump pointer are zero (`Young.yok`; reset
  zeroes the nursery, allocation and writes stay below the bump pointer);
  (b) `minor_pre` requires that a young field reading as an infix header is
  one (`young_infix_ok`: in a closure, at its own offset, `2 <= k < wz`).
  (b) is akhil's assumption stated in the model; OCaml programs violate it,
  so the minor collection is proved only for nurseries without such words.
  Removing it needs a promotion and a pointer update that resolve only the
  addresses they follow.  **Decided (2026-11-22): removed, §12.**
- **G39 (minor, young pointers into major closures).** The promotion's
  precondition (akhil's `minor_major_fields_not_free`) takes each major
  pointer in a young field to be a block in use itself, not an interior
  pointer into a closure.  The model lets a young object point into a major
  closure (OCaml's mutually recursive closures do).  `young_sound` now also
  requires such pointers to be block starts.  Like G38(b), this is a
  restriction of the promotion, stated in the model.  **Decided
  (2026-11-22): removed, §12.**  PR #58 (akhil) then removed it upstream:
  `minor_major_fields_not_free` is stated of the block a field resolves
  to, and the promotion takes it (this branch's `major_targets` is gone).

### 11.3 Not done

- **The pages run** (both styles) is not built.  `pc` has every contract,
  so the run's hypotheses follow; what a run needs is the configurations
  themselves: with `heap_size` and the page parameters abstract, every
  allocation's address, every mark slice's grey block and every sweep
  step's unit is a symbolic computation through the page modules, about
  twenty events per style.
- **First-fit (2c)** is not started: its allocator and sweep as an instance
  over `byte_rep`, the minor collection with akhil's free-list allocator as
  a promotion allocator (`Promote.tal`, its `contract`), the same mark and
  barrier.
- G38(b) and G39: done in §12.

### 11.4 Checking

Every `GC.Spec.Top` module (47, in dependency order), each from a fresh
cache, without `--retry`, rlimits at most 40, no admits or assumes:

| Z3 seed | errors | warnings | total time | slowest module |
|---|---|---|---|---|
| 0 | 0 | 0 | 1313 s | `ByteMark`, 165 s |
| 1 | 0 | 0 | 1363 s | `ByteMark`, 142 s |
| 2 | 0 | 0 | 1374 s | `ByteMark`, 154 s |

### 11.5 Files

- **New** (`mark-and-sweep/spec/`): `GC.Spec.Top.ByteWrite`, `ByteBarrier`,
  `ByteMark`, `PromoteRun`, `YoungInfix`, `PromoteCopy`, `Canon`,
  `PagesReplay`, `PagesQueue`, `PagesOor`, `PagesLive`, `PagesMinor`,
  `PromoteUpdate`, `PagesFwd`, `PagesDone`, `PagesRw`, `PagesDone2`,
  `PagesMinorOk`, `PagesComps`.
- **Changed**: `Iface` (G36, G37, G38b, G39), `Young` (G38a), `ToyMark`
  (`tmslice_with_m`), `Broken` (the new preconditions on its witness),
  `PagesFrame` (`colorHeader_abs` moved to `ByteWrite`), `PagesSweep`
  (`resolve_cabs`, `field_to`, `field_model`, `target_model` moved to
  `ByteWrite`), `PagesStep` (opens `ByteWrite`), `Makefile`
  (`PagesComps` added to `ROOT_MODULES`).

## 12. Stage 2b, part 4: the promotion reads only what it follows

The user's decision (2026-11-22) on G38(b) and G39: replace akhil's two
assumptions on the nursery, in my promotion modules (akhil's read-only), by
conditions on what the collection follows; prove his imply mine; drop
`is_block` from `young_sound`; write the marking-phase lemma with the
nursery's references resolved; and witness both new cases.

### 12.1 What the collection reads

- It reads the word below an address only where it forwards that address:
  a root, or a value in a scanned field of a nursery object
  (`forward_one`).  An int is never aligned, so never forwarded; a major
  pointer is above the nursery, so never read as one of its addresses.
- It copies a major pointer, never follows it.  A copy is a Fill of the
  allocator, whose invariant asks of a field only what well-formedness
  does: the block it resolves to is in use, through a well-formed infix
  address (`I.field_ok_with`).

### 12.2 The conditions (`GC.Spec.Pages.Promote.Follow`)

- `infix_at ms a`: akhil's `minor_infix_wf` at one address.
- `follow_ok ms a`: if `a` reads as infix, `infix_at ms a`.
- `fields_follow ms`: every scanned field value of a nursery object is
  `follow_ok`; `roots_follow ms roots`: every root is.
- Major pointers in nursery fields: akhil's `minor_major_fields_not_free
  un ms g`, which PR #58 states of the block each resolves to (in use for
  `un`, with a well-formed infix address).  Before the merge of #58 this
  branch had its own `major_targets` for that; it is removed, and the
  promotion takes akhil's predicate.
- Bridges: `minor_infix_wf` gives `follow_ok` everywhere
  (`fields_of_infix_wf`, `roots_of_infix_wf`, `entries_of_infix_wf`).

### 12.3 The promotion

- `Loop`: `cpre_w a ms g0 st0 roots` and `ctx_w`, with the weak conditions.
  The loop keeps its own `finv`: the infix addresses it forwarded were
  followed safely (`entries_follow`, so the `entry` facts about an infix
  address need no global assumption), and its queue holds nursery objects.
  `copied_field_ok` shows a copied major pointer is `field_ok_with` and
  away from the new block through the block it resolves to
  (`old_target_wf`, `target_range`).  The loop lemmas take `follow_ok` of
  the address forwarded.
- `Collect`: `promoted_w`, `collect_inv_w`, `collect_blocks_w`,
  `collect_major_field_w`, `collect_target_w` from `cpre_w`; `new_src`,
  `promoted_wf_w`, `fwd_targets_w`, `infix_target_w` from the weak
  conditions.
- `Mark`: `mpre_mark_w` and the `_w` lemmas.  The marking invariant's
  lemma is one core, `m_keeps_marking_inv_core refs extra`, for any
  outside references `refs` holding the roots, `extra`, and what the
  nursery's major pointers resolve to (`nursery_in`).  Its instances:
  `m_keeps_marking_inv_r`, akhil's statement with his `outside_refs_of`
  (which since PR #58 names the block a nursery pointer resolves to;
  `nursery_in_refs`) under `mpre_mark_w`, and his `m_keeps_marking_inv_with`
  from it.
- `Idle`, `Sweep`: `ipre_w`/`i_facts_w`, `spre_w`/`s_facts_w`.
- Every earlier statement is kept with its signature, proved from the weak
  one through the bridges: `cpre`, `ctx`, `promote_step`,
  `forward_normal_keeps`, `forward_one_keeps`, `promote_linv`, `promoted`,
  `collect_*`, `infix_target`, `fwd_targets`, `promoted_wf`, `mpre_mark`,
  `m_*`, `i_facts`, `s_facts`.  The pages Pulse code and the cycle modules
  that use them (23 modules: `Promote.Sim`, `TwoPass`, `PulseVacuity`,
  `Cycle.*`, `GC.Impl.Pages.*`) are unchanged and verify.

### 12.4 The contract (`GC.Spec.Top.Iface`)

- `young_sound`: a major pointer in a young field is a value the program
  may store (resolves to a block it may use); `is_block` dropped (G39).
- `young_infix_ok` is gone.  In its place `young_follow_ok`: a young
  pointer in a young field whose target is a field word reading as an
  infix header is one the model resolves (`follow_at`).  It is about
  pointers only, and holds of every OCaml nursery: young pointers are never
  dangling.  A dangling young pointer to a word that is not infix-looking
  stays allowed, as before.  Stated at field words, so it is the same for
  every view of the nursery (`PagesMinor.yfollow_heq`).
- `minor_pre`: `... /\ young_sound /\ young_follow_ok` (was
  `young_infix_ok`).

### 12.5 The pages minor collection

- `YoungInfix.follow_one`: an address the model follows safely is one the
  bytes follow safely; `young_resolve_follow`: an address the bytes read
  as a genuine infix one (`infix_at`) is one the model resolves, to the
  block of its closure (`infix_closure`, `infix_model`).  The second is
  what `PagesRw.dangling` needs: a young pointer in an old block's
  remembered slot the model does not resolve has no entry, since an entry
  is only made for a followed address.
- `PagesLive.fields_follow_of`, `roots_follow_of`; `PagesMinor.mt_one`:
  a young field's major pointer resolves to a block in use for the
  instance (`ptr_resolve`, `live_in_use`); `ctx_start` gives `cpre_w`.
- `PromoteRun`: its state `sok` carries `entries_follow`; the loop lemmas
  take `follow_ok` of what they forward.
- `pages_minor_ok` and `pages_components_ok` verify under the new
  `minor_pre`.

### 12.6 Witnesses

- `GC.Spec.Pages.Promote.FollowWitness.accepted` (bytes, under
  `n_pages > 0`): a major heap with a closure `C` (wosize 3, tag 247) whose
  field 1 is an infix header of offset 2; a nursery with one object `A`
  (root) whose fields are the infix pointer `C + 16` and the word 249.
  `minor_wf`, `fields_follow`, `roots_follow` and
  `minor_major_fields_not_free free_stw` hold; `minor_infix_wf` fails (at
  `A + 16`, which reads as infix with offset 0).  Before PR #58 (akhil)
  `minor_major_fields_not_free` failed too (`C + 16` is infix, not in
  use); #58 states it of the block a field resolves to.  The allocator's invariant is not
  part of it: the heap is built directly, not by the page allocator.
- `GC.Spec.Top.FollowWitness.accepted` (model): a world whose live young
  block holds `Major 2` (an infix pointer into the closure at 0) and
  `VInt 249`; `minor_pre` holds with the toy allocator; `Major 2` is not a
  block and `VInt 249` reads as an infix header outside a closure (what
  the earlier conditions rejected).

### 12.7 Checking

From a fresh cache per seed: the changed promotion modules (`Follow`,
`Loop`, `Collect`, `Mark`, `Sweep`, `Idle`), the byte witness, and all 49
`GC.Spec.Top` modules without `--retry` at the seed; the 23 unchanged
downstream modules (`Promote.Sim`, `TwoPass`, `PulseVacuity`, `Cycle.*`,
`GC.Impl.Pages.*`) with the repository's flags (`--retry 3`,
`--z3refresh` for the Pulse code).  Rlimits at most 40, no admits or
assumes.

| Z3 seed | modules | errors | warnings | total time | slowest |
|---|---|---|---|---|---|
| 0 | 78 | 0 | 0 | 2490 s | `ByteMark`, 185 s |
| 1 | 78 | 0 | 0 | 2558 s | `Promote.Loop`, 188 s |
| 2 | 78 | 0 | 0 | 2535 s | `ByteMark`, 189 s |

Two fixes came from the seeds: `Mark.cut_edge` (a lemma of the marking
invariant's proof moved to the top level: an address bound timed out in
the larger context at seed 1) and `PagesDone.roots_mem_l`/`roots_mem_r`
(the word built inside the helper); each module and its dependents were
rechecked at the three seeds.

### 12.8 Files

- **New**: `GC.Spec.Pages.Promote.Follow`, `GC.Spec.Pages.Promote.FollowWitness`,
  `GC.Spec.Top.FollowWitness`.
- **Changed**: `GC.Spec.Pages.Promote.Loop`, `Collect`, `Mark`, `Idle`,
  `Sweep`; `GC.Spec.Top.Iface`, `YoungInfix`, `PromoteRun`, `PagesLive`,
  `PagesMinor`, `PagesRw`, `PagesDone`, `PagesMinorOk`, `Broken`;
  `Makefile` (the two witnesses added to `ROOT_MODULES`).

## 13. Stage 2c: first-fit as a second full instance

The user's request (2026-11-22): first-fit as a second full instance on the
same byte representation, swapping only the allocator and the sweep, with
the same barrier, mark and minor collection.  akhil's first-fit allocator
and fused sweep are called read-only; every instance proof is in my modules.
The runs and `gc_correct` are not built yet.

### 13.1 The components

- **Allocator** `FFAlloc.ffa`:
  - the state is the free-list head and the bytes below `zero_addr`
    (`ffst = { fp; lo }`); the allocator runs on `gl h s = set_low h s.lo`,
    as pages does;
  - `alloc` is akhil's `Allocator.Phase.alloc_at` at the phase
    (`gph`: Idle, Marking, `Sweeping c`), whose colour is
    `Phase.allocation_color`: black while marking, black at or after the
    sweep's cursor and white before it mid-sweep, white idle;
  - `free` is blue, read from the header (`fffree`); `room` is "the
    allocation succeeds" (`ffroom`; the tag and phase play no part,
    `FFInst.search_obj`);
  - the invariant (`FFWrite.fshape`) is, while marking, akhil's
    well-formedness, a dense walk, an ascending free list (`mshape`);
    mid-sweep at `c`, akhil's `sweep_inv_incremental` (`sshape`); idle, his
    sweep invariant at a finished cursor (`ishape`).  Each also says the
    walk reaches the end and every block in use has a field (`nz`, G40);
  - `init` is one blue block from `zero_addr` to the end, its link null
    (`FFAlloc.init_heap`, G41).
- **Sweep** `FFSweep.ffsweep`:
  - the progress is akhil's cursor; a block is unswept when its header is
    at or after it (`ffunswept c o = pos o >= c`);
  - `start` is `FusedSweep.sweep_start` (cursor at `zero_addr`);
  - a step is one `FusedSweep.sweep_step` from the derived state
    (`SweepPhase.Intrinsic.state_at`): one block, freed when white,
    whitened when black, merged with a free neighbour when blue; the words
    freed are the white block's, header included (`ffw`);
  - `done` is `SweepPhase.Intrinsic.sweep_done` (`c + 8 >= heap_size`).
- **Capacity** `FFFits.fffits`: the invariant, and a free-list cell
  (`FreeList.fl_cell`) of at least `sz + 1` words, header included.
- **Mark and barrier**: the pages collector's, unchanged (`ByteMark.bmark`,
  `ByteBarrier.bbarrier`).
- **Minor collection** `FFMinor.ffminor`: the same generic promotion
  (`GC.Spec.Pages.Promote`) and pointer update, with first-fit's promotion
  allocator `FFPromote.fftal ph`:
  - its state is the free-list head, its invariant `fshape ph`, its free
    akhil's at the phase (`FFAllocOk.ffree_of`: blue; mid-sweep also the
    white blocks after the cursor, pending free), as in his own minor
    collections (`GC.Gen.SweepPhase.Minor`);
  - the colour of a copy depends on its address (`ffcol`, G44), and is
    the colour rule on either side of the cursor (`FFPromote.col_rule`).

### 13.2 Mid-sweep free, restated

akhil's step statement (`FusedSweep.Step.sweep_inv_incremental_step`)
counts white blocks after the cursor as free (`free_incremental`), so for
him a step changes no block in use.  The contract's free is blue only, so a
step frees the white block at the cursor.  `FFSweepOk` restates it, as
`PagesFree` did for pages:

- `bstep`: akhil's facts of one step (`can_sweep`, the in-use equality,
  `same_block`, pending only shrinks), the heap from the new cursor on
  unchanged (`FFStep.step_front`, re-derived from his exported per-case
  statements `step_eq_black`/`_blue`/`_white`/`_merge`, G42), the walk to
  the end, `nz` after;
- the model clauses on the canonical readings: the cursor's block is the
  only block of the region (`region_one`); a black block there becomes
  white with its contents (`black_m`); a white one leaves use
  (`white_m`); every other block in use keeps its block (`kept_m`);
  nothing comes into use (`used_after`);
- free words, by tiling both readings (`words_white`, `words_kept`,
  `words_back`).  The sweep merges adjacent free blocks, so a free block
  can disappear into a larger one; the contract counts free words, not
  free blocks, so the merge is allowed and the proofs are per word;
- `freed_words`: the white block's words at the cursor are the model's
  sum (`freed_cur`, an indicator summed by `PagesFreed.sum_ind`).

### 13.3 Clause by clause: pages and first-fit

| Clause | Pages (§10, §11) | First-fit (this section) |
|---|---|---|
| State, progress | page state + low bytes; page map and cursor, unswept by page (`Graft.uw`) | free-list head + low bytes; akhil's cursor, unswept at or after it |
| Invariant | page invariant of the phase (`MidSweepAlloc.inv_sw`) | `fshape`: akhil's well-formedness, walk and ascending list (marking), `sweep_inv_incremental` (mid-sweep; idle at a finished cursor); plus `nz` (G40) |
| `init_at` | `PagesInst.init_ok` (all blue pages) | `FFInit.init_ok` (one blue block, own init, G41) |
| `free_hd_at` | blue from the header | `FFInst.free_hd_ok`, the same |
| `alloc_at`: room, header, colour | `PagesInst.alloc_m`, `colour_ok` | `FFInst.alloc_m`; `FFAllocOk.new_block` (header in `colour_at`, `colour_eq`) |
| o's words were free | `PagesAllocOk.words_free` (generic, by tiling) | `FFAllocOk.words_free`, the same argument |
| only o comes into use | `use_rel` (`NewOnly.new_only`) | `FFAllocOk.use_rel`, from `FFBytes.new_ok` (`alloc_at_obj_ne_excl`, `only_new_is_obj_out`) |
| other blocks unchanged | `kept_block` | `FFAllocOk.kept_block` |
| well formed after | `wf_after` | `FFAllocOk.wf_after` |
| invariant after the Fill | `fill_inv`, every phase's `fields_written_away` | `FFInst.fill_inv`: `FFFill.marking_fill` (colour-blind, G43), `sweep_fill` (akhil's `alloc_sweep_phase`, `fresh_close`), idle at a finished cursor |
| `inv_frame_at` | `PagesFrame.frame_ok` (`Cycle.Write`) | `FFFrame.frame_ok`: `FFWrite.write_phase` (akhil's `write_sweep_phase`; colour-blind while marking, G43), `recolour_marking` (`recolour_one`) |
| `inv_start_at`, `free_white_at` | `inv_start_ok`, `free_white_ok` | `FFInst.inv_start_ok` (idle is a finished sweep, so the marking shape), `free_white_ok` |
| Capacity | a free page, or a page of the class with a slot, or a run; under `n_pages > 0` (G34) | a free-list cell of `>= sz + 1` words; `fffits_room` (akhil's `Exact.alloc_spec_fits_succeeds`, `fl_ascending_exact`); `fffits_init` with no assumption |
| Sweep start | `PagesSweep.start_m` (`sw_start`, tricolour from `dark_closed`) | `FFSweep.start_m` (`sweep_inv_incremental_start`, `noGreyObjects` and `tri_color_invariant` read from the model) |
| Step granularity | one unit (pool page or large run) | one block |
| Step: progress | `clause_progress` | `FFSweepOk.clause_rest` (the cursor's block, `oc_region`) |
| Step: white freed, black whitened, outside kept | `clause_blocks` (`PagesFree`) | `FFSweepOk.clause_blocks` (`blocks_m`: `white_m`, `black_m`, `kept_m`, `used_after`) |
| Step: free words exactly | `clause_words` | `FFSweepOk.clause_words` (`words_m`; merges allowed, per word) |
| Step: `freed_words` | `clause_freed` (`freed_reindex`) | `FFSweepOk.clause_freed` (`freed_cur`, one block) |
| Step: invariant | `clause_inv` | `clause_rest` (`bstep`: `sshape` at the new cursor) |
| Sweep done | `PagesSweep.done_m` | `FFSweep.done_m` (`sweep_inv_incremental_end`, `used_below` by `nz`) |
| Promotion allocator | `idle_tal`, `mark_tal`, `sw_tal pm0`; one colour per phase | `fftal ph`; colour per address (G44); `ff_contract` |
| Promotion: pointer update keeps the invariant | `AllocTagOk.mark_inv_update`, `sw_update` | `FFPromote.upd_inv` (`upd_heads`, restated for any set, G45; `upd_fl`; akhil's `shape_transport`) |
| Copies' colour | white mid-sweep (copies land in swept pages) | `col_rule`: black at or after the cursor, white before, as `colour_at` |
| `minor_ok` | `PagesMinorOk.pages_minor_ok` | `FFMinorOk.ff_minor_ok`: PagesReplay ... PagesMinorOk restated over first-fit (`FFReplay` ... `FFMinorOk`); `PagesLive`, `PagesFwd`, `PagesQueue.copies` shared |
| `live_target` mid-sweep | not white in an unswept page (`MidSweep.uw_same`) | not white at or after the cursor: akhil's `pending_free` exactly, on an aligned cursor |
| Mark, barrier | `byte_mark_ok`, `byte_barrier_ok` | the same lemmas |
| `components_ok` | `PagesComps.pages_components_ok`, under `n_pages > 0` | `FFComps.ff_components_ok`, unconditional |

### 13.4 Gaps found

| # | Gap | How it showed | Change |
|---|---|---|---|
| G40 | akhil's sweep steps only while `c + 8 < heap_size`, and is done after.  A block in use with no field whose header is the last word of the heap would never be swept: it stays black into the next cycle. | `FFSweep.done_m`: blocks in use must lie before a done cursor | The first-fit invariant carries `nz`: every block in use has a field.  The model's sizes are at least 1 (`size_t`, `young_ok`), and akhil's allocator rounds 0 up, so it holds throughout. |
| G41 | akhil's `init_heap_spec` places the free block at address 0; the representation starts at `zero_addr`. | `init_at` | First-fit uses its own initial heap (`FFAlloc.init_heap`), one blue block from `zero_addr`. |
| G42 | akhil proves that a step leaves the heap after the new cursor alone (`FusedSweep.Step.stepped`) but does not export it. | the model's frame of a step | Re-derived from his exported per-case statements (`FFStep`). |
| G43 | akhil's allocation lemma while marking (`GC.Gen.MarkPhase.Alloc.marking_alloc_shape`) asks for his generational marking shape (`GC.Gen.Incremental.phase_shape`, with the mark's scan position and the nursery); the allocator component's marking invariant is the heap's shape only (the mark's invariant belongs to the mark component). | `inv_frame_at`, the Fill while marking | Colour-blind restatements of the well-formedness part (`FFFill.marking_fill`, `FFWrite.write_marking`, `write_wf`). |
| G44 | The promotion's allocator (`Promote.tal`) had one colour for every copy.  First-fit mid-sweep colours a copy by its address (black at or after the cursor, white before it). | `FFPromote.fftal` | `tal.col` is a function of the address; the page instances are constant functions.  `Promote`, `Loop.copy_of`, `Collect.copies_in_use`, `collect_blocks` take the colour at the copy. |
| G45 | akhil's "the pointer update keeps the walk and every header" (`SweptTail.update_heads`) is stated only for the blocks in use; the promotion's contract asks it for any set the update may select (`walk_ok`). | `ff_contract` | His induction (`uop_heads`, `uwa_heads`) restated for any set in `FFPromote`. |

None needed a change to the top-level specification (`Iface`, `Run`).
The promotion's `tal` is mine; the change is a generalisation, and every
page instance and their dependents verify unchanged in substance.

### 13.5 Residuals

- One block per step; one step of akhil's sweep is one call of the
  component's `step`.
- The first-fit runs are not built; `gc_correct` is not proved.
- Non-vacuity at this stage is the allocator's side only
  (`FFComps.ff_nonvacuous`: the initial heap meets the invariant idle and
  while marking, the capacity condition holds for one field, and the
  allocation succeeds in both phases).  Witness runs with roots, reachable
  and unreachable blocks come with the runs.

### 13.6 Checking

From a fresh cache per seed, in dependency order (104 files): the changed
promotion modules (`Promote`, `PromoteInst`, `Follow`, `Loop`, `Collect`,
`Idle`, `Mark`, `Sweep`), the byte witness and all 70 `GC.Spec.Top`
modules (22 of them new, first-fit) without `--retry` at the seed; the 25
unchanged downstream modules (`Promote.Sim`, `TwoPass`, `PulseVacuity`,
`Cycle.*`, `GC.Impl.Pages.*`) with the repository's flags (`--retry 3`,
`--z3refresh` for the Pulse code).  Rlimits at most 40, no admits or
assumes.

| Z3 seed | files | errors | warnings | total time | slowest |
|---|---|---|---|---|---|
| 0 | 104 | 0 | 0 | 2305 s | `ByteMark`, 137 s |
| 1 | 104 | 0 | 0 | 2299 s | `ByteMark`, 133 s |
| 2 | 104 | 0 | 0 | 2413 s | `ByteMark`, 137 s |

One fix came from the seeds: in `PagesDone2.copy_field` (and the same in
`FFDone2`), an inner lemma about the young pointers of a copied field timed
out at seeds 1 and 2 in the proof's large context; it is now two top-level
lemmas (`cov_one`, `cov_all`).  The two modules and their dependents
(`PagesMinorOk`, `PagesComps`, `FFMinorOk`, `FFComps`) were rechecked on
each seed's cache at the three seeds, clean.

### 13.7 Files

- **New**: `GC.Spec.Top.FFAlloc`, `FFBytes`, `FFFill`, `FFAllocOk`,
  `FFInst`, `FFWrite`, `FFInit`, `FFFrame`, `FFStep`, `FFSweep`,
  `FFSweepOk`, `FFFits`, `FFPromote`, `FFReplay`, `FFQueue`, `FFOor`,
  `FFMinor`, `FFDone`, `FFRw`, `FFDone2`, `FFMinorOk`, `FFComps`.
- **Changed**: `GC.Spec.Pages.Promote` (`tal.col` per address, G44),
  `Promote.Loop`, `Promote.Collect`, `Promote.Idle`, `PromoteInst`;
  `GC.Spec.Top.PagesDone2` (`cov_one`, `cov_all`); `Makefile`
  (`FFComps` added to `ROOT_MODULES`); this document (§13).

## 14. Witness runs: the first-fit collector

The user's request (2026-11-23): witness runs for both instances, in both
styles, each from a heap built through the allocator, with roots, reachable
and unreachable objects, and every event: allocation with Fill, a young
allocation, writes through the barrier (one that darkens), a read, a root
change, mark slices, sweep steps, minor collections in every phase, a young
field holding an infix pointer into an old closure and one holding an
integer that reads as an infix header; every hypothesis shown to hold;
`gc_correct` not proved.  First-fit first, then pages.

This section covers first-fit: both runs are built and checked.  The
pages runs are not built yet (§14.7).

### 14.1 Why the runs are symbolic, and the hypothesis

Normalisation, as the toy runs use it (`assert_nbe`), cannot compute these
runs: the configuration is abstract.

- `heap_size` and `zero_addr` are `val`s of `GC.Spec.ZeroAddr`, supplied at
  link time.  This holds for both instances.
- The nursery's size (`GC.Gen.Base.minor_heap_size`) is abstract too.  So is
  the largest young object (`max_young_wosize`), known only to be at least 1.
- The page parameters are abstract (`GC.Spec.Pages.Params`), for pages only.

So the runs are symbolic.  Every heap of a run is a closed form relative to
`msize`, and every step is a lemma.  The runs hold under one explicit
hypothesis, a `requires` on every witness lemma (never an `assume`), in the
style of the page witness's `big_enough`:

- **`FFWState.ff_room`**: `32 <= msize /\ 4 <= ywords`.  That is room in the
  major heap for the objects the runs allocate (16 words below its top in the
  sequential run, 24 in the incremental one (§15), plus the free block), and room in the nursery for two one-field objects.

The real configuration meets it by orders of magnitude.  The extracted
defaults set `minor_heap_size_u64` to 2048 bytes (`ywords` = 256).  The OCaml
integration sizes the nursery from OCaml's minor heap and allocates the
major heap with `calloc` (`zero_addr` = its base, `heap_size_u64` = its end),
thousands of words.  Since `max_young_wosize >= 1` is all that is known, each
young object of the runs has one field.

### 14.2 Method: exact model heaps in closed form

At every step the run tracks a description `FFWStep.holds x d`.  It says the
configuration is not stopped, gives its phase, says the free list's head is
the bottom block, gives the model heap `FFWState.mk st` that the byte heap
represents (`brepr`), the nursery and the model nursery it represents, the
roots, and an empty remembered set.  `wd d` is then a world that represents
the configuration, and every world that does has the same reading
(`views_wd`).  So `vw x`, the world `run_ok` reads, has the same reachable
blocks and values (`RunFacts.wheq`, `mutator_wheq`).

`mk st` is a closed form over a small record: the free block's size, each
block's colour (`None` before it is allocated), the fields the program
writes, and the free block's link.  First-fit places each block at the top
of the free block at 0, so the blocks sit at fixed distances below the top
of the heap:

| block | model address | fields |
|---|---|---|
| A | `msize - 3` | 2 |
| B | `msize - 5` | 1 |
| C | `msize - 7` | 1 |
| K | `msize - 11` | 3; a closure (tag 247) whose second field is `infix_word 2` |
| D | `msize - 13` | 1 (incremental run only) |
| E | `msize - 15` | 1 (incremental run only) |

Each event is one lemma per kind of event (`FFWStep.step_*`).  Each turns the
component on the byte heap into a model update, given as a hypothesis the
equation between closed forms that each run proves (`FFWOps`, `FFWMark`).

- **Allocation with Fill**: akhil's search takes the head and splits it,
  right-justified (`FFWAlloc.ffalloc_head`, via `alloc_search_found_head`
  and `alloc_from_block_split_normal`).  The model is `FFWAlloc.split`, then
  the Fill (`ByteBarrier.binit_from_ok`).  The new block's colour is the
  colour rule at its address.
- **Writes**: `ByteBarrier.bwrite_cabs`, with the darkening (`tdark`).
- **The mark's start and slices**: `ByteMark.bstart_cabs` and
  `scan_obj_cabs` at the lowest grey block (`find_grey_low`), in closed
  form (`FFWMark.start_seq`, `start_inc`, `slice_A`, `slice_B`, `slice_K`).
- **Sweep steps** (`FFWSweep`), from akhil's step at the derived state
  (`state_at`).  The bottom free block is left alone (`sweep_head`).  A black
  block is whitened (`sweep_black`).  Garbage not after a free block is freed
  and linked after the bottom block (`sweep_white`: `last_cell_behind` is
  the bottom block, `frag_at` is 0).
- **Minor collections on the empty nursery** (`FFWMinor0.pcollect_empty`).
  The promotion forwards nothing.  akhil's pointer update with the empty map
  writes nothing (`update_object_pointers`, `update_walk_aux` by induction).
  The result is `Done`, with the same heap, free list and roots.  A reset
  nursery is the initial one (`yreset_yinit`).
- **Young allocation** (`Young.yalloc_repr`).  It is computed for the empty
  nursery (Y1 at 0) and after it (Y2 at 2) (`FFWYoung`).

A byte step that writes known words is the model update that changes those
words.  `FFWWords.heq_of_words` / `words_of_heq` give that a canonical,
representable model fixes every word from `zero_addr` on (`Abs.cword`), and
`FFWModel.write1_repr` is one word written.  Representability is preserved by
updates that keep the shape (`FFWModel.same_shape_ok`) and by the split
(`FFWAlloc.split_ok`).

### 14.3 The runs

**Sequential** (`GC.Spec.Top.FFWSeq`, 25 events):

| # | event | phase | what happens |
|---|---|---|---|
| 0-3 | `EAlloc` ×4 | idle | A `[1; 1]`, B `[1]`, C `[B]`, K `[1; infix_word 2; 1]` |
| 4 | `EWrite A.0 := B` | idle | through the barrier |
| 5 | `EWrite A.1 := K+2` | idle | an infix pointer into K |
| 6 | `ERoots [A]` | idle | root change |
| 7 | `ERead A.0` | idle | B read into a root: roots `[B; A]` |
| 8 | `EStart` | idle | A, B grey; snapshot {A, B, K}; C unreachable |
| 9 | `EMinor` | marking | empty nursery |
| 10-12 | `ESlice` ×3 | marking | B; A (greys K through the infix pointer); K |
| 13 | `EHandover` | marking | no grey |
| 14 | `ESweep` | sweeping | the free block |
| 15 | `EMinor` | sweeping | empty nursery |
| 16-19 | `ESweep` ×4 | sweeping | K whitened; C freed (linked after the free block); B, A whitened |
| 20 | `EEnd` | sweeping | the cursor at the end |
| 21 | `EYoungAlloc [K+2]` | idle | Y1: an infix pointer into the old closure K |
| 22 | `EYoungAlloc [infix_word 2]` | idle | Y2: an integer that reads as an infix header |
| 23 | `ERoots [A; Y1; Y2]` | idle | root change |
| 24 | `EMinor` | idle | Y1 and Y2 live |

**Incremental** (`GC.Spec.Top.FFWInc`): rebuilt with promoting minor
collections while marking and while sweeping, 34 events; the table is in
§15.2.

### 14.4 What is proved

Every statement below is under `ff_room` only.

- `FFWSeq.ff_vacuity_sequential`: `components_ok fc` (stage 2c), `run_ok fc
  Sequential msize ywords es_seq`, and `run_hyps fc msize ywords es_seq`.
  These are every hypothesis of `gc_correct` and `gc_correct_local`.
- `FFWInc.ff_vacuity_incremental`: the same for `Incremental` and `es_inc`. (§15)
- `RunFacts.run_hyps_of_ok`: the contracts give `run_hyps` for every run of
  every collector.
- Non-triviality, on `vw` of the configuration:
  - `seq_nontrivial` and `inc_nontrivial`: at the cycle's start, A is a root,
    and A, B and K are reachable; K is reachable only through A's infix
    pointer.  C is in use (not free for the allocator) and unreachable
    (`FFWStart.c_unreachable`, a closure argument).
  - `inc_darkens`: the write at 9 runs while marking, overwrites A.0 (B,
    white), and B is grey after it.
  - `inc_interleaves`: the program allocates, writes and allocates young
    objects while marking (8-11) and while sweeping (18-21), and changes the
    roots while sweeping (23); event numbers as in §15.2.
  - Minor collections run in each phase: sequential 9, 15, 24
    (`seq_minor_phases`); incremental 12 (marking), 22 (sweeping), 33
    (idle).
  - `seq_infix_cases` (at the last minor collection) and `inc_infix_cases`
    (at the collection while marking, 12): Y1 and Y2 are young-reachable
    from the roots.  Y1's field is `K+2`, which
    resolves to K, in use.  Y2's field is `infix_word 2`, which `infix_hdr`
    reads as an infix header.
  - `every_event` holds of both runs.

### 14.5 What the runs do not show

- **Sequential style and the barrier's darkening.**  In the sequential
  style the program runs only while idle (`style_ok`), so a write never
  happens while marking and the barrier never darkens.  Only the
  incremental run exercises the darkening.
- **Minor collections while marking and while sweeping run on the empty
  nursery** in the sequential run.  In the sequential style nothing is
  allocated young during a cycle.  The incremental run promotes live young
  objects in both phases (§15).
- **One allocation size per object, and no coalescing.**  The layout keeps
  garbage away from free blocks, so the sweep's coalescing case (a free
  block grown over the next one) is not exercised.  (A separate run
  covers it: §18.18.)

### 14.6 Checking

The new modules were checked in dependency order on each seed's cache from
the stage-2c sweep, at Z3 seeds 0, 1 and 2, without `--retry`.  Each new
module's `.checked` file was removed first; the modules they depend on are
unchanged since that sweep.  Rlimits are at most 40, with no admits and no
assumes.  Results are in §14.8.

### 14.7 Pages: built in §17

The pages runs are built in §17.  They do not write the heap of pages in
closed form; they describe the blocks in use and follow each step through
the components' contracts (§17.1).

### 14.8 Files and results

- **New**: `GC.Spec.Top.FFWWords`, `FFWAlloc`, `FFWModel`, `FFWSweep`,
  `FFWMinor0`, `RunFacts`, `FFWState`, `FFWStep`, `FFWRun`, `FFWOps`,
  `FFWMark`, `FFWStart`, `FFWOk`, `FFWYoung`, `FFWSeq`, `FFWInc`.
- **Changed**: `Makefile` (`FFWInc` added to `ROOT_MODULES`); this document
  (§14).

| Z3 seed | modules | errors | warnings | total time | slowest |
|---|---|---|---|---|---|
| 0 | 16 | 0 | 0 | 499 s | `FFWSeq`, 96 s |
| 1 | 16 | 0 | 0 | 505 s | `FFWSeq`, 100 s |
| 2 | 16 | 0 | 0 | 497 s | `FFWSeq`, 101 s |

## 15. Witness runs: promotions inside the cycle (first-fit)

The user's request (2026-11-23): close the promotion gap of §14.5.  In the
incremental run, add a minor collection while marking and one while
sweeping, on a nursery holding live young objects.  Among them: Y1, an
infix pointer into the old closure K, and Y2, an integer that reads as an
infix header, both reachable from the roots.  Prove `minor_pre` there and
compute the result: `Done`, each live young object promoted once through
first-fit, the copies in the colour the colour rule gives, the young
pointers rewritten, and Y2's integer field unchanged.  If cheap, also add a
sweep step where garbage sits next to a free block (coalescing).

Both promoting collections are built and checked.  Coalescing is not
built (§15.5).  The hypothesis is still `ff_room` alone (§14.1): the run
now uses 24 words below the heap's top, and `32 <= msize` leaves the free
block at least 8 fields.

### 15.1 The layout

First-fit places each block at the top of the bottom free block.  Each
collection promotes two one-field objects, Y2 first (the queue order,
§15.3), so each adds two blocks below the earlier ones:

| block | model address | placed at | colour | field |
|---|---|---|---|---|
| D | `msize - 13` | 8, marking | black | B, later `K+2` |
| P1 (Y2's copy) | `msize - 15` | 12, marking | black | `infix_word 2` |
| P2 (Y1's copy) | `msize - 17` | 12, marking | black | `K+2` |
| E | `msize - 19` | 18, sweeping | white | A |
| P3 (Y2's copy) | `msize - 21` | 22, sweeping | white | `infix_word 2` |
| P4 (Y1's copy) | `msize - 23` | 22, sweeping | white | `K+2` |

The colours are the colour rule's (`colour_at`).  While marking a new block
is black.  While sweeping, a block below the cursor (`msize - 17` after the
sweep's first step) is white: the sweep has passed it, and it is in use.
So the sweep (24-30) visits P2, P1, D, K, C, B, A and never E, P3 or P4.

### 15.2 The run

`GC.Spec.Top.FFWInc`, 34 events:

| # | event | phase | what happens |
|---|---|---|---|
| 0-6 | as sequential 0-6 | idle | A, B, C, K; A.0 := B; A.1 := K+2; roots `[A]` |
| 7 | `EStart` | idle | A grey; A, B, K reachable, C unreachable |
| 8 | `EAlloc [B]` | marking | D, black |
| 9 | `EWrite A.0 := 1` | marking | the barrier darkens B, white to grey |
| 10 | `EYoungAlloc [K+2]` | marking | Y1 at young 0: an infix pointer into K |
| 11 | `EYoungAlloc [infix_word 2]` | marking | Y2 at young 2: an integer that reads as an infix header |
| 12 | `EMinor` | marking | **promotes** Y2 to P1, Y1 to P2; roots `[Y2; Y1; D; A]` become `[P1; P2; D; A]` |
| 13-15 | `ESlice` ×3 | marking | B; A (greys K); K |
| 16 | `EHandover` | marking | |
| 17 | `ESweep` | sweeping | the free block |
| 18 | `EAlloc [A]` | sweeping | E, white |
| 19 | `EWrite D.0 := K+2` | sweeping | no darkening |
| 20-21 | `EYoungAlloc` ×2 | sweeping | Y1, Y2 again (`[K+2]`, `[infix_word 2]`) |
| 22 | `EMinor` | sweeping | **promotes** Y2 to P3, Y1 to P4; roots rewritten |
| 23 | `ERoots [A; E]` | sweeping | P1-P4 and D now unreachable |
| 24-30 | `ESweep` ×7 | sweeping | P2, P1, D, K whitened; C freed; B, A whitened |
| 31 | `EEnd` | sweeping | |
| 32 | `ERead A.1` | idle | the infix pointer read into a root |
| 33 | `EMinor` | idle | empty nursery |

### 15.3 One promotion, computed

`GC.Spec.Top.FFWMinor2` computes the collection on a nursery holding
exactly Y1 and Y2 (`FFWYoung.ym2`), both live from the roots, over any
heap `m` whose bottom block is free with `f >= 7` fields (`pre2`, sealed).
The proof unfolds akhil's promotion step by step:

- **Roots.**  `forward_roots` forwards the roots in order.  With roots
  `Y2 :: Y1 :: rest`, and `rest` holding no young pointer
  (`no_young_roots`), the queue is `[Y2; Y1]` (`roots2`, `froots`).
- **Each object.**  `forward_one` → `forward_normal` → `promote_object`
  (`promo1`).  Each object is read through its own header, a normal
  one-field header; Y2's field is never read as a header.  The first-fit allocation takes the
  bottom block and splits it right-justified (`alloc1`, via
  `FWA.search_head` and `block_split`), in the colour `colour_at` gives.
  The one field is copied word for word (`promoted m f col v`).  Y2 goes to
  `f - 1` and Y1 to `f - 3` (`prom_first`, `prom_second`).
- **The scan.**  Both copies' fields are majors or integers: the scan
  forwards nothing and leaves the state alone (`scan_noop`, `scan2`).
- **No failure.**  The replay's `fails_at` is false at every point
  (`no_fail`), so `pcollect` is not `OutOfRoom` (`no_wit`).
- **Pointer update.**  akhil's `update_pointers_with` writes a field only
  when it holds a young pointer.  No major field does (`body_hv`), so the
  heap is unchanged (`upw_out`, `hv_promoted`).
- **The result** (`pcollect_two`): `Done h' st' rs fwd` with
  - `brepr (m2 ph v w m f) h'`, the heap with exactly the two copies added;
  - the free-list head unchanged;
  - `fwd == F.fwd_of [(0, f-3); (2, f-1)]`, so each live young object is
    forwarded once, to its copy;
  - `rs == map (fwdv …) roots`, and `roots_fwd` computes it to
    `P_Y2 :: P_Y1 :: rest`.

The copy of Y2 holds `infix_word 2`.  The promotion copies it as data, and
nothing rewrites it: it is an integer, not a pointer.  The copy of Y1 holds
`K+2`, unchanged: a major pointer stays as it is.

`step_minor2` turns this into the run's step: after `EMinor`, the
configuration is described again (`holds`) with the copies in the heap, the
nursery reset (`ms0`, the empty model nursery) and the rewritten roots.

### 15.4 `minor_pre`, and the allocator's invariant along the run

`minor_pre` asks for the allocator's invariant `fc.a.inv`.  The witness
runs of §14 never needed it: the run's step does not read it.
`GC.Spec.Top.FFWInv` follows it through the run, one event at a time,
from the components' contracts (`FFComps.ff_components_ok` →
`Run.hyps_of_ok`):

- start: `init_at` (`inv_init`);
- allocation with Fill: `alloc_at`, its post's last clause instantiated
  with the closed form after the Fill (`inv_alloc`, `post_fill`);
- write, mark start, mark slice: `inv_frame_at`, given `inv_frame_rel` on
  the closed forms (`inv_write`, `inv_start`, `inv_slice`; `rel_of` builds
  the relation from one changed word);
- hand-over, sweep step, end: `sweep_start_at`, `sweep_step_at`,
  `sweep_done_at` (`inv_handover`, `inv_sweep`, `inv_end`);
- minor collection: `minor_at`, given `minor_pre` and `Done`
  (`inv_minor`);
- reads, root changes and young allocations leave it alone (`inv_same`).

Each contract is used through a small lemma that is generic over the
allocator (`frame_use_g`, `sweep_use_g`, `done_use_g`, `rel_g`).  This keeps
first-fit's invariant out of the solver's context.

`mpre_d` proves `minor_pre` on the description's world `wd d`:
- the invariant;
- `well_formed`;
- `young_ok` and `young_follow_ok` of the two-object nursery (`ym2_ok`);
- `rem_covers`: no major field holds a young pointer;
- `young_sound`: Y1's `K+2` resolves to K, in use and, while sweeping, not
  white.

`minor_pre_heq` carries it to every world equal word for word.  So
`minor_pre_12` and `minor_pre_22` hold for every world representing the
configuration at 12 and 22.

**What is proved** (each under `ff_room`):

- `promoted_12`: `fc.n.collect` at 12 is `Done h' _ rs fwd` with
  `brepr (mk st10) h'`, `fwd 2 == Some P1`, `fwd 0 == Some P2`,
  `rs == [P1; P2; D; A]`, P1 and P2 black, P1's field `infix_word 2`
  and P2's field `K+2`.  It is never `OutOfRoom`.
- `promoted_22`: the same at 22 with P3, P4, both white, and
  `rs == P3 :: P4 :: E :: [P1; P2; D; A]`.
- `minor_pre_12`, `minor_pre_22`: as above.
- `ff_vacuity_incremental`, `inc_run_ok`, `inc_every_event`,
  `inc_nontrivial`, `inc_darkens`, `inc_interleaves` and `inc_infix_cases`
  (at 12: Y1 and Y2 young-reachable, Y1's field `K+2` resolving to K in
  use, Y2's field reading as an infix header).

`run_ok`'s minor step still asks nothing of the result.  The computed
result is proved as a separate statement about `fc.n.collect` at that
configuration, and the run's configuration after the step is that result
(`step_minor2`).

### 15.5 Coalescing: not built

*Built 2026-11-30 as a separate run, without changing this layout
(§18.18).*

In the layout, garbage never sits next to a free block.  C is freed with
K below it and B above it, both in use.  A coalescing step needs three
things:

- a layout change shared with the sequential run, which also fixes the
  first seven events;
- a model lemma for akhil's merge case of the sweep (the free block grown
  over the next one) in closed form, with its representability proof, as
  `FFWSweep.sweep_white` is for the case that does not coalesce;
- the free list's shape after the merge, carried through the later steps.

That is a stage of its own (the size of `FFWSweep`, plus a rework of the
first seven events), not cheap, so it is not built.

### 15.6 Files and results

- **New**: `GC.Spec.Top.FFWMinor2` (one promoting collection, computed),
  `GC.Spec.Top.FFWInv` (the allocator's invariant along a run;
  `minor_pre`).
- **Changed**:
  - `FFWState`: the new blocks E and P1-P4 and their positions, and the
    record fields `cp1`-`cp4`;
  - `FFWOps`: `promo_M`, `promo_S`, `two`, and `alloc_E` at its new
    address; `alloc_K` split into pointwise header and body lemmas (it
    failed at seed 1 once `mk` had more cases);
  - `FFWStep`: `wheq_sym`; `FFWSeq`: `seq_infix_cases` uses it (it failed
    at seed 1);
  - `FFWStart`: the copies are absent at the cycle's start;
  - `FFWInc`: rebuilt, 34 events;
  - this document: §14.1, §14.3, §14.4 and §14.5 updated, and §15 added.
- `FFWInc` is already in `ROOT_MODULES` and imports both new modules.

Checked without `--retry` at Z3 seeds 0, 1 and 2.  For each seed, the 17
witness modules `FFWWords` … `FFWInc`, plus `FFWrite`, were rechecked after
their dependencies, each from a removed `.checked` file.  The three seeds ran
in parallel, two jobs each, so the times are slower than a lone run.  Rlimits
are at most 40, with no admits and no assumes.

| Z3 seed | modules | errors | warnings | total time | slowest |
|---|---|---|---|---|---|
| 0 | 18 | 0 | 0 | 2069 s | `FFWInc`, 634 s |
| 1 | 18 | 0 | 0 | 2067 s | `FFWInc`, 628 s |
| 2 | 18 | 0 | 0 | 2071 s | `FFWInc`, 630 s |

The cherry-picked robustness commits (2c7b8918, d6aa4b11) change
`Pages.PoolInit`, `Frame`, `NewRun`, `SweepPage` and `SweepPools`.  The 139
modules that depend on them, spec and Impl, were rechecked at each seed
with the repository's flags (`--retry 3` for modules that are not mine, as
in the build).  All 139 are clean at seeds 0, 1 and 2.  The one warning is
the existing warning 328 in `Pages.SweepAll`.

---

## 16. Plan: proving `gc_correct` and `gc_correct_local` (design only)

This section plans the proof of the top-level theorem as it stands in
`GC.Spec.Top.Run` (`conclusions`, clauses (0)–(6) and the read clause)
over the interfaces of `GC.Spec.Top.Iface`.  No proof module is changed by
it.  It was written by checking each clause against the contracts, as §7.7
did; that check found six places where the statement cannot be proved as
it stands (§16.2).

### 16.1 Shape of the proof

**One proof, for the incremental style.**  `style_ok Incremental` is `True`
and `conclusions` does not mention the style, so `run_ok c Sequential ⇒
run_ok c Incremental` and the sequential theorem is a corollary
(`seq_of_inc`, a few lines).  A separate sequential proof would skip only
the barrier's darkening and allocation while marking; it would still need
minor collections inside the cycle with a non-empty nursery (young objects
allocated while idle survive into the cycle), so it is not worth having.

**`gc_correct_local` first.**  `gc_correct_local_implies` is proved, so the
work is `gc_correct_local`, once G48 (§16.2) is fixed.  Until it is,
`gc_correct` is proved from a core lemma whose hypotheses are `run_hyps`
plus one extra fact that `allocator_ok` supplies.

**Induction over the run.**  A run invariant `rinv x` is carried by
induction on `i` (`RunFacts.at_succ`).  Each event gets one step lemma:
`rinv x ∧ hyps_at c x e ∧ enabled ∧ mutator_ok ⇒ rinv x' ∧ concl_step x e x'`.
`concl_point` follows from `rinv`.  The cycle clauses (3a), (3b), (4) and
(3c) need a second induction over the indices of a cycle, with the start
configuration fixed (§16.5).

**Views.**  Every conclusion reads `vw x`, a world chosen by indefinite
description, and every contract hands back *some* model of the new heap.
The proof first shows that all the predicates involved are invariant under
`agree` (same blocks, headers and fields; `Rep.repr_agree`), so the choice
never matters.  `resolve` is: an infix header that resolves lies in a
closure's field, a field word.

### 16.2 Clauses that cannot be proved as stated

Each is a missing guarantee: some component that meets its contract, or
some run, makes the clause false.  Each fix is small and keeps the existing
instances' proofs in substance.

| # | Where | Why it fails | Proposed fix |
|---|---|---|---|
| G46 | (1b), (5) and every later point, through `minor_pre`'s `rem_covers` | `rem_covers` asks for every old-to-young pointer **of every block in use**.  A minor collection while sweeping rewrites only `live_target` blocks (G37) and empties the remembered set.  A pending block (white, unswept, garbage) that got a young pointer while idle keeps it, its slot is no longer remembered, and the next minor collection before the sweep reaches it has no precondition: the component may return anything. Run: idle write of a young pointer into A; drop A; start; mark; hand over; minor; minor. | `rem_covers` over `live_target` blocks only.  The promotion rewrites exactly those, and they are the only ones the program can reach.  Pages and first-fit already rewrite their own "in use" (`tal` in use), which is `live_target`; the change touches `PagesDone`/`FFDone`'s coverage step and `FFWInv.mpre_d`. |
| G47 | (1b) `reachable ⊆ kept`, (3c), T1 | `ERead` pushes field `i` as a root, also for a **no-scan** block.  No-scan fields hold any bytes, and the byte representation decodes words by their bits (`Abs.absv`), so a string can read as `VPtr (Major a)` with `a` free or garbage.  It becomes a root, so reachable, but it is not kept. | `mutator_ok` for `ERead` asks `scannable (tag_of …)`; a byte read is not a root (OCaml boxes a float it reads, and an int is not a pointer).  If byte reads should be observable for T1, add an event that records the value outside the roots.  The witness runs read only A (scannable), so they are unchanged. |
| G48 | `gc_correct_local` only: (2) "o is in use after", (5) at the last point | After `EAlloc`, the Fill changes the concrete heap.  "o is in use" needs `free_hd_at` at the **new** state `st'`.  `run_hyps` gives `free_hd_at` only at the states before each event, so after the run's last allocation nothing says the Fill kept o in use. | `hyps_at` for `EAlloc` also asks `forall h. free_hd_at r a st' h' h` at the allocator's result, or `run_hyps` asks the point hypotheses at `i ≤ length es`.  `hyps_of_ok` still proves it. |
| G49 | `inv` at every point (1b), after `EWrite` | `write_post` fixes the words that are fields; `inv_frame_rel` compares **every** word.  With a representation whose model is the heap itself (faithful, not canonical), a barrier may change a header word's body, and an allocator's `inv` may read it.  Both meet their contracts, and `inv` is lost. | `write_post`: every word other than `o+1+i` is unchanged (or `inv_frame_rel` compares field words only).  The byte barrier works on `cabs`, which is canonical, so this costs one lemma there and in the toy barrier. |
| G50 | `inv` (1b), (5), after `EStart` and `ESlice` | `mark_start_post` and `mark_slice_post` give `colours_only` and the tricolour invariant.  They allow any colour change of a block outside `snap ∪ allocd`, for example garbage white → blue.  `inv_frame_rel` allows only darkening of blocks in use.  For pages and first-fit, blue *is* free, so a block would leave use without the sweep, which breaks (5). | Both posts add "darken only": a block whose colour changes becomes grey or black.  akhil's mark, `ByteMark` and the toy mark only darken. |
| G51 | T1 only (not a clause) | (0)–(6) say nothing of young objects' contents across steps, or of a promoted copy's fields; the read clause gives the read, but nothing ties a copy to the object it replaces.  T1 needs both. | Prove T1 from the run invariant, which has the contracts (§16.7).  Optionally add a clause: at `Done`, each copy holds the forwarded young fields (it is in `minor_post_done`). |

No other clause looked unprovable.  Two points were checked and are
**fine**, because the argument is not obvious:
- *Tricolour across allocation.*  A path from a grey block through white
  ones could pass through a free block that allocation destroys.  It
  cannot: grey is in `snap ∪ allocd`, and that set is `closed`, so every
  white block on such a path is live and in use, and allocation leaves it
  alone.
- *`young_sound` while sweeping.*  A young object holding a pointer to a
  block the sweep is about to free would break it.  It cannot happen: a
  pointer stored before the cycle makes the target an `outside_ref` at the
  start (so in `snap`, black); one stored during the cycle was reachable,
  so kept.

### 16.3 The run invariant

`rinv x` is a conjunction of sealed parts (`opaque_to_smt`, one
introduction and one elimination lemma each, as in `FFWInv` and the
lessons of §14/§15).  Every part is stated on `vw x` and is
`agree`-invariant.

| Part | Content | Used for |
|---|---|---|
| R1 | `has_view x`, `well_formed`, `young_ok`, `c.a.inv x.ph x.w.cmaj x.ast` | (1b); every contract's precondition |
| R2 | `kept ⇒ live_target`.  While sweeping: in use and swept ⇒ live; not live and in use ⇒ white | (1a) at `EMinor`, (5), (3b) |
| R3 | `reachable ⊆ kept`; every pointer in a root or a pointer field of a kept block resolves (major: to a kept block; young: in the nursery); every major pointer in **any** young field resolves to a kept block | (1b), `young_sound`, `sound_value` for Fill and writes |
| R4 | Every young pointer in a field of a `live_target` block or of a young block resolves; `young_follow_ok`; `rem_covers` over `live_target` (G46) | `minor_pre`; no dangling pointer after the reset |
| R5 | Colours. Idle: no dark block. Marking: `tricolour (snap) (allocd)`, `closed (snap ∪ allocd)`, `snap ∪ allocd` in use. Sweeping: no grey block, a live unswept block is black | `mark_start_pre`, `mark_slice_pre`, `dark_closed` and `no_grey` at the hand-over, the sweep's preconditions |
| R6 | `snap ⊆ in use` at the start; `allocd` in use | (3b), (6) |

`partition` (5) is derived from R1, R2 and R6 and tiling: each word is
covered by exactly one block; a block is free or in use; in use is kept or
pending by R2.

### 16.4 Clause by clause

Sizes are new lines of F*; risk is the chance that the step needs a
reformulation or a long fight with the solver.

| Clause | Strategy | Invariants | Lemmas needed | Reused | Size | Risk |
|---|---|---|---|---|---|---|
| (0) | `init_at` at `n` (`run_ok` gives `size_ok`), `yinit_ok`; agree to `vw` | — | `init_view` | `RunFacts.at_zero`, `Rep.repr_agree` | 60 | low |
| (1a) | per event: `alloc_post` (`same_block`) + Fill disjoint from in-use words; `write_post`; `colours_only`; sweep post (black → white, same contents; outside the region unchanged); minor post on `live_target` (R2) | R1, R2 | `fill_disjoint`, `kept_live_target` | `FFWInv` step patterns (`*_use_g`) | 350 | low |
| (1b) | R1–R6 carried by the step lemmas; `concl_point` read off | all | one step lemma per event family (§16.6) | `ToyComps.reach_within`/`not_reachable` (reachability stays in a closed set); `RunFacts` `*_wheq` lemmas, restated for `agree` | 2200 | **high**: minor (G46), write (tricolour) |
| (2) | `alloc_post` + `binit_m` + `free_hd` at `st'` (G48) | R1, R3 (Fill values are `sound_value`) | `alloc_step_ok` | `FFWInv.inv_alloc`/`post_fill` shape | 250 | low |
| read | `faithful_major`/`faithful_young` `reads_model`; `mutator_ok` gives block and index | — | `read_ok` | — | 40 | low |
| (3a) | per-word induction from `s`: a word of a dead object is in that object (pending, header unchanged), or free, or covered by an allocated block in use | R2, R5, R6 | `dead_word_step` per event | pattern of `Pages.Cycle.cycle_lossless` / `words` (structure only) | 400 | medium |
| (3b) | ⇐: kept persists (1a); ⇒: at done nothing in use is unswept (`sweep_done`), swept in-use blocks are live (R2) | R2, R6 | `survivors` | `Pages.Cycle.cycle_survives` (structure) | 150 | low |
| (3c) | o unreachable at t: if not live in cycle k it is pending, freed by `j1`; if live, either it leaves use, or it stays in use and stays unreachable (no event adds an edge to an unreachable block: values are reachable now) and is pending in cycle k+1 | R3, plus (3a)/(4) | `unreachable_stays` (reach_within with the set "reachable now ∪ new"), `pending_freed` | `ToyComps.not_reachable` | 400 | medium (needs G47) |
| (3d) | `minor_post_done`'s first clause on `vw x` | R4 (`minor_pre`) | — | — | 30 | low |
| (4) | ⇐: not reachable at `s` ⇒ not in `snap` ⇒ pending ⇒ freed by its sweep step; ⇒: reachable at `s` ⇒ kept to `j+1` | R2, R6, (3a) induction | `freed_iff` | `Pages.Cycle.cycle_addresses_lossless` (structure) | 200 | low |
| (5) | partition from tiling + R2; moves: per event, from the posts (`inv_frame_m` gives `free` unchanged for write/mark; alloc/minor only add; sweep only frees) | R1, R2 | `word_xor` (free word xor in-use word, from tiling), per-event move lemmas | `PagesAllocOk` generic word lemmas (already allocator-free) | 400 | medium (needs G50, G49) |
| (6) | slice: contract; other events while marking: allocation and copies are black (`colour_at`), the barrier only greys a live white block, the rest keep colours; sweeping: contract, and `step` keeps `p` | R5, R6 | `no_increase_*` per event | — | 250 | low |

### 16.5 The cycle clauses

`concl_cycle` and `concl_two_cycles` are about indices of the run, not one
configuration.  They are proved by a second induction from `s` to `j`
with `x0 = at s` fixed, carrying the per-object statement
`dead_or_reused x0 x o`: o is in use at `s` and not in the snapshot, and
either o is pending with its header from `x0`, or each word of o in `x0` is
free or covered by an allocated block in use.  (3c) applies (3a)/(4) to the
two cycles and the "stays unreachable" lemma to the stretch between them.

### 16.6 Modules, order, and estimates

| # | Module (new) | Content | Lines | Risk |
|---|---|---|---|---|
| 0 | spec fixes in `Iface`, `Run` | G46, G47, G48, G49, G50; re-proofs in `ByteBarrier`, `ByteMark`, `ToyMark`, `ToyMinor`, `PagesDone`/`FFDone` (coverage step), `Broken`, `FFWInv.mpre_d`; recheck of every `GC.Spec.Top` module at 3 seeds | ±400 changed | medium: the minor chain is long (~2900 lines per instance), but only its use of `rem_covers` moves |
| 1 | `Top.Views` | `agree`-invariance of `resolve`, `reach`, `yreach`, `mlive`, `in_use`, `covers`, `kept`, `partition`; choice lemmas for `vw` | 400 | low |
| 2 | `Top.RInv` | R1–R6, sealed; `init` (0) | 300 | low |
| 3 | `Top.Words` | tiling ⇒ word xor; `fill_disjoint`; partition from R1/R2/R6 | 300 | low |
| 4 | `Top.StepMut` | `ERead`, `ERoots`, `EYoungAlloc`, `EWrite (Young)`; read clause | 350 | low |
| 5 | `Top.StepSweep` | `EHandover` (`dark_closed` from tricolour + no grey), `ESweep`, `EEnd` | 450 | medium |
| 6 | `Top.StepMark` | `EStart` (`mark_start_pre` from R5/`free_white`), `ESlice`; `inv_frame_rel` from darken-only | 400 | medium |
| 7 | `Top.StepAlloc` | `EAlloc`: (2), tricolour and closed with a new black block | 500 | medium |
| 8 | `Top.StepWrite` | `EWrite (Major)`: barrier, `wpath` surgery for the cut edge, closed, `rem_covers` | 600 | **high** |
| 9 | `Top.StepMinor` | `EMinor`: `minor_pre` from R1–R4; reachability after the reset (old young refs gone, copies new); R4 re-established (no young pointer left in a `live_target` block); tricolour with black copies | 700 | **high** |
| 10 | `Top.Point` | `concl_point`, `concl_step` assembled from 4–9 | 200 | low |
| 11 | `Top.Cycle` | (3a), (3b), (4) | 700 | medium |
| 12 | `Top.TwoCycles` | (3c) | 400 | medium |
| 13 | `Top.Correct` | `gc_correct_local`, `gc_correct`, `seq_of_inc`; corollaries for `tc`, pages (`pc`), first-fit (`fc`) | 150 | low |
| 14 | `Top.Stw` | T2 (§16.7) | 400 | medium |
| 15 | `Top.Transparent` | T1 (§16.7) | 700 | **high** (statement) |

**Order.**  0, then 1–3, then the step lemmas from the easy ones to the
hard ones (4, 5, 6, 7, 8, 9), each with its own clauses of `concl_step`,
then 10, 11, 12, 13.  T2 (14) needs only (4) and the measures; T1 (15)
needs the invariant and comes last.  Steps 8 and 9 are independent of each
other and of 11–12 once 1–3 exist.

**Totals.**  About 6 500 new lines and about 400 changed, roughly the size
of the first-fit instance (stage 2c).  Checking: the new modules are
small-context by design; the full 3-seed sweep of `GC.Spec.Top` after the
spec fixes is the long part (several hours of machine time, as in §13.6
and §15.6).

**Risks, and what limits them.**
- Quantifier load in R1–R6: seal each part, one elimination lemma per use
  (§14, lessons of `FFWInv`).
- `vw`'s choice: every lemma is about an arbitrary view that agrees; module
  1 isolates it.
- Minor step (9): the argument that no young pointer survives in a
  `live_target` block needs R4 to say "resolves", which needs every stored
  young value to have resolved (`value_ok`) and the nursery to change only
  by allocation in free space (`young_free`).  Both are in the contracts.
- Barrier step (8): the Yuasa argument on `wpath` is the one new
  graph-theoretic proof; `ToyMark.slice_path` is the nearest existing
  induction over `wpath`.

### 16.7 T1 and T2

Neither is defined in the specification yet; this is how each would be
stated and proved.

**T2: equivalence with stop-the-world at the cycle's start.**  For a cycle
`s..j` of a run, let `stw` be the run that stops at `s` and completes a
cycle with no other event: `EStart`, slices until `mark_done`,
`EHandover`, sweep steps until `done`, `EEnd`.
1. *It exists.*  (6) gives finite measures: a slice strictly decreases the
   white-then-grey live sets, and a sweep step strictly shrinks the
   unswept blocks below `size`.  A sweep that is not done always has an
   unswept block below `size`: otherwise `sweep_step_at`'s post (a region
   below `size`) could not hold.  So well-founded induction builds the
   event list.  This needs the contracts at those steps: from
   `components_ok` (`hyps_of_ok`).  Under `gc_correct_local` it is a
   hypothesis on the stop-the-world run.
2. *It frees the same objects.*  Apply (4) to both runs, which share the
   prefix up to `s`: each frees exactly `stw_freed (at s)`.
3. *Survivors.*  By (3b), the incremental run keeps `snap ∪ allocd` and
   the stop-the-world run keeps `snap` (`allocd` is empty: no allocation,
   and no minor collection, inside it).  The difference is exactly the
   floating garbage of kind (ii), §2.3; (3a) gives the word-level form.
Size about 400 lines, medium risk (the list construction under the
measure).

**T1: transparency.**  The collector is invisible to the program: every
read returns what it would return in a run without collection.
- *Statement.*  A reference semantics runs the mutator events on an
  unbounded store of objects named by allocation order, and ignores the
  collector events.  T1 says there is, at every point `i`, an injective
  map `ι_i` from the reference objects reachable at `i` to blocks
  (major or young).  Roots correspond through `ι_i`, the fields of every
  reachable object correspond (pointers through `ι_i`, with infix offsets
  kept, as `fwdv` keeps them), and every `ERead` returns the image of the
  reference read.  Allocation failures (`NoRoom`, `OutOfRoom`) are
  observable, so T1 is stated for runs where they do not happen, or the
  reference semantics fails at the same allocation.
- *Proof.*  A simulation along the run.  `ι` changes only at `EMinor`
  (composed with `fwd`) and at allocations (extended).  The invariant
  needs the contents of kept blocks ((1a)), of new blocks ((2)), of young
  objects (the `yrepr` contracts) and of copies (`minor_post_done`).  The
  last two are not in (0)–(6) (G51), so T1 is proved from the run
  invariant, not as a corollary of `conclusions`.  Reachable ⊆ kept (R3)
  keeps the domain of `ι` alive.  G47 must be fixed first: otherwise a byte
  read can name an object that is not in `ι`'s image.
- Size about 700 lines.  The risk is in the statement (choosing the
  reference semantics so it is obviously right), not in the proof.

### 16.8 What is reused, and what is not

- **The witness modules.**  `RunFacts` (`at_succ`, `exec_append`,
  `run_hyps_of_ok`, the `*_wheq` reachability lemmas) is used directly.
  `FFWInv`'s generic helpers (`frame_use_g`, `sweep_use_g`, `done_use_g`,
  `rel_g`) are the pattern for the allocator's invariant in every step
  lemma; they should move to a generic module.  After the proof, the
  witness runs give concrete instances of every conclusion: for example
  (3d) at event 12 of `FFWInc` must agree with `promoted_12`.  They must be
  rechecked after the spec fixes (G46, G48 and G50 change hypotheses they
  prove).
- **The page incremental-cycle theorems** (`Pages.Cycle`, `.Carried`,
  `.Sweep`, `.Write`): byte-level and page-specific, stated over the page
  state, not over the interfaces.  They cannot be applied to the generic
  proof.  What carries over is their structure: the account `ccycle_inv`
  is R2/R6 with the partition, `cycle_survives` is (3b),
  `cycle_addresses_lossless` is (4), `cycle_lossless`/`words` is (3a), and
  `Cycle.Write.barrier_mark_inv` is the write step's SATB argument.  After
  the proof, they are corollaries of `gc_correct` for the page instance up
  to G17's abstraction, which is a useful cross-check.
- **akhil's lemmas.**  None is needed by the generic proof: it is over the
  model, and his lemmas are already used, read-only, inside the instances'
  contract proofs (stages 2b and 2c).  They stay untouched.
- **The toy.**  `ToyComps.reach_within`/`not_reachable` (reachability stays
  inside a closed set holding the outside refs) is the tool for R3 and
  (3c); `ToyMark.slice_path` is the nearest existing induction over
  `wpath`.

### 16.9 The five fixes, applied

The fixes of §16.2 (G46–G50) are now in the specification, as proposed.
G51 is about T1 and needs no change to the specification.

| # | Change | Where |
|---|---|---|
| G46 | `rem_covers a ph st h w`: only the old-to-young pointers of `live_target` blocks must be remembered.  It now takes the phase. | `Iface.rem_covers`, `minor_pre` |
| G47 | `mutator_ok_w` for `ERead`: `ptr_field` of the block (a scannable block, the index in range) and the block reachable. | `Run.mutator_ok_w` |
| G48 | `hyps_at` for `EAlloc` with result `Ok o`: also `forall h2. free_hd_at r a st' h' h2` at the allocator's new state; `hyps_of_ok` proves it from `allocator_ok`. | `Run.hyps_at`, `hyps_of_ok` |
| G49 | `write_post`: every word other than `o+1+i` is unchanged.  The colour change of the darkened block is in the header (`darkened`), so it is unaffected. | `Iface.write_post` |
| G50 | New `darken_only h h'` (a block whose colour changes becomes grey or black), in `mark_start_post` and `mark_slice_post`. | `Iface` |

Proof changes they caused:

- `ToyMark`: the start and the slice give `darken_only`, from
  `start_colour` and `slice_colour`.  The byte mark reuses the toy's lemmas,
  so `ByteMark` needed nothing for it.  The toy barrier writes with
  `set_field`, which already leaves every other word alone, and the byte
  barrier goes through it.
- `PagesDone2.old_cov`, `FFDone2.old_cov`: the block is also
  `live_target`.  Their only caller, `old_field`, already had it.
- `Broken.rem_cov`, `FollowWitness.rem_ok`: idle, where `live_target` is
  in use.  `FFWInv.rem_heq` takes the phase and carries the colour too.
- `Vacuity.read_major_ok` and `FFWRun.ok_read` ask the read block to be
  scannable; the witness runs read field 0 of A, which is scannable.
  `ok_read`'s proof is split (`en_read`), as `ok_write` was.
- `ByteMark.yfield_intro`: the step's recursive call now comes before the
  sequence facts are in context.  Nothing in the lemma changed, but the
  old order timed out at seed 0 once `Iface` changed (`j < n - 1` from
  `j < n` and `j <> n - 1`).

Every broken component is still rejected: the contracts only got stronger
for components (G49, G50) or weaker on the minor collection's input (G46),
and no rejection used the clauses that changed.

**Checking.**  All 88 `GC.Spec.Top` modules were rechecked in dependency
order, each from a removed `.checked` file, without `--retry`, at Z3 seeds
0, 1 and 2 (the three seeds in parallel, two jobs each).  Rlimits are at
most 40, with no admits and no assumes.  No module outside `GC.Spec.Top`
depends on them.

| Z3 seed | modules | errors | warnings | slowest |
|---|---|---|---|---|
| 0 | 88 | 0 | 0 | `FFWInc`, 1039 s |
| 1 | 88 | 0 | 0 | `FFWInc`, 1055 s |
| 2 | 88 | 0 | 0 | `FFWInc`, 1065 s |

This covers the components' contracts (`ToyComps.toy_components_ok`,
`PagesComps.pages_components_ok`, `FFComps.ff_components_ok`), the nine
rejections (`Broken`), and every hypothesis of both theorems on the witness
runs (`Vacuity`, `FFWSeq`, `FFWInc`, with `FollowWitness`).

### 16.10 Checkpoint A: views, the run invariant, and the first step lemmas

Proved, with no admit or assume, rlimits at most 40:

| Module | Content |
|---|---|
| `Top.Views` | `agree`-invariance of blocks, headers, fields, `covers`, `resolve`, edges, `well_formed`, `young_ok`, in-use and free words, `live_target`, `sound_value`; of `reachable`, `yreachable`, `minor_live`, `value_ok` (worlds that agree, `wagree`); of `wpath`, `tricolour`, `closed` and the mark's measures.  `vw_agree`: every world that views `x` agrees with `vw x`. |
| `Top.Words` | Tiling: one block per word, so a word is free or in use, not both (`word_xor`).  The Fill and a store change only their block's fields.  `resolve_keep`: a pointer to a block that the next heap keeps resolves to it there.  `reach_within`.  The nursery's allocation and store keep every young pointer resolving. |
| `Top.RInv` | R1–R6 as six sealed parts (`r_heap`, `r_reach`, `r_res`, `r_young`, `r_col`, `r_live`), each moved between agreeing worlds; `rinv_init` gives (0) and the invariant of the initial configuration; `point_of_rinv` gives `concl_point` ((1b), the partition (5)). |
| `Top.StepBase` | What a step lemma proves (`step_out`: the invariant, every clause of `concl_step`, and `rback`, "no object in use becomes reachable", for (3c)), on the world the contract hands back; `step_out_intro` moves it to `vw x'`.  `heap_step`: the reachability parts of the invariant after any step that keeps the reachable blocks. |
| `Top.StepMut` | `ERead` (both kinds), `ERoots`, `EYoungAlloc`, `EWrite (Young _)`, and the read clause. |
| `Top.StepSweep` | `EHandover` (`dark_closed` from the tricolour invariant and no grey block), `ESweep`, `EEnd`. |
| `Top.StepMark` | `EStart`, `ESlice`, under the hypotheses of G52 below. |

The invariant differs from §16.3 in two details.  R3 asks every pointer of
a root, of a reachable block or of any young block to *resolve*; that its
target is kept follows (`point_of_rinv`).  R4 asks the young pointers of
`live_target` blocks to resolve and be remembered, which is what the minor
step needs.

**New gap G52.**  `darken_only h h'` quantifies over every address, also
past the heap's end.  Faithfulness fixes a model's headers below `size`
only, so a mark that meets its contract may give a model whose header past
the end changes colour (to grey).  `inv_frame_rel` then fails: it asks a
recoloured address to be a block in use.  So neither the start nor a slice
can be shown to keep the allocator's invariant.  Proposed fix: in
`darken_only`, `col_of h' o =!= col_of h o ==> is_block h o /\ dark (col_of
h' o)` ("a *block* whose colour changes", as §16.2 says).  The toy mark
recolours only blocks (a header that resolves, or the chosen grey block),
so the fix should cost a few lines in `ToyMark`, and `ByteMark` reuses it.
Until the fix is approved, `StepMark.start_step` and `slice_step` take the
missing guarantee as explicit hypotheses (`start_blocks_only`,
`slice_blocks_only`); with the fix they follow from the posts.

*Applied (approved after checkpoint A):* `darken_only` now reads
`col_of h' o =!= col_of h o ==> is_block h o /\ dark (col_of h' o)`.
`ToyMark` proves it with `start_darken` and `slice_darken` (a recoloured
address resolves, or is the grey block the slice scans), and `ByteMark`
reuses them.  The two hypotheses are gone: `start_step` and `slice_step`
assume only the step's contracts.

**Left.**  The step lemmas for `EAlloc`, `EWrite (Major _)` and `EMinor`
(checkpoint B), then `Point`, `Cycle`, `TwoCycles`, `Correct`, T2 and T1.
Checking the contracts against the invariant for those three found no
further gap: G48 gives allocation status after the Fill, G49 the barrier's
other words, G46 and R4 a minor collection's remembered set.

**Checking.**  The seven new modules were checked in dependency order, each
from a removed `.checked` file, without `--retry`, at Z3 seeds 0, 1 and 2.
No existing module changed.

| Module | lines | seed 0 | seed 1 | seed 2 |
|---|---|---|---|---|
| `Views` | 323 | 3 s | 3 s | 3 s |
| `Words` | 273 | 3 s | 2 s | 3 s |
| `RInv` | 323 | 4 s | 4 s | 4 s |
| `StepBase` | 392 | 6 s | 6 s | 6 s |
| `StepMut` | 368 | 50 s | 41 s | 47 s |
| `StepSweep` | 362 | 25 s | 24 s | 25 s |
| `StepMark` | 337 | 44 s | 46 s | 43 s |

### 16.11 Checkpoint B: allocation, the barrier write, the minor collection

Proved, with no admit or assume, rlimits at most 40.  Every step lemma has
the shape of §16.10 (`rinv x /\ hyps_at c x e /\ ... ==> rinv x' /\
concl_step x e x' /\ rback x x'`), with no hypothesis beyond the step's
contracts and the mutator's obligations.

| Module | Content |
|---|---|
| `Top.StepFacts` | What the three steps keep of a block in use: `keepsy` (same header, every field that is not a young pointer).  `resolve_keepy`: a pointer to such a block resolves as before.  `lpath_keepy`: paths from a live grey block through white ones survive when the live set is closed and kept.  `one_word_resolve`: a store into a field of a block that is not a closure leaves every resolution.  `copy_infix`: a forwarded infix pointer resolves to the copy. |
| `Top.StepAlloc` | `EAlloc`, clause (2).  No room: nothing changes.  Room: only `o` is new; it is kept (in use and allocated in the cycle) and coloured by `colour_at`, so each phase's colour invariant holds with `o` in `allocd`; the allocator's invariant after the Fill comes from the post with sound values (G48 gives allocation status after the Fill). |
| `Top.StepWrite` | `EWrite (Major _)`.  Resolution is unchanged, nothing new is reachable, `inv_frame_rel` holds (G49).  Snapshot-at-the-beginning (`w_lpath_rec`): along a path from a live grey block through white ones, each block is greyed by the barrier or still reached by such a path, because the only edge a store cuts leads to the block the barrier greys.  Clause (6): a greyed live block strictly decreases the measure. |
| `Top.StepMinor` | `EMinor`, clause (3d).  `minor_pre_of`: the precondition from the invariant.  Every young pointer of a root, of a block the program may use (remembered: `LRem`), or of a traced young object (`LStep`) is forwarded to a copy (`fv`), so after the reset none is left where the invariant looks.  Reachable after: reachable before, or a copy.  Out of room: the run stops. |

**Change to the invariant.**  R5 while marking is now stated over blocks
in use (`RInv.tri_iu`), with grey-to-white paths that start at a *live*
grey block (`lpath`).  The allocation's and the minor collection's
contracts leave the colours of free blocks open, so the all-blocks
`tricolour` could not be carried across them.  The two forms are
equivalent when free blocks are not dark (`tricolour_of_tri`,
`tri_of_tricolour`), and `free_white` (a hypothesis of every step) gives
that at the steps that need the full form (`ESlice`, `EHandover`).  This
is not a gap in the specification.

**Robustness.**  `ByteMark.young_intro` timed out at seeds 0 and 1 after
the G52 change, the same failure as `yfield_intro` in §16.9; the same
reordering fixed it (the recursive call first).

**No new gap.**

**Left.**  `Top.Point` (one step lemma per event, the induction over the
run, `concl_point` at every point), `Top.Cycle` ((3a), (3b), (4)),
`Top.TwoCycles` ((3c), from `rback`), `Top.Correct`, then T2 and T1.

**Checking.**  Everything that depends on `Iface` was rechecked at Z3
seeds 0, 1 and 2 without `--retry`, in dependency order from removed
`.checked` files: the 88 modules of §16.9 (toy, pages and first-fit
components, the broken components, the witness runs) and the eleven new
modules.  All are clean.  The slowest existing module is `FFWInc` (654 s,
654 s, 387 s).

| New module | lines | seed 0 | seed 1 | seed 2 |
|---|---|---|---|---|
| `Views` | 323 | 2 s | 2 s | 2 s |
| `Words` | 273 | 2 s | 2 s | 2 s |
| `RInv` | 410 | 3 s | 3 s | 3 s |
| `StepBase` | 392 | 3 s | 3 s | 3 s |
| `StepMut` | 368 | 29 s | 30 s | 33 s |
| `StepSweep` | 375 | 19 s | 19 s | 22 s |
| `StepMark` | 322 | 49 s | 51 s | 51 s |
| `StepFacts` | 211 | 5 s | 4 s | 4 s |
| `StepAlloc` | 632 | 122 s | 120 s | 114 s |
| `StepWrite` | 498 | 58 s | 53 s | 56 s |
| `StepMinor` | 754 | 27 s | 27 s | 27 s |

### 16.12 Checkpoint C: every point and every cycle

Proved, with no admit or assume, rlimits at most 40.

| Module | Content |
|---|---|
| `Top.Point` | `step_ok`: one lemma for every event, dispatching to the step lemmas.  `rinv_at`: the invariant at every point of a run, by induction from `rinv_init`.  `points_ok`: clause (0), `concl_point` at every point ((1b), (5)), `concl_step` at every step ((1a), (2), the read clause, (3d), (5), (6)).  Hypotheses: `faithful`, `run_ok`, `run_hyps` (sealed as `run_pre`). |
| `Top.Cycle` | `cycle_ok`: `concl_cycle` for every cycle `s..j` of such a run: (3a), (3b), (4). |

**The cycle argument.**  Inside a cycle the snapshot is fixed and the phase
is not idle (`in_cycle`); at its end the sweep is done, so a block in use
is live (`done_live`).
- (3b): in use at the end is live (`sweep_done` and R2), and live is in use
  (R6).  The end changes only the phase.
- (4): a snapshot object is live, so in use, throughout.  Conversely an
  object in use throughout and outside the snapshot is never allocated in
  the cycle (`never_allocd`: only blocks that were not in use are), so it
  is not live at the end, though in use: impossible, so it is freed.
- (3a): each word of such an object is, at every point, a word of the
  pending object, a free word, or a word of a block allocated in the cycle
  and in use (`word_ok`, `word_step`).  At the end the first is impossible.

**Change to the step lemmas.**  `concl_step` does not say what the cycle
argument needs of each step, so every step lemma now also proves `cyc`:
- the heap's size stays fixed;
- an allocated block was not in use before;
- a block that comes into use is allocated;
- a block that stays in use keeps its size;
- a block that leaves use leaves its words free.

It is a fifth sealed part of `step_out` (`cs_cyc`), moved to `vw x'` like
the others.  Each step proves it from the facts it already had (alloc:
`a_cyc`; sweep: `sw_cyc`, with the sweep post's "white becomes free";
minor: `n_cyc`; the others with `cyc_same`/`cyc_agree`).

**No new gap.**

**Left.**  `Top.TwoCycles` ((3c)): from (4) at the second cycle and
`rback` (an unreachable object in use stays unreachable), which every step
lemma proves.  `Top.Correct`: `gc_correct_local` (from `points_ok`,
`cycle_ok` and (3c)), `gc_correct` (by `gc_correct_local_implies`), for
both styles (the style is never used).

**Checking.**  The changed step modules and the two new modules, in
dependency order from removed `.checked` files, without `--retry`.  No
module outside the proof changed, so the 88 modules of §16.11 stand.

| Module | lines | seed 0 | seed 1 | seed 2 |
|---|---|---|---|---|
| `StepBase` | 446 | 4 s | 4 s | 4 s |
| `StepMut` | 369 | 32 s | 32 s | 32 s |
| `StepSweep` | 406 | 18 s | 18 s | 18 s |
| `StepMark` | 324 | 45 s | 46 s | 44 s |
| `StepAlloc` | 651 | 124 s | 118 s | 114 s |
| `StepWrite` | 502 | 59 s | 59 s | 59 s |
| `StepMinor` | 774 | 25 s | 25 s | 27 s |
| `Point` | 112 | 4 s | 4 s | 3 s |
| `Cycle` | 345 | 26 s | 28 s | 28 s |

(`Views`, `Words`, `RInv`, `StepFacts` are unchanged and were rechecked in
the same runs, 2-3 s each.)

### 16.13 Checkpoint D: two cycles, and the theorem

**`Top.TwoCycles` (66 lines): (3c).**  `unreach_at`: an object in use and
unreachable at `t` that stays in use through `t'` is unreachable at `t'`
(induction with `rback` from each step).  `two_obj`: either the object
leaves use somewhere in `(t, s2]`, or it is in use and unreachable at `s2`,
so in the stop-the-world set at `s2`, and by (4) of the cycle `s2..j2` it
leaves use at some `u + 1` with `s2 <= u <= j2`.  `two_cycles_ok` needs
only `j1 < s2`; the hypothesis that no cycle starts between the two is not
used.

**`Top.Correct` (63 lines): the theorem.**  `run_correct`: under
`faithful c.r /\ run_ok c sty n ny es /\ run_hyps c n ny es`,
`conclusions c n ny es` (from `points_ok`, `cycle_ok`, `two_cycles_ok`).
`gc_correct_local_ok c sty : Lemma (gc_correct_local c sty)` and
`gc_correct_ok c sty : Lemma (gc_correct_local c sty /\ gc_correct c sty)`
(the latter by `gc_correct_local_implies`), for every `c` and `sty`;
`gc_correct_both c` names both styles.  No hypotheses beyond the stated
ones: the lemmas have no `requires`, and the propositions carry their own
(`faithful c.r` for the local form, `components_ok c` for `gc_correct`).
The witness runs of `FFWSeq`/`FFWInc` (`ff_vacuity_sequential`,
`ff_vacuity_incremental`) meet these hypotheses, one run for each style.

**No new gap.**  No existing module changed.

**Checking.**  The two new modules, from removed `.checked` files, without
`--retry`, on the caches of §16.12:

| Module | lines | seed 0 | seed 1 | seed 2 |
|---|---|---|---|---|
| `TwoCycles` | 66 | 3 s | 4 s | 3 s |
| `Correct` | 63 | 4 s | 3 s | 4 s |

**Left.**  T1 and T2 (§16.7).

### 16.14 T2: equivalence with stop-the-world at the cycle's start

**Statement (`Top.Stw`, 70 lines, new).**  `stw_tail a b` is `EStart`,
`a` slices, `EHandover`, `b` sweep steps, `EEnd`.  `stw_run es s es'`:
`es' = take s es @ stw_tail a b` for some `a`, `b`.  `stw_equiv c n ny es
s j es'`, with `j' = last es'` and `x0 = at es s`:
- `is_cycle es' s j'`;
- the runs agree up to `s`;
- they free the same objects (`freed_in`);
- the stop-the-world run keeps exactly `reachable (wv x0)`;
- the incremental run keeps those and `allocd` at `j` (floating garbage
  of kind (ii)).

`t2 c sty`: under `components_ok c`, for every run `es` of style `sty`
and every cycle `s..j` of it, some `es'` with `stw_run`, `run_ok c sty`
and `stw_equiv`.  `t2_local c sty`: under `faithful c.r`, for runs `es`,
`es'` with `run_ok` and `run_hyps` (the contracts at the steps of both),
`stw_run` and a cycle `s..j` of `es`, `stw_equiv`.

**Proof.**
- `Top.RunApp` (140 lines): `es' = take s es @ tl` is `es` up to `s`
  and `exec (at es s) tl` after; `tail_ok` (each step's `run_ok` and
  `run_hyps` obligations) makes `es'` a run (`run_of_tail`).
- `Top.StwBuild` (268 lines): `stw_build`.  From an idle configuration
  with `rinv`, under the contracts, a whole cycle runs: slices while the
  mark is not done, each strictly decreasing `mm` (white, then grey, live
  objects below `size`, encoded as `white * (size+1) + grey`, from (6)'s
  `mark_decreases`); then sweep steps while the sweep is not done, each
  strictly decreasing the count of unswept addresses below `size` (from
  (6)'s region below `size`).  The size is fixed (`cyc`).  Counting is
  over props, with `strong_excluded_middle` (`cnt`).
- `Top.T2` (202 lines): the cycle of `es'`; the stop-the-world run
  allocates nothing (`stw_allocd`: slices, handover and sweep steps keep
  `allocd`); each cycle keeps its snapshot (= reachable at `s`) and its
  `allocd` ((3b), `keeps`); (4) on both runs, at the same `at s`.
  `t2_local_ok`, `t2_ok`, `t2_both`: no `requires`.

**No new gap.**  Nothing existing changed except the build roots
(`Top.Correct` and `Top.T2` added to `ROOT_MODULES`).

**Checking** (from removed `.checked` files, no `--retry`):

| Module | lines | seed 0 | seed 1 | seed 2 |
|---|---|---|---|---|
| `Stw` | 70 | 2 s | 2 s | 2 s |
| `RunApp` | 140 | 32 s | 15 s | 9 s |
| `StwBuild` | 268 | 33 s | 30 s | 31 s |
| `T2` | 202 | 34 s | 33 s | 34 s |

**The build.**  `Top.Correct` was not reachable from any root, so the
proof was not checked by `gmake verify`; it and `Top.T2` are now in
`ROOT_MODULES`.  `gmake -j6 verify` from an empty `_cache` in a scratch
worktree (default `--retry 3`, as CI): 506 cache files, 373 modules
verified, 0 errors, 59 min; then the four T2 modules on top, 32 s.

### 16.15 T1: the statement

`Top.Transp` (definitions only; in `ROOT_MODULES` through `Top.T1`,
§16.18).
- **Reference semantics.**  `rstore`: objects named by allocation order,
  never moved, freed or refused; `rval` = a word held as is, or `RPtr k d`
  (object `k`, infix offset `d`); `revent` = `RAlloc young tag vs`,
  `RWrite`, `RRead`, `RRoots`; `rstep`, `rat prog m`.
- **Renaming.**  `ι i : nat -> option ptr`.  `vcorr`: an integer is
  itself; a pointer is the renamed block's address plus the offset, and
  resolves to it; a no-scan word is held as is.  `scorr ι x r`: roots one
  by one; every *visible* block (reachable major, `yreachable` young: what
  the program may name) holds one reference object with the same tag,
  size and fields; every reachable reference object is in a visible
  block.  Visible is wider than reference-reachable: `value_ok` lets the
  program name a major object reachable only from a dropped young object,
  and the collector keeps it.
- **`transparent es prog ι`.**  At every point, `scorr` with the
  reference store after the program events so far (`mc`); every program
  event is the next reference event renamed (`ev_corr`) and legal
  (`rok`); every read value is the reference read, renamed.
- **Failures.**  The reference never fails.  `no_fail es`: no `EAlloc`
  of `es` returns `NoRoom` (a young allocation cannot fail in a run, it
  must be enabled; an `EMinor` that returns `OutOfRoom` ends the run).
  The replay may fail where `es` does not (other free space, other
  placement): it may stop just before a program event that is an
  allocation no collection can make room for (`stuck`):
  - (S1) a major allocation the allocator refuses right after a minor
    collection (the nursery is then empty) followed by a whole
    stop-the-world cycle (which then frees every object not reachable
    from the roots);
  - (S2) a young allocation with no room right after a minor collection
    (the nursery is then empty);
  - (S3) any allocation, major or young: a minor collection that runs
    out of room right after a whole stop-the-world cycle.  (First coded
    for young allocations only; extended to major ones, as approved,
    2026-11-25: a major allocation's (S1) path runs a minor collection,
    which may itself run out of room.)
- **`t1_local`** (part 1, contracts at the steps): every run with
  `no_fail` is `transparent` for some `prog` and `ι`.
- **`t1`** (both parts, under `components_ok`): part 1, and, for a
  program that names only what it reaches (`names_reachable`, §16.17),
  for every cycle `s..j`, `stw_replay`: `take s es @ stw_tail a b @ q`, where `q`
  is a list of chunks (`chunk`, `flat`): program events, minor
  collections, and whole stop-the-world cycles (`stw_tail`), so the
  replay may collect whenever it needs room.  The replay is a run with
  `no_fail`, `transparent` for the first `m` events of the same `prog`
  (`mc es s <= m`), and either `m` is all of them or the replay is
  `stuck` (S1-S3) on event `m`.

(Approved with the stop-the-world chunks and S1-S3, 2026-11-24; part 1
proved, §16.16; gap G53 and its resolution in §16.17; part 2 proved,
§16.18.)

### 16.16 T1, part 1: every run is transparent

**Statement change (approved).**  `stw_replay`'s `q` is now a list of
chunks: program events, minor collections and whole stop-the-world cycles
(`chunk`, `flat`).  `stuck` holds only after the strongest collection:
(S1) a major allocation refused right after a minor collection and a whole
cycle; (S2) a young allocation with no room right after a minor
collection; (S3) a minor collection out of room right after a whole cycle.

**Part 1 proved: `t1_local c sty` for every `c` and both styles
(`T1Run.t1_local_ok`, `t1_local_both`), no `requires`.**
- `TrRef` (91): the store's names are those below `next`; appending a
  program event; counting program events.
- `TrVis` (362): visible blocks hold the roots' targets and are closed
  under fields; any closed set holds them (`vis_sub`); the last clause of
  `scorr` follows from the others (`scorr_intro`); a renaming cut down to
  the visible blocks keeps `scorr` and has no stale names (`restrict`,
  built with `Seq.init_ghost`, `clean`).
- `TrGen` (242): one step in general: visible blocks move by `mu`, at
  most one new block takes the next name; if each block holds its object
  again, the roots correspond, the nursery points into the image and `mu`
  is injective, `scorr` holds after (`sim_gen`).  A pointer into a block
  that keeps its size, tag and closure words resolves the same way
  (`resolve_move`).
- `TrIP` (170): steps that leave visible blocks in place; naming the
  program's values (`trv`).
- `TrEvA`-`TrEvD` (214, 261, 338, 363): collector steps, reads, root
  changes, major and young writes, major and young allocations.  Each
  splits into a configuration lemma (the world facts, from the contracts
  and (1a)/(2)) and a world lemma (the reference side).
- `TrMinA`/`TrMinB` (178, 268): a minor collection: visible young blocks
  are traced (`ymlive`), so copied (minor_post_done, G51 used here, not
  through the conclusions); visible major blocks are kept with their young
  pointers forwarded; roots forwarded; the renaming follows `fwd`.  Out of
  room: nothing changes.
- `T1Run` (345): dispatch, the induction along the run (`tr_upto`, sealed
  per-point facts), `t1_run`, `t1_local_ok`.

**No new gap.**  No existing module changed.

**Checking** (from removed `.checked` files, no `--retry`):

| Module | seed 0 | seed 1 | seed 2 |
|---|---|---|---|
| `Transp` | 1 s | 2 s | 2 s |
| `TrRef` | 1 s | 1 s | 1 s |
| `TrVis` | 5 s | 5 s | 5 s |
| `TrGen` | 4 s | 4 s | 4 s |
| `TrIP` | 4 s | 7 s | 5 s |
| `TrEvA` | 50 s | 58 s | 11 s |
| `TrEvB` | 213 s | 208 s | 206 s |
| `TrEvC` | 149 s | 159 s | 164 s |
| `TrEvD` | 125 s | 126 s | 102 s |
| `TrMinA` | 6 s | 6 s | 6 s |
| `TrMinB` | 16 s | 28 s | 37 s |
| `T1Run` | 42 s | 25 s | 35 s |

**Left.**  Part 2 (`stw_replay` for every cycle, under `components_ok`):
build the replay chunk by chunk, keeping the correspondence with the same
reference program (the part 1 step lemmas apply to the replay's steps),
and show each allocation succeeds or the replay is `stuck`.  Then `t1`,
and `Top.T1` (or `T1Run`'s successor) into `ROOT_MODULES`.

### 16.17 Gap G53: the program may name what only dropped young objects reach

| Gap | Where | Problem | Proposed fix |
|---|---|---|---|
| G53 | T1 part 2 (`stw_replay`); `Run.value_ok`, `mutator_ok_w` | `value_ok` asks only `reachable`/`yreachable`, which start from `outside_ref`: that includes major objects pointed to by *any* young block, also one the program dropped.  So a run may drop every root to young `y` (pointing to major `o`) and later name `o` again (`ERoots [VPtr (Major o)]`), legally, if it runs no minor collection in between.  The stop-the-world replay may need one in between: its allocator may refuse where the run's did not (other placement), and (S1) asks for a minor collection before the last cycle.  That drops `y`; `o` is then not reachable in the replay, the program's event is not `mutator_ok` there, and it is no allocation, so the replay is neither complete nor `stuck`.  `stw_replay` fails for some components meeting `components_ok`. | (A) The program may use only what it reaches from its roots: `value_ok` (and the `reachable`/`yreachable` of `mutator_ok_w`) by a program reachability from the roots through fields, major and young (a subset of `reachable`); re-proofs where step lemmas unfold `value_ok`, witness runs rechecked.  (B) A fourth stop for the replay (S4): before a program event that names a block the replay's collections dropped.  (C) Part 2 only for programs that name objects they reach: a hypothesis that every reference event names reference-reachable objects (`rok` with `rreachable`). |

Part 1 is not affected: it already covers every visible block.

**G53 resolved by (C) (user's choice, 2026-11-24).**  `Transp.t1` asks,
for part 2 only, `names_reachable prog`: every reference event names only
objects reachable in the reference store (`names_reach`, `rval_reach`).
Real OCaml programs satisfy it: by type safety a program can only name a
value it reaches from its own roots (registers, stack, globals) through
fields; it has no way to obtain a pointer to an object only a dropped
young object points to.  `gc_correct` keeps the broader `value_ok` (any
`reachable` object): the collector is proved correct for every program
the model allows, and T1 part 1 (`t1_local`) too.

### 16.18 T1, part 2: the stop-the-world replay; T1 proved

**Statement change (approved, 2026-11-25).**  `stuck` (S3) now covers a
major allocation too: stopped, right after a whole cycle followed by a
minor collection (it was coded for young allocations only, against the
approved wording "any allocation").  A major allocation's (S1) path runs
a minor collection, which may itself run out of room.

**T1 proved: `t1 c sty` for every `c` and both styles (`T1.t1_ok`,
`t1_both`, which also gives `t1_local`), no `requires`.**
- `T1Re` (60): the store after `m + 1` events is one step from the store
  after `m`; a prefix of the program runs the same stores; a legal
  program's objects have a field (`rpos`, for the bound on a pointer).
- `T1Tr` (344): a reference event on the replay's world.  A value is a
  word as it is, or the renamed block's address plus the offset (`tv`).
  Where the original run performed the event on the same reference
  store (`wit`), the translation is legal and is the event renamed
  (`tev_exists`): a pointer's offset stays good since both blocks hold
  the same reference object, so have the same shape (`ocorr_shape`,
  then `resolve_move`); a field can hold it (`rich`, the heap bounds).
  The renamed event determines the reference event (`ev_unique`, from
  `clean` and injectivity), and a renamed value list is unique
  (`vlist_unique`, for (S2)).
- `T1Ext` (422): a transparent run cut at a point, or as the prefix of a
  longer run, stays transparent with the program so far (`tr_cut`,
  `tr_pre`); it extends by collector events (`tr_coll_run`) and by a
  program event that is the next reference event renamed (`tr_mut_step`,
  part 1's step lemmas plus `ev_unique`).  The chunks: a whole cycle
  from an idle configuration (`cyc_chunk`, by T2's `stw_build`), a minor
  collection (`min_chunk`), a program event (`prog_chunk`); the event to
  perform next (`trans_at`).
- `T1Rep` (573): the replay.  It starts with `take s es` and T2's whole
  cycle, then performs `prog`'s events in turn, idle and not stopped
  between them (`lst`).  A plain event is performed.  A major allocation
  is performed if the allocator gives room; otherwise a whole cycle and
  a minor collection: out of room is (S3); then a whole cycle, and the
  allocation is performed or refused (S1).  A young allocation is
  performed if the nursery has room; otherwise a whole cycle and a minor
  collection: out of room is (S3); then it is performed or (S2).  Each
  event is one the original run performed (`good`, from part 1's
  `tr_upto` on `es` and `names_reachable`).  `t1_run2`: both parts for
  one run.
- `T1` (80): `t1_ok`, `t1_both`.  The solver does not match `t1` against
  the same formula stated elsewhere, so `T1` states it word for word
  (`t1_body`) and proves `t1 == t1_body` by `trefl` (a tactic step, no
  assumption).

**No new gap.**  Changed: `Transp` (`names_reachable` and the hypothesis
on part 2, §16.17; (S3) for major allocations).  `Top.T1` is in
`ROOT_MODULES`.

**Checking** (no `--retry`; the part 1 modules rechecked since `Transp`
changed):

| Module | seed 0 | seed 1 | seed 2 |
|---|---|---|---|
| `Transp` | 2 s | 2 s | 2 s |
| `TrRef` | 1 s | 1 s | 1 s |
| `TrVis` | 5 s | 4 s | 4 s |
| `TrGen` | 4 s | 5 s | 4 s |
| `TrIP` | 4 s | 5 s | 4 s |
| `TrEvA` | 13 s | 22 s | 5 s |
| `TrEvB` | 85 s | 83 s | 81 s |
| `TrEvC` | 73 s | 72 s | 65 s |
| `TrEvD` | 52 s | 55 s | 50 s |
| `TrMinA` | 3 s | 4 s | 3 s |
| `TrMinB` | 10 s | 11 s | 11 s |
| `T1Run` | 18 s | 18 s | 24 s |
| `T1Re` | <1 s | 1 s | <1 s |
| `T1Tr` | 10 s | 10 s | 13 s |
| `T1Ext` | 17 s | 27 s | 18 s |
| `T1Rep` | 16 s | 16 s | 16 s |
| `T1` | 3 s | 2 s | 2 s |

**The build.**  `gmake -j6 verify` from an empty `_cache` in a scratch
worktree (default `--retry 3`, as CI): 527 cache files, 394 modules
verified (all T1 modules among them), 0 errors, 80 min.

---

## 17. Witness runs: the pages collector

The user's request (2026-11-25): the pages witness runs in both styles, as
for first-fit (§14, §15).  The runs are symbolic, under explicit size
hypotheses (never an `assume`), and start from a heap built through the
page allocator.  They need roots, reachable and unreachable objects, every
kind of event, and a barrier write that darkens.  They need minor
collections inside a cycle that promote live young objects: one holding an
infix pointer into an old closure, one holding an integer that reads as an
infix header.  Every hypothesis of `gc_correct`, T1 and T2 must be shown to
hold.  Also add a coalescing case to the first-fit runs, if it fits.

Both pages runs are built and checked, with every hypothesis shown
(§17.5).  The first-fit coalescing case is not built (§17.7).

### 17.1 Method: describe the blocks in use; follow the contracts

The first-fit runs track an exact model heap in closed form (§14.2).  That
does not carry over to pages:
- the free pages and the free slots of a pool page are abstract in number;
- a free slot's link field is part of the model;
- page and slot addresses are products with the abstract page size, which
  is nonlinear arithmetic.

So a pages configuration is described relationally, by `PWDesc.holds x d`:

- its phase, its nursery (the minor state, and the model nursery it
  represents), its roots, and an empty remembered set;
- the allocator's invariant and a page budget, `PWPages.kinds_ok st j`:
  pages from `j` on are free, and every page is free or a pool page;
- its blocks in use, read on the canonical model `cabs`.  Each one is
  described by `d.db`: its size and tag, its colour, whether it is live or
  garbage, and its fields.  A block that is not described is not in use.
  - While sweeping, a live block has the colour rule's colour: black where
    unswept, white where swept.
  - A garbage block is white and unswept while it is in use, and its fields
    are not tracked.  Any sweep step may free it.

Where the allocator puts a block is never computed.  The address is the
allocator's own answer (`PWAlloc.aaddr`), and the copies a minor collection
makes are its forwarding map (`PWMinor.mfwd`).  Each step is a lemma that
takes one description to the next, from the component's contract, which is
sealed so the solver uses only the instance it needs (`PWDesc.cok`,
`cok_hyps`):

| Module | Event | Source of the facts |
|---|---|---|
| `PWAlloc` | `EAlloc` | `alloc_at`, then the byte barrier's Fill |
| `PWMut` | `EWrite`, `ERead`, `ERoots`, `EYoungAlloc` | `ByteBarrier.bwrite_cabs`, darkening included |
| `PWMark` | `EStart`, `ESlice` | byte mark on the model (`bstart_cabs`, `scan_obj_cabs`); `ESlice` scans the grey block the mark finds (`fg`) |
| `PWMinor` | `EMinor` | `minor_at` |
| `PWSweep` | hand-over, steps, end | sweep contract |

Two facts are about pages themselves (`PWPages`):

- **Room.**  While the budget leaves a free page, every small allocation
  succeeds (`room_of`, via `PagesFits.pfits_room`).
  - A small allocation changes the kind of only the first free page
    (`Witness.small_kinds`), so it costs one page (`palloc_kinds`).
  - The sweep's start and steps cost nothing (`pstart_kinds`, `pstep_kinds`).
  - A minor collection's page state is the replay of its queue
    (`PromoteRun.qok`), at one page per promotion (`replay_kinds`).  Its
    queue holds distinct nursery objects, so at most two
    (`PWFold.minor_kinds`).
- **The sweep's length.**  `nsw` counts the units left from the cursor.
  While it is positive the sweep is not done (`nsw_succ`); at 0 it is done
  (`nsw_done`).  The runs perform exactly `nsw` sweep steps
  (`PWSweep.sweeps`), so their event lists are a fixed prefix, `nsw` sweep
  steps, and a fixed suffix.

The minor collection is never `OutOfRoom`.  The contract justifies
`OutOfRoom` only by an `alloc_fold` that fails, and every such fold over at
most the two nursery blocks succeeds while the budget lasts
(`PWFold.fold_some`, `no_oor`).

### 17.2 The hypothesis

`PWPre.pw_room`: `12 <= n_pages /\ 4 <= ywords`.
- **Pages.**  The budget is one page per allocation and two per minor
  collection.  The incremental run makes 5 allocations and 3 minor
  collections, so 11 pages; the sequential run needs 10.
- **Nursery.**  4 words hold two one-field young blocks.
- **Small blocks.**  `small_max >= 17` follows from the parameters' C5 and
  `n_small = 16` (`PWFold.smax`), so every block of the runs is small.

The real configuration meets the hypothesis by far: thousands of pages,
and a nursery of 256 words.

### 17.3 The runs

Blocks: A `[B; 1]`, B `[K+2]`, C `[B]` (garbage from 6), K a closure
`[1; infix_word 2; 1]`, D `[B]` (incremental only).  `k` is the number of
sweep steps (`ksw`); it is positive (`PWSeqF.ksw_pos`, `PWIncF.ksw_pos`).

**Sequential** (`PWSeq.es_seq`):

| # | Event | Phase | What happens |
|---|---|---|---|
| 0-3 | `EAlloc` ×4 | idle | A, B, C (holding B), K, through the page allocator |
| 4-5 | `EWrite` ×2 | idle | A.0 := B; B.0 := K+2 |
| 6 | `ERoots [A]` | idle | |
| 7 | `EStart` | idle | A grey; A, B, K reachable (K only through B's infix pointer); C in use and unreachable |
| 8 | `EMinor` | marking | empty nursery |
| 9-11 | `ESlice` ×3 | marking | A (greys B), B (greys K through the infix pointer), K |
| 12 | `EHandover` | marking | |
| 13 | `EMinor` | sweeping | empty nursery |
| 14 .. 13+k | `ESweep` ×k | sweeping | C freed; A, B, K whitened |
| 14+k | `EEnd` | sweeping | |
| 15+k | `ERead A.0` | idle | B into a root |
| 16+k, 17+k | `EYoungAlloc` ×2 | idle | Y1 `[K+2]`, Y2 `[infix_word 2]` |
| 18+k | `ERoots [A; Y1; Y2]` | idle | |
| 19+k | `EMinor` | idle | promotes Y1 and Y2 |

**Incremental** (`PWIncB.es_inc`):

| # | Event | Phase | What happens |
|---|---|---|---|
| 0-6 | as sequential | idle | |
| 7 | `EStart` | idle | A grey |
| 8 | `EAlloc [B]` | marking | D, black |
| 9 | `EWrite A.0 := 1` | marking | the barrier darkens B, white to grey |
| 10-11 | `EYoungAlloc` ×2 | marking | Y1 `[K+2]`, Y2 `[infix_word 2]` |
| 12 | `EMinor` | marking | promotes Y1 and Y2 to black copies; roots rewritten |
| 13-15 | `ESlice` ×3 | marking | A, B and K, in the order the mark chooses (§17.4) |
| 16 | `EHandover` | marking | |
| 17-18 | `EYoungAlloc` ×2 | sweeping | Y1, Y2 again |
| 19 | `EMinor` | sweeping | promotes both again, through the sweeping allocator |
| 20 | `ERoots [A; D]` | sweeping | |
| 21 .. 20+k | `ESweep` ×k | sweeping | C freed; the copies, D, B, K whitened (floating garbage) |
| 21+k | `EEnd` | sweeping | |
| 22+k | `ERead D.0` | idle | B into a root |
| 23+k | `EMinor` | idle | empty nursery |

### 17.4 Marking with two grey blocks

After the write at 9, A and B are both grey.  A slice scans the lowest
grey block, but the addresses are never computed, so their order is
unknown.  `PWIncA.slice_dx` gives the next description for whichever grey
block the mark finds (`PWMark.fg`): it turns black, and its white targets
turn grey.  The run follows both possible orders:

| After slice | Possible colours (A, B, K) |
|---|---|
| 1 | (black, grey, white) or (grey, black, grey) |
| 2 | (black, black, grey) or (grey, black, black) |
| 3 | (black, black, black) |

So every slice is enabled whichever order the mark takes.  The hand-over
comes with nothing grey, and every pointer of a dark block leads to a
black block.

### 17.5 What is proved

Every statement below is under `pw_room` only (`GC.Spec.Top.PWHyps`).

- **`room_ok`**: `components_ok pc` (`PagesComps.pages_components_ok`;
  `pw_room` gives `n_pages > 0`).
- **`seq_hyps`, `inc_hyps`**: for each run, with its cycle from 7 to
  14 + k (sequential) or 21 + k (incremental), `all_hyps`:
  - `components_ok`, `run_ok`, `run_hyps`: every hypothesis of
    `gc_correct` and `gc_correct_local`;
  - `no_fail`: the hypothesis of T1;
  - `is_cycle`: T1 part 2's and T2's;
  - for every reference program the run is transparent with,
    `names_reachable` (§17.6);
  - a stop-the-world run that is itself a run with `run_hyps`: what
    `t2_local` assumes;
  - also `every_event`, and `k > 0`.
- **`seq_concl`, `inc_concl`**: so the theorems' conclusions hold of the
  runs, none vacuously:
  - (0)-(6);
  - a reference program that is transparent, names only what it reaches,
    and is replayed stop-the-world from the cycle's start (T1);
  - the equivalence with the stop-the-world run (T2).
- **`nontrivial`**:
  - **at the cycle's start:** A, B and K are reachable; C is in use and
    unreachable;
  - **C freed:** it is free after the cycle in both runs;
  - **darkening:** B is white before the write at 9 and grey after it;
  - **promotions:** the collections at 12 (marking) and 19 (sweeping) are
    `Done` and forward both young blocks.
- **Further facts:**
  - `PWSeqF.seq_start`: the only outside reference is A, and B's field is
    K+2;
  - `seq_minor_phases`: minor collections while marking, while sweeping and
    idle;
  - `seq_promotes`;
  - `PWIncF.inc_promotes` (Y1's field is K+2, and Y2's is `infix_word 2`,
    which `infix_hdr` reads as an infix header);
  - `inc_interleaves`: the program runs while marking (8-10) and while
    sweeping (17, 20).

### 17.6 T1 part 2's hypothesis

`names_reachable prog` concerns the reference program that T1 provides.
`GC.Spec.Top.TrNames.names_of` shows it for every program the run is
transparent with, provided every program event of the run names only:
- blocks reached from a root along major fields, or
- young roots (`enamed`).

That is because a path from a root is a path in the reference store
(`rp_rreach`).  `PWNamesS.seq_named` and `PWNamesI.inc_named` check
`enamed` at every event of both runs.

### 17.7 Coalescing for first-fit: not built

*Built 2026-11-30 as a separate run (§18.18).*

The coalescing case was optional.  The pages stage took 23 modules, so it
was not done.  §15.5 still holds: it needs a new layout shared by both
first-fit runs, which changes their first events.  It also needs a model
lemma for the sweep's merge case, and the free list's shape after the
merge.

### 17.8 What the runs do not show

- **No large objects.**  Every block is small, so the allocator's large
  path and run sweeping are not exercised.
- **No allocation after a sweep step.**  The sweeping-phase events (the
  incremental run's young allocations and its minor collection) all come
  before the first sweep step.  The promotions at 19 go through the
  sweeping allocator with no page yet swept.
- **Addresses, pages and the sweep's order are never computed.**  The
  runs show what every description says, whatever the allocator chooses.
- **No young write.**  `EWrite` on a young block does not occur;
  `every_event` counts `EWrite` on major blocks only.

### 17.9 Files and checking

- **New** (23): `GC.Spec.Top.PWPages`, `PWDesc`, `PWAlloc`, `PWMut`,
  `PWMark`, `PWSweep`, `PWFold`, `PWMinor`, `PWRun`, `PWPre`, `PWCyc`,
  `PWSeq`, `PWList`, `PWSeqF`, `PWIncA`, `PWInc`, `PWIncB`, `PWIncF`,
  `TrNames`, `PWNames`, `PWNamesS`, `PWNamesI`, `PWHyps`.
- **Changed**:
  - `Makefile`: `PWHyps` added to `ROOT_MODULES`;
  - this document: §14.7, and §17 added.
- **No new gap.**  There are no admits and no assumes; every local rlimit
  is at most 40.

**Checking.**  Each new module was checked at Z3 seeds 0, 1 and 2,
without `--retry`, after removing its `.checked` file, in dependency
order.  Times are per module, in seconds:

| Module | seed 0 | seed 1 | seed 2 |
|---|---|---|---|
| `PWPages` | 7 | 6 | 8 |
| `PWDesc` | 17 | 17 | 16 |
| `PWAlloc` | 27 | 24 | 28 |
| `PWMut` | 118 | 130 | 128 |
| `PWMark` | 249 | 270 | 262 |
| `PWSweep` | 185 | 185 | 179 |
| `PWFold` | 125 | 124 | 109 |
| `PWMinor` | 149 | 149 | 145 |
| `PWRun` | 53 | 48 | 44 |
| `PWPre` | 476 | 472 | 467 |
| `PWCyc` | 299 | 302 | 295 |
| `PWSeq` | 71 | 71 | 71 |
| `PWList` | 5 | 5 | 5 |
| `PWSeqF` | 96 | 97 | 97 |
| `PWIncA` | 191 | 191 | 191 |
| `PWInc` | 234 | 236 | 235 |
| `PWIncB` | 47 | 48 | 48 |
| `PWIncF` | 187 | 187 | 187 |
| `TrNames` | 6 | 6 | 6 |
| `PWNames` | 38 | 37 | 37 |
| `PWNamesS` | 81 | 82 | 83 |
| `PWNamesI` | 44 | 41 | 42 |
| `PWHyps` | 15 | 15 | 15 |

Three modules failed at seed 1 or 2 and were made more robust; each was
then rechecked, with every module after it, at all three seeds:
- **`PWFold`:** `fold_one` was split.  Its inner step is now the top-level
  `fold_inner`, and its rlimit came down from 60 to 40.
- **`PWRun`:** the per-step check that no allocation fails is sealed
  (`asucc`), so the allocator is not unfolded inside the list predicate.
- **`PWNamesS`:** the suffix case is now a separate lemma (`named_tail`).


**The build.**  `gmake -j6 verify` ran from an empty `_cache` in a scratch
worktree, with the default `--retry 3` as in CI.  It exited 0 and wrote
550 cache files (the 527 of §16.18 and the 23 new modules), with 0 errors
and no warning from the new modules, in 76 min.

## 18. Plan: the Pulse code under `gc_correct`, T1 and T2 (design only)

The theorems so far are about runs of the model's components (`pc` for
pages, the first-fit `comps`): records of ghost functions on the byte
heap, each one an F* spec function (`AT.alloc_tag`, `SA.step`,
`Promote.collect`, `MStart.darkened`, ...).  This section plans how to
make them cover the Pulse code that is extracted and runs.  Nothing in it
is built.

### 18.1 What "covers the code" means

Every Pulse entry point that matters already ends in an exact equality
with a ghost spec function (§18.2).  The contracts' component functions
are, mostly, the same spec functions.  So the link is equational, not a
simulation:

- **A representation of a configuration.**  A new slprop
  `crep (x: config) (c: concrete)`:
  - `is_heap h g` with `g == x.w.cmaj`;
  - the allocator's concrete state (`pages_st t st` with `st == x.ast.ps`,
    or the first-fit `fp_ref` and phase record);
  - `is_minor` with `mst d b` young-represented as `x.w.cyng`;
  - the roots array and the remembered set as `x.w.croots`, `x.w.crem`;
  - the mark's state (stack, overflow flag, scan positions; see U1);
  - `pure` facts: `x.ast.lo == low g`, the phase, the sweep progress
    (ghost).
- **One wrapper per event kind.**  For each event `e` the wrapper calls the
  Pulse code and ensures `crep (step pc x e) c'`; its precondition is the
  event's enabling condition and the run's hypotheses at that point
  (`run_hyps`), plus the code's own obligations (`modify_ok`, a zeroed
  forwarding array, ...).
- **The end theorem.**  Any sequence of wrapper calls from `init` produces
  ghost configurations that are `exec pc es` for the event list `es` the
  calls spell; so `run_ok`, `run_hyps` and `no_fail` are facts about the
  calls, and `gc_correct`, T1 and T2 apply to them.  What chooses the calls
  (the C driver, the OCaml runtime) stays outside, and so do the
  obligations it must meet (§18.5).

A code run is a special case of a model run.  Where the code asks more
than the model (the nursery empty at `Start`, no store into a closure), the
caller must provide it; the theorems still apply because they hold of
every run.

Two bodies of code run:
- **Pages:** the Pulse page allocator, sweep and minor collection
  (`GC.Impl.Pages.*`), extracted to `mark-and-sweep/pages-c`.  It is not
  in the OCaml runtime; it has no Pulse mark or barrier of its own.
- **First-fit, generational:** `GC.Impl.Allocator`,
  `GC.Impl.FusedSweepCoalesce` and akhil's `GC.Gen.Impl.*` (minor
  collection, mark slice, start, barrier).  This is what the OCaml runtime
  calls (`generational/ocaml-integration/verified_gc/alloc_gen.c`).

### 18.2 Component by component

| Component | Pulse code | Proved equal to | The contract's function | Missing link |
|---|---|---|---|---|
| Page allocator | `Pages.AllocInc.alloc_ph` | `AT.alloc_tag ph g st wz tag`; on `0` the heap and state unchanged | `PagesAlloc.palloc` = `AT.alloc_tag (iph ph) (gl g s) s.ps sz (tg tag)` | L1 (low bytes), L2 (wrapper) |
| Page init | `Pages.Init.init` | `In.init_heap g`, `In.init_state`, any `g` | `pinit` from `Init.init_heap zero_heap` | L1, U6 |
| Page sweep | `Pages.Sweep.start_sweep`; `SweepInc.sweep_unit`, `sweep_slice` | `SSt.start_sweep st`; `SA.step g st vp`; `Inc.slice_from g st c budget` | `pstart` = `SS.start_sweep`; `pstep` = `SA.step` at `q = nextu s.ps.pm cur` | L3 |
| Pages minor | `Pages.Minor.minor_collect` (`_idle`, `_marking`, `_sweeping`) | the fields of `Promote.collect a ms g st rs`, `a` the phase's `tal` | `PagesMinor.pcollect` = `P.collect (ptal ph st) ms (gl g st) st.ps roots` | L4, U3, U5 |
| First-fit allocator | `GC.Impl.Allocator.allocate` | `AC.alloc_phase s fp ph wz tag` | `FFAlloc.ffres` = `AP.alloc_at (gph ph) (gl g s) s.fp`, by definition `alloc_phase` | L1, L5 |
| First-fit init | `Allocator.init_heap` (the bridge writes its own blue block instead) | `init_heap_spec` | `FFAlloc.ffinit` | U6 |
| First-fit sweep | `FusedSweepCoalesce.sweep_slice_impl` | `SL.sweep_slice` (budgeted) | `FFSweep.ffstep` = one `FS.sweep_step` | L6 |
| Mark start | `GC.Gen.Impl.start_cycle` (needs the nursery empty) | `MStart.darkened s rs` | `ByteMark.bstart` = `MStart.darkened cmaj (start_ws w)`, roots and nursery fields | L7 |
| Mark slice | `GC.Gen.Impl.MarkSlice.mark_slice` | relational: `S.mark_steps s sp s2 sp'`, stack, budget, overflow | `ByteMark.bslice`: blacken the lowest-address grey block | **U1** |
| Barrier store | `GC.Gen.Impl.Barrier.modify_field` | `GB.modify_heap`, `GB.modify_records` | `ByteBarrier.bwrite` (equal to `modify_heap` under conditions: `bwrite_idle_real`, `bwrite_marking_real`) | L9, U3 |
| Barrier Fill | `Barrier.initialize_field` (one slot) | `write_word`, `initialize_records` | `binit` (a whole block) | L10 |
| Generational minor | `GC.Gen.Impl.minor_collect(_with)` | `cheney_collect_spec_with ph (phase_free ph) ...` | `FFMinor.pcollect` = `Pages.Promote.collect (fftal ph)` | **U4**, L11 |
| Nursery allocation | the C fast path (`Alloc_small`); `MinorHeap.minor_alloc` has no functional spec | -- | `Young.yalloc`, a bump from the bottom | **U2** |
| Roots | C: `caml_do_roots`, `caml_ref_table` | -- | `PagesLive.roots_of` = young roots ++ remembered slots' young values | U3, trusted |

The only `assume val` under all of it is `platform_fits_u64`
(`GC.Impl.Heap`, duplicated in `GC.Gen.Impl.MinorHeap`).  There are no
admits in the Pulse code or the spec functions it is proved against.

### 18.3 Gaps that look unprovable as stated

- **U1. The mark slice.**  The contract's `mark` is `{ mstart; mslice :
  t -> GTot t }`, and `ByteMark.bslice` is one deterministic function
  (the lowest-address grey block, scanned whole, from `scan_none` back to
  `scan_none`).  akhil's Pulse slice takes a stack (LIFO), a budget, a
  partly scanned object kept across slices, and an overflow rescan; its
  postcondition is relational (`S.mark_steps`).  It is not `bslice`, and
  its module is read-only.  Options:
  - (a) **recommended:** give the mark a state and make the slice a
    relation: `mstate : Type0`, `mslice_rel : t -> mstate -> t -> mstate
    -> prop`, with the contract `mark_slice_at` (already relational on the
    model) required of every related pair.  The pages and first-fit
    instances would take `S.mark_steps` with `MS.marking_cache` as the
    relation, reusing akhil's shape lemmas.  This changes the
    specification: `Run.step` stops being a function at `ESlice` (the
    event must carry the outcome, or the run becomes a relation), and the
    run invariant's clause (6), T1's replay and T2's construction must be
    rechecked for the mark events.  Large.
  - (b) a new Pulse marker that computes `bslice`.  Finding the
    lowest-address grey block needs a scan per slice; that breaks the
    rule that verified code be as fast as the prototype.  Not
    recommended.
  This is the decision that gates §18.7's step 4.
- **U2. The nursery's layout.**  The OCaml runtime allocates young objects
  top-down in C (`Alloc_small` in `memory.h`), and the bridge sets the
  bump to the bytes used (`alloc_gen.c` around line 1237, which says the
  verified `[0, bump)` layout does not hold).  `Young.yrepr` reads the
  nursery bottom-up (`ycabs`).  The C fast path stays trusted either way;
  to state its obligation, `yalloc` and `yrepr` need a top-down instance.
  This is a change of the instance (`rep`), not of a theorem, but the
  minor collection's proofs read the nursery through `Young` facts and
  would be rechecked.  Medium.  The pages code does not run in OCaml, so
  for it the bottom-up layout can be kept.
- **U3. The remembered set.**  `ByteBarrier.remember` adds `(o, i)` at
  every young store, at the front of a list, duplicates included;
  `roots_of` takes the slots in that order, and the promotion's addresses
  depend on the order of the roots.  The C table holds each slot once, in
  insertion order (`modify_records` reports "add" only if the old value
  was not young).  The configurations differ in their bytes, so the
  equality in §18.1 fails.  Options:
  - (a) **recommended:** change the barrier instance to remember a slot
    once, at the back (the table's order), and reprove `barrier_ok`
    (small) and the minor collection's root facts (medium);
  - (b) prove that duplicates after the first do not change
    `Promote.collect` (they are forwarded) and trust the bridge to pass
    the table in the model's order; fragile.
- **U4. The first-fit minor collection.**  The first-fit contract's
  collection is our `Pages.Promote.collect (fftal ph)`; the Pulse code is
  proved against akhil's `cheney_collect_spec_with`.  `Promote` was
  copied from akhil's statement for statement and then generalised
  (§12: infix pointers resolved only where followed, every copy through
  the `tal`), but no lemma equates them.  The equality is provable in
  principle, by induction on the Cheney loop, given `fftal ph`'s
  allocation equals `AP.alloc_at ph` (`FFAllocOk.ffree_of` already
  matches `GI.phase_free`).  Medium-large; risk medium-high where the two
  loops' invariants differ (the forwarding of infix addresses).
- **U5. A failed promotion.**  The pages `minor_collect` returns `ok`, and
  nothing ties it to `Promote.collect`'s `OutOfRoom` (`Cheney.fst` returns
  `not !oom`).  Strengthen the postcondition of
  `GC.Impl.Pages.Cheney.promote_all` (ours).  Small.
- **U6. Initialisation.**  The pages `init` is proved from any heap; the
  contract starts from `zero_heap`.  Either prove that `init_heap` writes
  every word the representation reads (then the start heap does not
  matter; small) or require zeroed memory from the caller (trusted).  For
  first-fit the bridge writes the first blue block itself; switch it to
  the verified `init_heap` or keep that trusted.

### 18.4 Linking lemmas

| Id | Lemma | Size | Risk |
|---|---|---|---|
| L1 | Along a code run `x.ast.lo == low x.w.cmaj`, so `gl g s == g` (`set_low_self`); the code needs no low-byte state | small | low |
| L2 | `alloc_ph` as `palloc`: tag `nat`/`U64`, `iph` drops the ghost progress, `NoRoom` keeps `(g, s)` | small | low |
| L3 | `sweep_unit` at `q = nextu` is `pstep` (the cursor search moves to a ghost argument, or into Pulse); `sweep_slice` is `k` `ESweep` events (`slice_from` as iterated `nextu` and `SA.step`); `freed_words` ghost | small-medium | low |
| L4 | pages `minor_collect` as `pcollect`: the forwarding map from `represents_fwd farr`, the rewritten roots as `map fwdv croots`, `ok` as U5, the roots as U3 | medium | medium |
| L5 | `allocate` as `ffres`: the phase record's caches are `state_at` (`phase_rel`), `ffst = { fp; lo }` | small | low |
| L6 | `sweep_slice_impl` is `k` `ESweep` events (`SL.slice_is_steps`, `sweep_slice_phase`) | small | low |
| L7 | with an empty nursery `start_ws w` is the major roots, so `bstart` is `start_cycle`'s `darkened` | small | low |
| L8 | the mark slice: after U1(a), `mark_slice`'s postcondition is the instance's relation | small after U1 | -- |
| L9 | `modify_field` as `bwrite`: the existing `bwrite_*_real` lemmas, `modify_records` as `remember` after U3, `modify_ok` from `run_hyps` plus "no store into a closure" (trusted, §18.5) | small-medium | medium |
| L10 | a Fill is `initialize_field` over the block's fields: fold equals `binit` | small | low |
| L11 | generational `minor_collect` as `FFMinor.pcollect`: U4 plus L4's roots and forwarding | medium | medium |
| L12 | the glue: `crep`, one wrapper per event, and the end theorem of §18.1 | medium | low |
| L13 | the run invariant gives each Pulse call's precondition: `GI.phase_shape`, `heap_ok` (well formed, dense), `ref_table_sound_with`/`covers_with`, `MS.marking_cache` | medium | medium |

L13 deserves a word.  The Pulse calls ask for akhil's invariants
(`phase_shape`, `heap_objects_dense`, the ref table's soundness and
coverage), which the model's run invariant does not state in his terms.
For first-fit his preservation lemmas carry them along a run of his spec
steps; we would show the model's steps are those steps.  For pages,
`heap_objects_dense` of a page heap must be checked (to check: it is
`heap_ok`'s only allocator-dependent clause in `MarkSlice`).

### 18.5 What stays trusted

These become explicit hypotheses of the end theorem (preconditions of the
wrappers), not silent assumptions:
- **The C bridge.**  Root gathering (`caml_do_roots` into a fixed array of
  2^18, dropping non-blocks, atoms and out-of-heap values; appending the
  remembered slots' young targets); writing the rewritten roots back;
  resetting the table.  Root validity is checked only under `DEBUG`.  The
  order in which it passes roots matters for U3.
- **The remembered set** (`caml_ref_table`), stored in C.
- **Young allocation** (the inline fast path, U2), and the obligation that
  a new block's fields are initialised before the next collector call.
- **The mutator's obligations:** no store into a closure (`modify_ok`
  asks for it; the model allows it), stores only into blocks in use, reads
  of fields only.
- **Platform and build:** `GC.Impl.ArrayWord` (little-endian loads and
  stores in C), `GC.Spec.ZeroAddr` (extern `zero_addr`, `heap_size_u64`
  and their axioms), `platform_fits_u64`, the runtime override of
  `minor_heap_size` with `krmlinit_globals`, KaRaMeL and the hand patches
  in `generational/PATCHES.md`.
- **Policy:** when to slice, sweep, promote or finish a cycle (pacing,
  triggers, `ensure_room_for_promotion`).  The theorems hold for every
  order of events, so policy needs no proof, only that it calls wrappers.  In pages
  mode the bridge also checks, before a minor collection, that the page
  heap has room for two nurseries (free pages, not free slots), and
  otherwise finishes the cycle or runs a full collection (§18.23,
  §18.24).
- **Missing runtime features:** finalisers, weak references and ephemerons
  fail early: `runtime_gen.patch` refuses them at creation, in
  `caml_ephemeron_create` and `generic_final_register` (§18.29);
  nothing about them is claimed.
- **The pages start state** (the user's decision, 2026-12-05, §18.22).
  The runtime starts pages mode with `init3` minus its `zero_heap`
  (`vergc_pages_init3_nozero`, appended to the build's hooked copy of the
  C by `verified_gc/pages/hook_allocate.py`; the snapshot is unchanged):
  the layout step `init`, `pr := 0`, `cr := 0`, `minor_heap_reset`,
  `tn := 0`, on a major heap from `calloc`.  That the heap is zero is
  trusted, as first-fit's start state is.  **To remove it (option 2):**
  zero from `zero_addr` in `Pages.Top` and its spec, after PR #66 merges.
  (Done another way on 2026-12-21: `TopRt.init_rt` is proved and requires a
  zero heap; only that precondition is trusted.  See §18.22.)
- **Gap: the first-fit nursery's shape at a minor collection** (the
  user's decision, 2026-11-28, option (a) of §18.11).  The first-fit
  minor wrapper calls akhil's `minor_collect_with`, whose precondition
  asks of the nursery `minor_guards_complete` (every aligned word that
  reads as a non-infix header with room starts an object) and
  `minor_infix_wf` (every word that reads as an infix header lies in a
  closure at its encoded offset).  Both are about every nursery word, not
  only the objects, so a field holding an integer whose bits read as a
  header can break them; the model's runs do not give them.  The wrapper
  takes them as an explicit precondition the caller supplies (akhil's
  "trust assumption on the mutator"); the rest of akhil's precondition
  (`minor_wf`, the major half, the remembered set, the roots) is proved
  from the run.  Only that wrapper (and the start wrapper, which runs a
  minor collection first) asks it: the mark slice, the start of the cycle
  and the barrier are called through entry points that take the major
  heap and the mark state only.  Removing it is option (c) of §18.11 (our
  own Pulse promotion, which asks the guards only at the addresses it
  forwards).  **Removed** on 2026-11-29 (§18.14).
- **First-fit's invariant at the runtime's minor collection** (the
  user's decision, 2026-12-01, option B+ of §18.20).  When the runtime
  calls our first-fit minor collection (`GC.Impl.FFMinorGen.minor_collect`,
  under `VERGC_MINOR=ff`), the caller supplies, beside akhil's
  `minor_collect` precondition, `FFWrite.fshape (iph ph) s fp`: every
  block in use has a field (`FFAlloc.nz`), and, idle, the sweep's
  invariant at a finished cursor (in particular no two adjacent free
  blocks); while marking or sweeping, the walk reaches the end of the
  heap.  akhil's collector state does not state it, though his runtime
  keeps it (his `allocate` asks wosize >= 1, the bridge maps a request of
  0 to 1, and his sweep coalesces).  It is checked at run time under
  `VERGC_CHECK_HEAP=1` (a walk of the major heap before each minor
  collection).  **To remove it (B++):** prove that akhil's other entry
  points (`allocate`, the barrier, `start_cycle`, `major_slice`, heap
  set-up) keep `fshape`, in our own modules.

### 18.6 akhil's run model, and what can be reused

`GC.Gen.Run.Step` defines a run of the real state (nursery, byte heap,
free list, phase, scan position, ref table) whose collector steps call the
spec functions his Pulse code is proved against:
`cheney_collect_spec_with` (minor), `MStart.darkened` (start),
`GI.major_slice_post` (a slice: `mark_steps` while marking,
`SL.phase_slice` while sweeping), `GB.modify_heap`/`modify_records` (the
barrier); the major allocation is relational, tied to first-fit by
`Invariant.alloc_phase_major_alloc_step`.  `GC.Model.Represents`
(generational/spec) relates that state to `GC.Model.Ideal`'s object graph
through a map from blocks to object ids; `Simulation.simulation` and
`Hoisted.hoisted_isomorphic` are his end results.  It is first-fit and
generational only; nothing in it mentions the pages functions.

Reusable read-only:
- **His Pulse equalities** are the ones §18.2 uses for first-fit, mark
  and barrier; no new Pulse proof is needed there.
- **Invariant carriers for L13:** `GC.Gen.Incremental`'s
  `mark_steps_shape`, `mark_slice_shape`, `phase_slice_shape`,
  `minor_keeps_phase_shape`; `GB.modify_phase_shape`,
  `modify_heap_facts`, `modify_ref_table`; `MStart.mark_start_shape`; and
  the run-level `Invariant.Collector`, `Invariant.Minor`,
  `Invariant.SweepSlice` lemmas.
- **For U1(a):** his `mark_slice_post`/`S.mark_steps` is the relation to
  adopt, with its shape lemmas.
- **For U4:** `GC.Gen.Cheney.Soundness` and
  `MinorCollectForwarding.normal_image_reachable_subgraph_isomorphism`
  describe what his collection forwards; they may shorten the equality
  proof.
- **Trusted obligations:** his list (`Gen.Impl.fsti` 528-604,
  `nursery_trusted`, the nursery frames) overlaps §18.5; the two should be
  stated once and shared.

Not reusable as is: `Represents` and the simulation target the ideal graph,
not the model heap `mheap`, and his `Hoisted` result overlaps T2 for a
different model.  Linking the model's runs to his runs (instead of to the
Pulse code) would give a second route for first-fit; it is not needed for
this plan.

### 18.7 Order of work

0. **Decisions** (the user's): U1 (the mark's state and relation), U3 (the
   barrier's remembered set), U2 (a top-down nursery instance, if the OCaml
   runtime is in scope).
1. **Pages, without mark and barrier** (our code, every equality exact):
   L1, U5, U6, L2, L3, L12 for allocation, sweep and the program's events;
   about 5 modules, low risk.
2. **Pages minor collection:** L4 with U3; about 3 modules, medium risk.
3. **First-fit allocator and sweep:** L5, L6, and L13 for them; about 3
   modules, low-medium risk.
4. **Mark and barrier:** after U1, the mark instances redone as relations
   (ByteMark, the run invariant's mark clauses, T1/T2 at `ESlice`), then
   L7-L10 and L13 for marking; the largest step (10 or more modules), high
   risk, because it reopens proved theorems.
5. **Generational minor collection:** U4 and L11; about 4 modules, medium-high
   risk.
6. **The end theorems:** for each code base, every code run is a model run
   with its hypotheses; then `gc_correct`, T1 and T2 apply; and a
   constructive witness at the Pulse level (vacuity rule), e.g. the pages
   bench's driver as a sequence of wrapper calls.  About 2 modules.

Steps 1-3 need no change of specification and can start now.  Step 4
cannot start before U1 is decided.  Without it, the theorems can cover
allocation, sweep and minor collection of the running code, but not its
marking.

### 18.8 Progress

**Step 1 (pages allocation and sweep, with the glue): built.**  Three new
modules; no specification module changed.
- `GC.Spec.Top.CodeRun` (any collector): `cur es`, the configuration after
  the events `es`; `snoc`: an allowed event extends a run, and its
  configuration is `step`; `point`: at every point of a run the
  conclusions' facts hold, among them the allocator's invariant (so L13
  for the allocator comes from `gc_correct` itself).
- `GC.Spec.Top.CodePages`: L1 (`lo_ok`, kept by every wrapper, so
  `gl g s == g`); the page invariant the Pulse code asks for
  (`good_inv`); the initial configuration from a zeroed heap; L2 with the
  Fill as the words written in order (`fill_from`, `binit_fill`); the
  sweep's start, a step at `nextu` of the cursor, and `done_iff` (done
  exactly when no unit is left from the cursor); the root events.
- `GC.Impl.Pages.Top` (Pulse): `crep heap t pr cr sty es` (the heap, the
  page state, the phase code and the cursor represent `xc es`, a run of
  style `sty`); wrappers `init_top` (checks `n_pages > 0`, zeroes the heap,
  then `Init.init`: U6 closed with no trusted assumption), `alloc_top`
  (`alloc_ph`, then the Fill from an array of words), `handover_top`
  (`start_sweep`), `sweep_step_top` (finds the next unit, then
  `sweep_unit` as `ESweep`, or `EEnd` when none is left), and ghost
  `roots_top`, `read_top`.  Each ensures `crep` of the run one event
  longer.

Not yet covered: the mark and the barrier (step 4), so code runs reach
`Marking` and `Sweeping` only after step 4; the minor collection and the
nursery (step 2, U2); the budgeted `sweep_slice` as several events (a
loop of `sweep_step_top` does the same work); the wrappers are not in the
`pages-c` extraction.

**Step 2 (pages minor collection, with the nursery and the remembered
set): built.**  Decisions taken on the way (the user's): U3 as planned; U7,
a new gap, by "real failure"; the remembered set's soundness by a minor
collection inside the hand-over.

- *U3, the barrier* (`ByteBarrier.remember`): a slot is remembered once, at
  the back of the list, the order of C's `caml_ref_table`.  `barrier_ok` is
  reproved (`remember_ok`); the contract only asks for membership.
- *U7, a new gap: which promotions report `OutOfRoom`.*  `pcollect`
  reported `OutOfRoom` when `PromoteRun.wit` held: some live object would
  fail after some prefix of the queue, a counterfactual.  A promotion can
  succeed while `wit` holds (a large size class full after `k` promotions,
  the actual `k`-th promotion small), so the model stopped where the code
  went on.  Now `pcollect` reports `OutOfRoom` exactly when an allocation
  of the actual promotion failed (`Promote.Fail.failed`, the same loop with
  a flag).  A failure is a witness (`PromoteFail.promote_failed`, from
  `fn_failure`), so `oor_justified` still holds; without one, every root and
  scanned field is covered.  `PagesMinor`, `PagesDone`, `PagesMinorOk` are
  reproved; the pages witness runs show `Done` through the contract and are
  unchanged.  First-fit's `FFMinor` keeps `wit` until step 5.
- *U5*: the Pulse promotion's `ok` is exactly `not failed`
  (`Cheney.promote_all`, `Minor.minor_collect`): every forwarding step's
  flag is the model's (`Fail.one_*`).
- *Two preconditions the model's runs do not give* (no specification
  change; the Pulse code now asks only what it follows, as §12 did for the
  model):
  - akhil's `minor_infix_wf` (through `Loop.cpre`): the promotion's `Sim`,
    `TwoPass`, `Forward`, `Cheney` and `Minor` now start from `Loop.cpre_w`
    and ask `follow_ok` at each address they forward;
  - akhil's `minor_guards_complete` (his "trust assumption on the
    mutator"): a field can hold a word that reads as a header, so it fails
    on the model's nurseries.  The forwarding step now asks the guards only
    at the addresses it forwards (`Promote.Guard`: `fields_gd`, `roots_gd`);
    akhil's condition gives them (`gd_of_complete`), and so do the code's
    runs, where every young pointer the model resolves is an object or an
    infix address (`CodeGuard`).
- *The remembered set as a table* (`CodeMinor`): `tbl_ok` (the table's
  first `n` words are the remembered slots' field addresses, in order) and
  `rem_ok` (every remembered slot is a scannable field of a kept block,
  `Run.kept`).  `rem_ok` is kept by every event the code performs, through
  the run's exported clause (1a) (`CodeRun.step_facts`); the Fill adds the
  new block's young fields (`alloc_rem`, `ynew`).  From them the Pulse
  collection's `ref_table_sound_with` and `ref_table_covers_with` for the
  phase's allocator (`tbl_sound`, `tbl_covers`), and the remembered slots'
  young words, read through the table (`yrem_tbl_ok`, `roots_code`).  With
  `kept`, the one event that can break `rem_ok` is `EStart` (a block
  remembered while idle and unreachable at the start is no longer kept);
  step 4 must start a cycle with the remembered set empty.  The minor
  collection before the hand-over (the user's decision) makes it empty when
  the sweep starts.
- *Glue* (`GC.Impl.Pages.TopMinor`): `crep2` (step 1's `crep`, the nursery
  `is_minor` as the configuration's, the table, `rem_ok`, not stopped) and
  wrappers `init2`, `alloc2` (the Fill's young fields appended to the
  table), `yalloc2` (`EYoungAlloc`, a bump allocation; no event when there is
  no room), `minor2` (`EMinor`: the roots are the program's young roots,
  given by the caller, then the table's young words; `ok == false` stops
  the run, `stopped2`), `handover2` (`EMinor` then `EHandover`), `sweep2`,
  `roots2`, `read2`.  The roots buffer is a `Pulse.Lib.Vec` (sound
  allocation; `Array.alloc` is deprecated as unsound).

Not yet covered: `EWrite` (the barrier, step 4) and young writes and reads;
the mark (step 4: `handover2` takes `mark_done` after the collection as a
precondition); the program's young roots stay trusted (the caller passes
them); the forwarding array is zeroed at every collection (its size, the
nursery's words); the wrappers are not in the `pages-c` extraction.

**Step 3 (first-fit allocator and sweep): built.**  Two new modules; no
existing module changed (but `Makefile`, which adds `GC.Impl.FFTop` to
`ROOT_MODULES`); akhil's code is used as it is.
- `GC.Spec.Top.CodeFF`: the first-fit configuration after `es`, `good`
  (the run, L1, and not stopped: no event of this step stops a run);
  - L5: the model's allocation is `Cursor.alloc_phase` on the heap itself,
    which `Allocator.allocate` computes (`ffres_eq`); no room changes
    nothing (`alloc_none`); otherwise the Fill writes only the new block's
    body (`fill_body`), so the walk and every header stay
    (`FFFill.body_heads`), and the phase record's caches with them
    (`alloc_some`); `allocate`'s precondition (the free list ascending while
    sweeping) is the run's invariant (`alloc_ready`);
  - L6: a slice of the fused sweep (`SL.sweep_slice` from the derived state)
    is `SL.slice_count` events `ESweep` (`slice_go`, `slice_cfg`): each step
    is enabled (the sweep is not done before it) and keeps the derived
    state (`FusedSweep.Step.sweep_inv_incremental_step`); then `EEnd` when
    the cursor is done (`end_cfg`);
  - the start (`init_cfg`), the sweep's start at `zero_addr` with the start's
    caches (`handover_cfg`), the root events.
- `GC.Impl.FFTop` (Pulse): `crepf heap fp_ref phase sty es` (the heap, the
  free list's head and `Allocator`'s phase record, `phase_rel`, represent
  `xc es`); `initf` (a zeroed heap, then the model's initial block written
  directly: `Allocator.init_heap` puts a block of `heap_size / 8 - 1` words
  at `zero_addr`, which is the model's only when `zero_addr` is 0),
  `allocf` (`Allocator.allocate`, then the Fill), `handoverf`, `slicef`
  (`FusedSweepCoalesce.sweep_slice_impl` from the record; returns true when
  the sweep ended, with `EEnd`), ghost `rootsf`, `readf`.

Not yet covered for first-fit: the nursery, the minor collection (step 5,
U4), the mark and the barrier (step 4); as for pages, code runs reach the
sweep only after step 4.  For step 4, the start wrapper runs a minor
collection first (the user's plan): the remembered set is then empty at
`EStart`, the one event that can break `rem_ok` (above), and the nursery is
empty, which akhil's `start_cycle` asks for.

### 18.9 Open issue: the native nursery's layout (U2)

Established 2026-11-27.  Settled 2026-11-30 by PR #65 (§18.16).

- **Stock 4.14.2** (`ocaml-4.14-unchanged`, tag 4.14.2, unmodified):
  - the nursery is carved top-down: blocks are taken from
    `young_alloc_end` downwards (`runtime/minor_gc.c` 42-44, 49);
    `Alloc_small` decrements `young_ptr`, calls
    `caml_alloc_small_dispatch` when it passes `young_limit`, then writes
    the header at the new `young_ptr` (`runtime/caml/memory.h` 220-235);
  - native code reserves the same way; the header and fields are stored
    right after the reservation, from values computed before it
    (`asmcomp/selectgen.ml` 724-734, `emit_stores` 988), and a combined
    allocation reserves several blocks at once only across instructions
    with no call, no allocation and no poll (`asmcomp/comballoc.ml` 33-69),
    so every reserved block has its header before any collection can run;
  - when the limit check fails, `caml_garbage_collection`
    (`runtime/signals_nat.c` 61-99) passes the whole size to
    `caml_alloc_small_dispatch`, which first undoes the reservation
    (`minor_gc.c` 514), collects if needed (538-539), then redoes it
    (543); memprof's callbacks run with the reservation undone
    (`memprof.c` 859-861);
  - stock's minor collection never walks the nursery: it follows roots and
    the ref table; it only asserts that `young_ptr` is at a header when
    the nursery is not empty (`minor_gc.c` 361-362) and clears the arena
    under `DEBUG` (443-448).
  
  So at every minor collection the blocks are one contiguous run of headed
  blocks from `young_ptr` to `young_alloc_end`, walkable header by header.
- **Our runtime, native code**: compiled code and C's `Alloc_small` keep
  stock's top-down reservation (`runtime_gen.patch`, `memory.h` under
  `NATIVE_CODE`); the bridge sets `bump_ref` to the bytes used
  (`alloc_gen.c` 1237-1243) and passes the nursery from its base, offset 0.
  akhil's precondition (`minor_wf`: the chain from offset 0 to `bump`,
  `minor_chain_valid`, which fails at a zero header) reads the region
  below the blocks, so it is false, or holds of memory that is not the
  blocks.  Checked on real runs (scratch copy of the runtime, a walk at
  every native collection): 10 native tests, 3606 non-empty collections;
  the walk from `young_ptr` to the end met a header chain landing exactly
  on the end every time, with no infix header on it; the walk from offset 0
  to the used bytes failed in most collections and, where it passed, walked
  memory that holds no live block.  So native runs are outside the
  verified minor collection's precondition; bytecode, which allocates
  bottom-up through `bump_ref`, is inside it.
- **The fix proposed (trusted C bridge only; no change to akhil's modules
  or anyone else's)**: give the verified collection, for its duration, the
  nursery as the run of blocks: base `young_ptr` (less a padding block),
  size and `bump` the bytes used (plus the padding), with
  `minor_base_addr` and `minor_heap_size_u64` set to them and
  `krmlinit_globals ()` re-run; restore all of them after.  The padding: a
  single dead block of a no-scan tag just below `young_ptr`, so the size
  meets the interface's own conditions on `minor_heap_size`
  (`(max_young_wosize + 1) * 8 <= minor_heap_size` with OCaml's 256, and
  `32 <= minor_heap_size`).  Then the precondition's walk from offset 0 is
  the padding block followed by the program's blocks, and lands on `bump`.
  Pending approval.

### 18.10 U1: the mark's moves (checkpoint 1: contract, run, run invariant, `gc_correct`)

Approved 2026-11-27: the slice event carries its moves, `Run.step` stays a
function, and clause (6) is restated per move.  Checkpoint 1, built
2026-11-27, uncommitted.

- **Contract** (`Iface`): the mark is `{ mstate; mscan; mnone; mstart;
  mmove }`; `mscan` reads the state as a scan (`option (block, next
  field)`), `mnone` is a state whose scan is `None` (refined in the type, so
  the run's start needs no extra obligation).  The moves are akhil's:
  `MBegin o` (start scanning a grey scannable block when none is being
  scanned), `MGrey` (scan the next field: its target greyed if white),
  `MBlack o` (blacken a grey block with no field left to scan).  The model
  of a move is `move_ok`/`move_heap`/`move_scan`; `mark_ok` asks, besides
  the start, `mark_move_at` for every heap, state and move: a move the
  model allows (on a well-formed model heap) is the model's move on every
  model heap representing the code's heap, and the new state reads as the
  model's new scan.  `mark_slice_at` is gone (`mark_slice_pre/post` stay as
  definitions).
- **Run**: `ESlice mvs`; `step` folds `mmove` (`mmoves`); enabled when
  marking, `mvs` non-empty and `moves_ok` on the model with the current
  scan; `EHandover` also needs no block being scanned.  The hypotheses at
  a slice are `moves_at` (the contract at each move) and the allocator's
  frame over the whole slice.
- **Clause (6)** is now lexicographic in (white live blocks, grey live
  blocks, `fleft`), where `fleft` is the fields the block being scanned has
  left (`size + 1` when none is): a slice strictly decreases it
  (`mark_dec`), no other event increases it (`mark_noinc`).  `fleft` reads
  a width only at a block (under the run invariant the scanned address is
  one, so this changes nothing there; it makes the measure agree across
  model heaps that agree).
- **Run invariant**: paths for the snapshot (`lpath`) follow only fields
  still to scan (`uedge`, akhil's `marker_will_reach`/`weak_tri_color`
  shape), so blackening a block whose fields are all scanned loses no
  path, and a store into an already-scanned field needs nothing new;
  `r_col` adds, while marking, that the block being scanned is a live grey
  scannable block with the scan within its fields (`scan_ok`), and no scan
  outside marking.
- **New module** `GC.Spec.Top.MarkMoves`: `minv` (the marking invariant on
  the model with the scan, over all blocks); each move keeps it, changes
  colours only, only darkens and strictly decreases the measure
  (`move_inv`); so does a non-empty list (`moves_inv`); `moves_repr`
  follows the contract along a slice.
- **Proof changes** (no change to statements outside the above): the
  frames of the other steps carry the mark state unchanged
  (`same_major`, `same_cfg`, `sw_next`, `anext`, `mok`, `wok`;
  `start_next` gives the empty scan); allocation, the barrier and the
  minor collection keep the scanned block (it is live) and so `scan_ok`
  and `fleft` (`scan_keepy`, `fleft_keepy`, `fleft_same`); the barrier's
  path proof follows unscanned edges.

Checked (no `--retry`, seeds 0, 1, 2): `Iface`, `Words`, `Run`, `Views`,
`RunFacts`, `RInv`, `StepBase`, `StepFacts`, `StepMut`, `StepSweep`,
`StepAlloc`, `StepWrite`, `StepMinor`, `MarkMoves`, `StepMark`, `Point`,
`Cycle`, `TwoCycles`, `Correct` (`gc_correct`).  Not yet rechecked:
T1 and T2 (checkpoint 2: `Stw`, `StwBuild`, `T1*`, `TrMinB`, `T2`), and the
instances and witness runs (checkpoint 3: `ByteMark`, `ToyMark`,
`Vacuity`, `PW*`, `FFW*`, the code wrappers).

**Checkpoint 2 (T1 and T2)**, built 2026-11-27, uncommitted.

- **Statement change, forced by the slice carrying its moves**: the
  stop-the-world cycle `stw_tail a b` takes its slices as a list
  (`a : slices = list (list move)`, one `ESlice` per element) instead of a
  count.  This changes the binders of `stw_run` (T2), and of `stuck` and
  `stw_replay` (T1 part 2), from `a : nat` to `a : slices`; nothing else in
  T1's or T2's statements changes.
- **T2's construction** (`StwBuild.mark_build`): one move per slice,
  `pick`: scan the next field if the scanned block has one left, blacken
  it if not; with nothing being scanned, start a grey block that has
  fields to scan, or blacken one that has none.  The model allows it
  (`pick_ok`, from `scan_ok`); when no block is grey, nothing is being
  scanned (`done_none`), so the handover is enabled.  Termination: `mm` is
  now (white live, grey live, `fleft`) in a mixed radix, `fleft <= size + 1`
  on a well-formed heap, and clause (6) decreases it (`mm_counts`, `lex3`).
- **T1**: the replay's cycle chunks carry slice lists (`CCycle`); the
  proofs needed only the binder change, plus context splits where the
  larger step and hypothesis definitions made queries time out or turn
  seed-sensitive: `RunApp.run_at`/`run_pt_tail`, and in `TrEvC` the
  major write's field facts proved without `sim_pre` in context
  (`mwrite_fld_core`), with "every other word unchanged" passed sealed
  (`others_kept`, `write_w_kept`).

Checked (no `--retry`, seeds 0, 1, 2): every module of `T1`, `T2` and
`gc_correct` (`Correct`) in dependency order, from `Iface` on.  Not yet
rechecked: the instances and witness runs (checkpoint 3).

**Checkpoint 3 (instances and witness runs)**, built 2026-11-27,
uncommitted.  No specification change.

- **ToyMark**: the state is the scan and a move is the model's move
  (`tmmove`); `toy_mark_ok` is then immediate.  The whole-object slice
  `tmslice` and its model proofs are kept (the byte mark's account of
  akhil's slice uses them).
- **ByteMark**: akhil's moves on the byte heap (`bmove`): `MBegin` changes
  nothing; `MGrey` darkens the target the model resolves the field to
  (the barrier's `BB.darken_old`, which is akhil's `S.scan_field` when the
  field resolves, `darken_old_model`); `MBlack` is `makeBlack`.
  `byte_mark_ok` from `move_grey`/`move_black` (each move read as the model
  is the model's move).  For the witness runs: a whole object as moves
  (`obj_moves`: begin, one grey move per field, black; a block with no
  field to scan only black) is the toy slice there (`obj_moves_model`),
  and along any list the model allows the byte heap follows the model
  (`bmoves_repr`), so `obj_moves_bytes`.  Note for step 4 (L8): the
  instance's grey move is guarded by the model's resolution, as the
  barrier's darkening already is.  akhil's `scan_field` agrees with it
  when the field resolves (`darken_old_model`); what it does with a field
  the model does not resolve is not established here.  In runs every
  scanned field resolves (the live set is closed), but the contract
  quantifies over every heap, so linking the Pulse mark may need either
  the same guard or resolution as a precondition of the move contract (a
  specification change, to be asked).
- **MarkMoves** additions: `move_wf`, and `moves_ok_heq` (heaps with the
  same headers and words allow the same moves).
- **Broken**: a new rejected component, `bad_lazy`: a mark whose grey move
  scans a field without darkening its target; `mark_ok` rejects it
  (`bad_lazy_rejected`).  `x_garbage` gets its scan.
- **Vacuity**: the runs' slices are explicit moves (`scan_a = [MBegin 0;
  MGrey; MBlack 0]`, `scan_b`); the event checks compute `moves_ok`.
- **Witness runs** (first-fit `FFW*`, pages `PW*`): a description now also
  says nothing is being scanned (`x.ms == None`); each slice is one whole
  object as moves: first-fit's `sl_B`, `sl_A`, `sl_K` (`FFWMark`, with
  `mv_B`/`mv_A`/`mv_K` tying them to the model), pages' `esl x` (the moves
  of the lowest grey block at `x`, `PWMark.slm`), so each run's event list
  names its slices by the configuration they fire at.
- **Fixes during the check**: `FFWRun.ok_slice` goes through a
  small-context lemma `obj_moves_ok` (an object's moves are non-empty and
  allowed on any heap with the same headers and words); `PWMark.mk_intro`
  requires `x'.ms == None` (its two callers have it from `start_facts` and
  `slice_facts`).

- **Fixes after the pause** (no statement changed, rlimits at most 40):
  `PWIncB.ptr_D` (D's field is a pointer field, a small-context lemma
  for the read in `c24`); `PWSeqF`, `PWIncF`, `PWNamesS`: the positions of
  an event list are proved over variables (`idx14`, `idx6`, `idx7v`,
  `mid7`, `mid7'`), so a slice's event is not unfolded, and `midl` is now
  `midl ()` (its slices are ghost); `PWIncF.ph_17_21` (young allocations,
  minor collections and root changes keep the phase); `CodeMinor`:
  `fld_aligned` (a field's address is word-aligned), for a timeout at
  seed 0 only.
- **Pulse wrappers**: `handover_top` (`GC.Impl.Pages.Top`), `handoverf`
  (`GC.Impl.FFTop`) and `handover2` (`GC.Impl.Pages.TopMinor`) also
  require `None? (scan_of _)` next to `mark_done`: a hand-over now needs
  nothing being scanned (checkpoint 1's `enabled`).  Like `mark_done`, it
  is a fact of the mark, to be discharged when the Pulse mark is linked
  (step 4).

**Checked 2026-11-27** (resumed after a pause on `sheera/gc-plug-wip`):
the 154-module closure (`topo.py` over Vacuity, Broken, PagesFree,
ByteRep, PagesFrame, PagesStepOk, PagesFits, PagesComps, FFComps, FFWInc,
FollowWitness, PWHyps, CodePages, CodeMinor, CodeFF, CodeRun, T1, T2,
Correct) and the Pulse wrappers `GC.Impl.Pages.Top`,
`GC.Impl.Pages.TopMinor`, `GC.Impl.FFTop` are clean (0 errors, 0
warnings) at Z3 seeds 0, 1 and 2 without `--retry`; no admits or assumes,
rlimits 20 or 40.  Open for step 4: the `scan_field` guard noted under
ByteMark above.

### 18.11 U4: the first-fit minor collection is akhil's (checkpoint, 2026-11-28)

Order changed by the user on 2026-11-28: U4 first, then step 1 (mark and
barrier) on first-fit, with the minor collection inside the start wrapper;
the pages marking comes later as its own step.

- **The equality** (new module `GC.Spec.Top.FFCheney`): the first-fit
  component's promotion, `Pages.Promote.promote (FFPromote.fftal ph)`, is
  akhil's `cheney_promote (gph ph)` (`promote_all_eq`: the major heap, the
  free-list head and the forwarding map), and the collection
  `Pages.Promote.collect (fftal ph)` is his `cheney_collect_spec_with (gph
  ph) (ffree_of ph)` field by field (`collect_eq`: major heap, free-list
  head, rewritten roots, forwarding map, reset nursery).  One promotion is
  equal by definition (`fftal ph` allocates with `AP.alloc_at (gph ph)`,
  as his `promote_object` does); the four loops (`normal_eq`, `one_eq`,
  `fields_eq`, `roots_eq`, `scan_eq`) by induction, reading his abstract
  loop functions through his exported equation lemmas only.
- **When the first-fit collection reports `OutOfRoom`** (the user's
  decision, 2026-11-28): exactly when the actual promotion leaves an
  object it attempted unforwarded: a root, or a field of a queued object,
  not covered (`FFMinor.closure`, the negation of akhil's
  `cheney_no_oom`).  It replaces the counterfactual `PromoteRun.wit`.
  `OutOfRoom` stays justified: the promotion ends in a refusal or in the
  closure (`run_done`), so without the closure a live object was refused
  (`oor_ok`, unchanged from there on).  `Done` now starts from the closure
  itself (`FFDone.dpre`, `FFMinorOk.minor_m_ok`).  The witness runs: the
  empty nursery has nothing to attempt (`FFWMinor0.closure_empty`); the two
  young objects of the incremental run are both forwarded and nothing in
  that nursery is infix (`FFWMinor2.closure2`).
- **The flag** (`FFCheney.no_oom_closure`): akhil's `minor_collect_with`
  returns `ok` only with `cheney_no_oom`, and that is the closure (his
  successors are the resolved fields, with no pointer test, as the loop
  forwards them).  So when his code returns `ok`, the model's collection
  is `Done` with his heap.  When it returns `not ok` his postcondition
  says `cheney_oom`, which is counterfactual (a state from which finishing
  gives the same end, where a promotion fails; a successful run has one
  when some unreachable nursery object no longer fits at its end), so
  nothing about the model follows: a wrapper ends the code's run there
  without an event, and the theorems cover the run up to it.

**A new gap: akhil's nursery precondition.**  `minor_collect_with` asks
`collection_shape_with ph free ms s fp`, whose `minor_heap_shape` includes
`minor_guards_complete` (every aligned nursery word reading as a non-infix
header with room starts an object; his "trust assumption on the mutator")
and `minor_infix_wf`.  The model's nurseries do not give
`minor_guards_complete`: a field may hold an integer whose bits read as a
header (§18.8, step 2; an OCaml integer can).  For pages, our own Pulse
promotion was changed to ask only at the addresses it forwards; akhil's
module is read-only.  So the first-fit `EMinor` wrapper is not built.
Options (the user's decision):
- (a) the wrapper takes `minor_heap_shape` as a precondition the caller
  supplies (trusted, as akhil's runtime does); the end theorem is then
  conditional on it, and it can be false of real nurseries;
- (b) akhil weakens his precondition as was done for pages (ask the guards
  and `follow_ok` only at the addresses forwarded); then the wrapper needs
  no trusted assumption;
- (c) a first-fit Pulse promotion of ours: the pages promotion (`Cheney`,
  `Forward`, `TwoPass`, `Sim`) instantiated with first-fit's allocator;
  new Pulse code, medium-large.

The user chose (a) on 2026-11-28 (§18.5); (c) is estimated in §18.12.

### 18.12 Step 1: first-fit mark and barrier (checkpoint, 2026-11-28)

The first-fit generational code, wrapper by wrapper, as runs of the
first-fit collector `CodeFF.fc` (new module `GC.Impl.FFGen`).  Each
wrapper ensures the representation of the run one event longer.
akhil's modules are unchanged and the specification is unchanged.

- **The representation** `crepg c sty es` holds akhil's `is_gen_heap`,
  `gen_phase` and `mark_state` at the model's scan (`CodeFFGen.spof`:
  block `o`, next field `i` is `{cur = obj_of o; fld = i + 1}`), the table
  (`tbl_e`: C's table of slot addresses with repeats, §18.8 U3), and the
  model's run invariant (`CF.good`, the nursery `Fw.mst d b == cyng`,
  `rem_ok`).  It does not hold akhil's `gc_state`: its `phase_shape` asks
  the nursery's shape at every phase (§18.5).  The mark slice and the
  barrier are called through entry points that ask only the major heap and
  the mark state; `start_cycle`, which asks `gc_state`, is called right
  after a minor collection, when the nursery is empty and its shape holds.
- **L13, the major heap** (`CodeFFGen`): the first-fit allocator's shape at
  each phase (`FFAlloc.ishape`, `mshape`, `sshape`) gives what akhil's
  calls ask: idle the stop-the-world shape, while marking `heap_ok`, and at
  every phase `major_shape_with (gph ph) (ffree_of ph)`.
- **Mark** (`CodeFFMark`): akhil's `mark_slice` is one `ESlice` of its
  moves (`slice_cfg`; no event when it moved nothing), the grey field read
  through `SMk.minv_of`; when it reports marking over, the cache is empty,
  so the model's `mark_done` holds and `EHandover` follows (`handover_ready`)
  in the same wrapper.  Allocation and writes keep the cache (among
  `mark_cache_darken`, `mark_cache_barrier_write`, `mark_cache_write`); a
  minor collection while marking keeps it through `mark_cache_minor`.
- **Start** (`CodeFFMark.start_cfg`, `CodeFFDup.start_roots_d`): the start
  wrapper runs `EMinor` first, then darkens the rewritten young roots and
  the caller's major roots.  akhil's darkening depends only on the members
  of the root array (`darkened_mem`), so the array (rewritten prefix, then
  the caller's array) need not be in the model's order.
- **Barrier** (`CodeFFWrite`, `writeg`): as akhil builds `modify_at`: while
  marking a scannable block, darken the old value
  (`check_and_darken_bounded`, the overflow flag raised when the stack is
  full), then store; append the slot exactly when akhil's
  `modify_records` says.  A no-scan block is not darkened: the model's
  write does not darken there, and the closure condition comes from
  `mutator_ok`.  Outside marking the write keeps the sweep caches
  (`same_heads`).
- **Minor collection** (`CodeFFMinor`, `CodeFFDup`, `minorg`): akhil's
  `minor_collect_with` on the program's young roots followed by the
  table's young words (`rsd`); everything in its precondition but the
  nursery's two conditions is proved from the run.  On `ok`, `EMinor` with
  akhil's heap, the table emptied; otherwise the run ends with no event
  (`stoppedg`, §18.11).
- **The table's repeats (U3), closed without a specification change.**
  C's table and akhil's `modify_records` record a slot again after young,
  then integer, then young; the model remembers it once.  So the
  collection runs on roots with repeats.  Two new lemmas show it ends the
  same: first-fit never makes room for a size it refused
  (`FFNoGrow.promote_fail_nofit`), and a repeated root is inert once its
  first copy was handled (`FFRepeat.promote_rep`).
- **Table full:** `allocg` (result 1) and `writeg` (false) do nothing and
  add no event; the caller collects and retries.

**Gaps.**  New: the nursery's two conditions (`minor_guards_complete`,
`minor_infix_wf`), a trusted precondition of `minorg` and `startg` only
(§18.5).  `minor_infix_wf` was not named in the option text of §18.11 but
is part of the same `minor_heap_shape`, and the slot-repeat lemma uses it
too (`CodeFFDup.ctx_ff`).  `startg` also asks the caller for its major
roots as an array whose members are the major roots' words (`mr_ok`).

**Option (c), estimate only** (the user asked; not built).  Our own Pulse
promotion with the first-fit allocator, so that the trusted precondition
goes:
- akhil's `promote_one` can be reused unchanged: it asks only
  `fl_ascending`, and its result is `promote_object`, equal to ours
  (§18.11).  The guards would be asked only at the forwarded addresses, as
  in the pages promotion.
- New code: copies of `Pages.Forward`, `Pages.Cheney` and the minor part
  of `Pages.TopMinor` (about 1000 lines) at the first-fit state, and the
  spec's `Promote.Sim` and `Promote.TwoPass` (about 875 lines) generalised
  from the pages state to the first-fit one (about 75 references to the
  pages state).  About 4 modules, 1400–2000 lines.
- While marking, the mark cache across the collection would then go
  through `mark_cache_keeps_blocks` (no new greys, the old blocks kept),
  since `mark_cache_minor` asks the nursery's shape.
- The C runtime would switch its first-fit minor collection to the new
  code, and must stay within 5% of the reference (the speed rule); the pages
  promotion was faster than its reference, so this looks low risk.
- Risk: low to medium.  The proofs follow existing ones closely; the
  unknowns are the cache lemma above and the generalisation of
  `Sim`/`TwoPass`.

**Checks.**  New modules, each clean at Z3 seeds 0, 1 and 2 without
`--retry`, no admits or assumes, rlimits 20 or 40:
`GC.Spec.Top.FFNoGrow`, `FFRepeat`, `CodeFFGen`, `CodeFFWrite`,
`CodeFFMark`, `CodeFFMinor`, `CodeFFDup`, `CodeFFGlue`, and
`GC.Impl.FFGen`.  They are not yet in `ROOT_MODULES` (step 3).

### 18.13 Step 3: the end theorems at the code (checkpoint, 2026-11-28)

The user's order on 2026-11-28: step 3 before the pages marking, then
option (c), then the pages marking.

**The statement** (new modules `GC.Spec.Top.CodeEnd`, `GC.Impl.CodeEnd`).
`end_ok c sty n ny es` is the three end theorems at one run: `es` is a run
(`run_ok`); `gc_correct`'s conclusions (0)-(6); T1 (when no allocation
failed, a reference program `es` is transparent to, and for each cycle a
stop-the-world replay); T2 (for each cycle, a stop-the-world run freeing
the same).  `end_of_run` proves it for every run of components meeting the
contracts, from `Correct.gc_correct_ok`, `T1.t1_form` and `T2.t2_ok`.
Every wrapper ensures its representation of the run one event longer,
starting from the start wrappers, and every representation includes that
its run is a run of the collector (`CodePages.good`, `CodeFF.good`).  So
whatever sequence of wrapper calls the code makes, at its state `end_ok`
holds of its run: `GC.Impl.CodeEnd` gives it, as a ghost function, for
each representation:
- pages: `Pages.Top.crep` (`pages_end`), `Pages.TopMinor.crep2`
  (`pages_minor_end`), and the run ended at a failed promotion
  (`stopped2`, `pages_stopped_end`);
- first-fit: `FFTop.crepf` (`ff_end`), `FFGen.crepg` (`ff_gen_end`), and
  the run ended at a failed promotion (`stoppedg`, `ff_stopped_end`).

The pages code has no start or mark wrapper yet (the pages marking step),
so its runs have no cycle; T1's replay and T2 are about cycles, so for
pages they say nothing yet.

**What is trusted**: the wrappers' preconditions that the representation
does not give, which the caller supplies.  With §18.5 (the C bridge, the
platform and the build), these are all of them:
1. the program's obligations at each event (`CodeRun.allowed`: the event
   is enabled, in the style, and meets `mutator_ok`), at every wrapper
   that performs a program event.  These are `gc_correct`'s own
   hypotheses on the program, not a gap of the code;
2. the Fill's words: the array passed to an allocation holds the
   encodings of the values the event names;
3. the C bridge's roots: the young roots passed to a minor collection,
   hand-over or start are the configuration's, in the model's order
   (`yroots`); `startg`'s major-roots array holds exactly the major roots'
   words (`mr_ok`);
4. **the first-fit nursery's two conditions** (`CodeEnd.ff_nursery_trusted`
   = `minor_guards_complete` and `minor_infix_wf`), at `FFGen.minorg` and
   `startg` only (§18.5).  **Removed** on 2026-11-29 (§18.14);
5. the start state: the first-fit start (`initg`) takes akhil's record
   with the mark state off at Idle (the bridge allocates it so); the pages
   starts take any heap and arrays of the right lengths.  At run time the
   pages start is `init3` without `zero_heap`, on a `calloc`'d heap, so
   that the heap is zero there is trusted too, like first-fit's start
   (2026-12-05, §18.5, §18.22);
6. termination: Pulse proves partial correctness, so the end theorems are
   about the states the code reaches; the wrappers' loops are not proved
   to terminate.

**The example** (new modules `GC.Spec.Top.CodeExample`,
`GC.Impl.CodeExample`; vacuity rule).  `ff_example` allocates a fresh
first-fit generational state (no resource in its precondition), starts it
with `initg` and performs through the wrappers the first seven events of
the incremental witness run (`FFWInc.es_inc`): A, B, C, K allocated and
filled (`allocg`), A.0 := B and A.1 := an infix pointer into K (`writeg`,
the barrier), roots [A] (`rootsg`).  Each event's `allowed` comes from the
witness run.  There the state represents that run, `end_ok` holds of it,
and it is not trivial: A is a root, A, B and K are reachable, and C is in
use and unreachable, so a stop-the-world collection there frees it
(`nontrivial`, on the configuration's own world).  Then `startg` on the
empty nursery, with the nursery's trusted conditions proved there
(`start7`), so they are satisfiable: the run is then the seven events,
`EMinor` and `EStart`; or, if akhil's collection reports a failed
promotion (nothing proves it does not), the run ends at the seven events.
`end_ok` holds of either.  The witness run asks a heap of at least 32
words and a nursery of at least 4 (`ff_room`), both platform sizes
(abstract in the interfaces), so the example tests them at run time and
does nothing otherwise.

For the example, two wrapper postconditions of `GC.Impl.FFGen` were
strengthened (no other change): `allocg` does not return 1 (table full)
when the remembered set is empty and the block fits the table; `writeg`
does not fail then either.

**Checks.**  New: `GC.Spec.Top.CodeEnd`, `GC.Impl.CodeEnd`,
`GC.Spec.Top.CodeExample`, `GC.Impl.CodeExample`; changed:
`GC.Impl.FFGen`.  Each is clean at Z3 seeds 0, 1 and 2 without `--retry`.
The step 1 modules and these four are in `ROOT_MODULES`.
Clean `gmake -k verify` (scratch worktree, empty `_cache`): 639 of 640
files verified.  The one left is akhil's `GC.Gen.Run.NurseryFrame` (line
185), which times out on this machine even with `--retry 3`, as before
(its users check against its interface).  `GC.Spec.MarkBoundedCorrectness`
(unchanged) timed out once on a trivial query while the machine was loaded
and verified on the rerun.

### 18.14 Option (c): our own first-fit minor collection (checkpoint, 2026-11-29)

The user's order on 2026-11-29: option (c), then the pages marking.  The
first-fit minor and start wrappers no longer call akhil's
`minor_collect_with`; they call a first-fit copy of the pages collection,
which reads the nursery only where it follows.  The trusted precondition
of §18.5 (item 4 of §18.13, `minor_guards_complete` and `minor_infix_wf`)
is gone: `minorg` and `startg` ask nothing of the nursery beyond the run.
akhil's modules are unchanged and the specification is unchanged.

**The code** (new modules `GC.Impl.FFForward`, `GC.Impl.FFMinor`).
- `FFForward`: the pages forwarding step (`Pages.Forward`) over the
  first-fit state (the heap, the free list's head, akhil's phase record,
  the forwarding array and the queue).  Every copy is allocated by akhil's
  `promote_one` (`GC.Gen.Impl.Promote`, unchanged: his first-fit allocation
  at the record's phase, then the field copy), which is the model's
  `promote_object (FFPromote.fftal ph)` (`FFCheney.promote_eq`); it asks
  the free list ascending, which the phase's shape gives
  (`CodeFFOwn.fl_of`).  The run-time guards are asked only at the followed
  addresses (`Guard.gd_ok`), infix addresses only where followed safely
  (`Follow.follow_ok`), as in the pages promotion.
- `FFMinor`: the pages loops (`Pages.Cheney`) over it, then akhil's two
  update passes, his root rewriting and the nursery reset, all unchanged
  (as `Pages.Minor`).  `minor_collect` is exactly
  `Promote.collect (fftal ph)` on its roots, with `ok` exactly "no
  allocation failed" (`Promote.Fail.failed`); the phase record is kept, the
  update writing no header (`FFPromote.upd_heads`, akhil's
  `phase_heads`).
- `FFGen.minor_run` (used by `minorg` and `startg`) calls it on the glue's
  roots (the program's young roots, then the table's young words, repeats
  included).  When no allocation failed: `EMinor`, the table emptied, as
  before.  Otherwise the run ends with no event (`stoppedg`, as before).
  New postcondition of `minorg` and `startg`: on the empty nursery the
  collection does not fail.

**The model side** (new module `GC.Spec.Top.CodeFFOwn`).
- `own_pre`: what the collection asks (`Loop.cpre_w` on the glue's roots,
  the guards at the scanned fields and the roots, the table sound and
  covering), from the run invariant (`FFMinor.ctx_start`,
  `CodeGuard`), with no nursery condition.
- `own_ok`: when no allocation failed, the model's `EMinor` with the
  collection's heap and free-list head.  The repeats change nothing
  (`FFRepeat.promote_rep_w`), and no failure gives the closure, so `Done`
  (`PromoteFail.promote_failed`).
- `own_roots`: the start's roots from the rewritten young roots and the
  caller's major roots (`CodeFFGlue.roots_after`, as before).
- `own_cache`: akhil's mark cache across the collection.  While marking,
  every block in use keeps its header (`Collect.collect_blocks_w`) and the
  copies are black, so no grey object appears; akhil's `cache_kept` then
  keeps the cache.  His lemma is not exported, so it is restated (20
  lines); his `mark_cache_minor` asks the nursery's shape.  The estimate's
  `mark_cache_keeps_blocks` does not apply: it asks every block's fields
  kept, and the pointer update rewrites fields.
- `own_empty`: on the empty nursery nothing is attempted, so nothing fails.

**Changed proofs** (statements generalised or weakened in their
hypotheses; no specification change):
- `Pages.Promote.Sim` and `Pages.Promote.TwoPass`: generic in the
  allocator's state (they were over the page state only; nothing in them
  used it but `Sim.at_phase`, which stays for pages).  One TwoPass query
  needed an arithmetic hint after the change.  `Pages.Cheney`: the state
  type given explicitly at two calls.
- `FFRepeat`: the loop runs in the weak context (`Loop.ctx_w`, every root
  followed safely); new `promote_rep_w`; `promote_rep` (akhil's
  conditions) is derived from it.
- `CodeFFMinor`: the start-roots lemmas (`dpre_x`, `young_root_word`,
  `after_minor`, `young_after`, `major_after`, `start_roots`) ask the
  model's closure instead of akhil's `cheney_no_oom`, which gives it
  (`closure_ff`); `CodeFFDup.start_roots_d` adds that step.
- `CodeEnd`: `ff_nursery_trusted` removed (nothing asks it).
- The example: `startg` on the empty nursery now cannot fail, so the
  example ends in the run of nine events (`EMinor`, `EStart`); the
  branch "the run ended at the seven events" is gone.

**Not changed, now unused by the wrappers**: the akhil route of step 1
(`CodeFFMinor.minor_pre_ff`, `shape_ff`, `minor_post_ff`, `closure_ff`;
`CodeFFDup.minor_pre_d`, `promote_d`, `no_oom_d`, `minor_post_d`,
`start_roots_d`; `CodeFFGlue.minor_pre_e`, `minor_post_e`,
`start_roots_e`, `roots_after_e`, `minor_cache`).  They still prove that
akhil's collection, given his conditions, is the model's step (with
`FFCheney`, U4).

**Open.**
- ~~A failed allocation still ends the run with no event.~~  Closed
  2026-11-30 (§18.17): the failure is the model's `OutOfRoom` event.
- The C runtime (`generational/snapshot`) still calls akhil's
  `minor_collect_with`; `FFGen` and the new modules are not extracted yet,
  so switching to `FFMinor.minor_collect` and measuring it against the 5%
  rule is not done.

**Checks.**  The 14 new and changed modules (`Sim`, `TwoPass`,
`FFRepeat`, `CodeFFMinor`, `CodeFFDup`, `CodeFFOwn`, `Pages.Cheney`,
`FFForward`, `FFMinor`, `FFGen`, `CodeEnd` spec and impl, `CodeExample`
spec and impl) are clean without `--retry` at Z3 seeds 0, 1 and 2;
rlimits 40 or below; no admits or assumes.  A clean `gmake -k -j6 verify`
from a scratch worktree (HEAD b53b27c3 plus these changes) checked 642
files; the one error is akhil's `GC.Gen.Run.NurseryFrame` line 185 (the
known Darwin timeout, unchanged).

### 18.15 The pages marking (checkpoints A-C, 2026-11-29)

The user's order on 2026-11-29: the mark and the barrier on the page heap,
with the pages minor collection inside the start wrapper, so that pages
runs include cycles and T1 and T2 cover pages too.  akhil's step-1 route of
§18.14 is kept (it shows our first-fit collection and his agree).

**akhil's `heap_objects_dense` on page heaps.**  It holds at every point the
code reaches.  akhil's `mark_slice` asks `MarkSlice.heap_ok`: well formed,
dense, and the walk not empty.  The page invariant gives all three: idle,
`pages_ok` and well formed (`PA.inv`), with `Cycle.State.ok_walk`; while
marking, `pages_ok_mc` (well formed, `pages_ok` up to colours), with
`Cycle.State.mc_walk`.  So his Pulse mark, root darkening
(`darken_roots_bounded`) and barrier darkening (`check_and_darken_bounded`)
are called on the page heap as they are.

**The table's repeats (the user's choice: as first-fit, C's algorithm).**
The barrier appends a slot exactly when akhil's `modify_records` says, so
the table can hold a slot twice; the model remembers it once.  The pages
collection then runs on the roots with repeats.  New, for any allocator and
nothing about its refusals (`PromoteRepOk`): along a root loop with no failed
allocation an address once forwarded is inert, so a repeat changes nothing;
the promotion on the roots with repeats fails exactly when the one on the
roots once does (`promote_rep_failed`), and when neither fails they are the
same (`promote_rep_ok`).  First-fit's `FFRepeat` needed "first-fit never
makes room for a size it refused" (`FFNoGrow`); this does not.

**New modules** (no specification change; akhil's modules unchanged):
- `GC.Spec.Top.PromoteRepOk`: the repeat lemmas above, generic.
- `GC.Spec.Top.CodePagesDup`: the table with repeats at the pages
  configuration (`rsd`, `rep_tbl`, `rsd_mem`, `prefix_same`, soundness and
  cover for the phase's free); the barrier's table (`write_tbl`,
  `records_agree`); the events that leave the remembered set, the slices
  among them (`rem_leave3`).
- `GC.Spec.Top.CodePagesOwn`: the pages collection on the code's roots is
  the model's `EMinor` (`own_ok`), its failure is the model's `OutOfRoom`
  (`own_failed`, `own_stop`), the rewritten young roots with the caller's
  major roots are the start's roots (`own_roots`, the `Done` chain of
  `CodeFFMinor` ported to pages), akhil's mark cache across it
  (`own_cache`: the copies are black while marking), and no failure on the
  empty nursery (`own_empty`).
- `GC.Spec.Top.CodePagesMark`: the slice heap (`slice_heap`), a slice as
  `ESlice` of its moves (`slice_cfg`), the hand-over (`handover_ready`),
  nothing grey while idle (`idle_no_grey`: a block not in use is blue on a
  page heap), the start (`start_cfg`), the mark cache across a page
  allocation and its Fill (`alloc_cache`).  The move-by-move link of
  `CodeFFMark` is about heaps only and is used as it is.
- `GC.Spec.Top.CodePagesWrite`: the barrier on the page heap
  (`write_major`, `write_young`).
- `GC.Impl.Pages.TopMark` (Pulse): `crep3` (step 1's `crep`, akhil's mark
  cache in cells of our own, the nursery, the table with repeats) and the
  wrappers `init3`, `alloc3`, `yalloc3`, `ywrite3`, `write3`, `slice3`
  (`ESlice`, then `EHandover` when marking is over), `sweep3`, `roots3`,
  `read3`, `minor3`, `start3` (`EMinor`, then `EStart`); `stopped3`.

**A gap of first-fit closed for pages.**  A failed allocation of the pages
collection is the model's `OutOfRoom` event: the run one event longer has
stopped (`stopped3`), as step 2's `stopped2`.  (First-fit's run still ended
with no event there, §18.14; closed in §18.17.)

**The example** (new modules `GC.Spec.Top.CodePagesExample`,
`GC.Impl.CodePagesExample`; vacuity rule).  `pages_example` allocates a
fresh pages state (the heap, the page arrays, the nursery, the table, the
mark cells), starts it (`init3`) and performs through the wrappers the
first seven events of the pages incremental witness run (`PWIncB.es_inc`):
A, B, C and K allocated and filled, A.0 := B, B.0 := an infix pointer into
K, roots [A].  There the state is not trivial (`nontrivial`): the root A,
A, B and K reachable, C in use and unreachable.  Then a whole cycle:
`start3` (`EMinor` on the empty nursery, which cannot fail, then `EStart`),
one unbounded `slice3` (akhil's slice ends marking with an unbounded
budget, then `EHandover`), and `sweep3` until `EEnd`.  The sweep loop is
proved to end: each `ESweep` moves the page cursor past the unit it
sweeps, and once the cursor reaches `n_pages` the next step can only be
`EEnd` (`sweep_moves`).  At the end the run is idle again, it contains the
hand-over, and `end_ok` holds of it: `gc_correct`'s conclusions, T1, and T2
for its cycle.  The witness needs 12 pages and a nursery of 4 words
(`pw_room`), platform sizes, so the example tests them at run time.

For the example, four wrappers of `TopMark` promise more (no other
change): `start3` ends at marking, a finished `slice3` at sweeping,
`slice3` with an unbounded budget finishes, `sweep3` is the model's step,
and `alloc3` returns the page allocator's address.

**Open.**
- The wrappers are not in the `pages-c` extraction, so the C runtime does
  not run them yet and the 5% rule is not measured.
- As for first-fit, the program's obligations at each event, the Fill's
  words and the caller's young and major roots stay trusted (§18.5,
  §18.13 items 1-3).  `init3` zeroes the heap itself, so the pages start
  state is not trusted.

**Checks.**  The ten new and changed modules are in `ROOT_MODULES`.  Each is
clean without `--retry` at Z3 seeds 0, 1 and 2, the three impl modules
with the Makefile's `--z3refresh` (seconds, seeds 0/1/2):
`PromoteRepOk` 55/12/13, `CodePagesDup` 247/260/250, `CodePagesOwn`
359/366/362, `CodePagesMark` 297/601/617, `CodePagesWrite` 396/485/487,
`Impl.Pages.TopMark` 1355/1352/1352, `Impl.CodeEnd` 301/302/302,
`CodePagesExample` 148/234/174, `Impl.CodePagesExample` 1109/1109/1126.
A clean `gmake -k -j6 verify` of the tree checks 650 files.  Its one
failure is `GC.Gen.Run.NurseryFrame` (185), which the build already timed
out on before this work.  The first full run also failed in the example: its
sweep's precondition timed out under `--z3refresh`.  The example now proves
that slice ends in two steps (`unb`, `fin_sweeping`) and checks clean.
No admit, assume or `divergent`; rlimits 20 and 40; no change to the
specification or to akhil's modules.

### 18.16 U2 settled: the native nursery window (PR #65, 2026-11-30)

PR #65 (merged into `sheera/gc-plug` from origin/main ec304d8a) applies
§18.9's fix in the trusted C bridge (`alloc_gen.c`).  For the length of
every verified minor collection, native code gives the collection the run
of blocks as its nursery, so akhil's bottom-up precondition `minor_wf`
(`GC.Gen.MinorHeap`: a header chain from offset 0, no wosize 0, no
`Infix_tag`, landing exactly on `bump`) holds on native code as it does on
bytecode.  No top-down instance of `Young` is needed, and `yalloc` and
`yrepr` keep the bottom-up layout.

Checked against the merged bridge:
- **Every call is wrapped.**  The nursery is read by two verified calls:
  `minor_collect` (in `do_minor_gc_core`) and `full_gc` (in
  `do_full_gc_stw`).  Both lie between `nursery_begin` (`native_window_open`)
  and `nursery_end` (`native_window_close`).  The incremental `do_full_gc`
  and the slices reach the nursery only through `do_minor_gc_core`.
  `start_cycle` runs after the window closes, on the whole nursery with
  `bump` 0, where `minor_wf` holds trivially.
- **The window.**  Base `young_ptr`, size and `bump` the bytes used.  When
  those are fewer than `(Max_young_wosize + 1) * 8`, one dead
  `Abstract_tag` block below `young_ptr` pads the window (at least 16 bytes,
  as wosize 0 is excluded).  The native nursery has one word more than that
  bound, so the padding always fits.  An empty nursery's window is its top
  `(Max_young_wosize + 1) * 8` bytes with `bump` 0.  `minor_base`,
  `minor_base_addr`, `minor_heap_size_u64` and `gc_gen_heap.minor` are set to
  the window, and `krmlinit_globals` is re-run.  It only derives
  `minor_heap_size_sz`, `queue_size_sz` and two constants, so it disturbs no
  state.  Root gathering runs inside the window, so roots become window
  offsets.  The forwarding array, the queue and the snapshot are sized for
  the whole nursery, which bounds the window.
- **Run-time check.**  `VERGC_CHECK_NURSERY=1` walks the given nursery as
  `minor_chain_valid` and `minor_chain_no_infix` do, and aborts unless the
  walk lands on `bump`.

What it does not give:
- It is trusted C, checked at run time, not proved.  The C fast path
  (`Alloc_small`, compiled allocation) stays trusted as before.
- **Memprof.**  A sampled C allocation can run a collection while
  `young_ptr` holds an unheaded reservation, and bytecode memprof breaks
  `minor_wf` too.  Memprof sampling is unsupported (every
  `tests/statmemprof` entry is in `ci/expected-failures.txt`), so this is
  outside the supported runtime.
- The window holds the blocks newest first (offset 0 is the latest block),
  whereas the model's `yalloc` places the oldest first.  That is immaterial
  to `minor_wf` and to everything proved here: the pages and first-fit Pulse
  code allocates bottom-up itself.  It would matter only for relating
  native OCaml runs event by event to the top-level model, which is not in
  this plan.

### 18.17 First-fit: a failed allocation is the model's `OutOfRoom` (2026-11-30)

The gap of §18.14: when an allocation of our first-fit collection failed,
the run ended with no event.  The model's `EMinor` is `OutOfRoom` exactly
when the promotion leaves an object it attempted unforwarded (the closure
fails, `FFMinor.closure`).  Now proved: a failed allocation leaves the
closure open, so the run ends with the model's `EMinor`, which is
`OutOfRoom`, and the run has stopped.

**New module `GC.Spec.Top.FFStop`.**
- **Stuck objects.**  The refused object is `stuck`: a nursery object, not
  infix, with a body, not forwarded, and no blue block of its size
  (`FFNoGrow.nofit`).  A stuck object stays stuck at every later step
  (`stuck_one`).  First-fit never makes a blue block of a refused size
  (`FFRepeat.nofit_keep`), so its forwarding is refused again
  (`FFRepeat.fwd0_keep`).
- **The loops.**  The root, field and scan loops keep the context, extend
  the queue and keep every stuck object (`fields_keeps`, `roots_keeps`,
  `scan_keeps`).  A failing forwarding leaves its address's object stuck
  (`one_fail`), whether the address is the object or an infix pointer into
  a closure.  So a failure in the roots leaves a root uncovered at the end
  (`roots_case`), and a failure in the scan leaves a field of a queued
  object uncovered (`scan_case`).  Either way the closure fails
  (`promote_fail`).  The loop context is hidden (`rc`, opaque) behind four
  small lemmas: without that, trivial side conditions timed out at seeds
  1 and 2.
- **At the code's run.**  `own_open`: when our collection reports a failed
  allocation (`CodeFFOwn.ofailed`), the model's promotion on its own roots
  leaves the closure open.  The promotion on the glue's roots is the
  model's, and the roots have the same members (`own_promote`, using
  `FFRepeat.promote_rep_w`, which already holds with failures).
  `minor_oor`: then the model's `EMinor` sets `stopped`.  `own_stop`: the
  run one event longer is a run that has stopped (`stopped_ok`: `run_ok`
  and `stopped`).  `stopped_end`: `end_ok` holds of it.

**Changed.**
- `GC.Impl.FFGen`: `stoppedg` now holds the run ending with the failed
  `EMinor` (`FFStop.stopped_ok`), not the run before it.  `minorg` and
  `startg` (through `minor_run`) end in `stoppedg c sty (es @ [EMinor])`
  when an allocation failed.
- `GC.Impl.CodeEnd.ff_stopped_end`: `end_ok` from `FFStop.stopped_end`.
- `GC.Impl.CodeExample`: the stopped branch's run name.
- `Makefile`: `FFStop` in `ROOT_MODULES`.

The first-fit and pages runs now treat a failed allocation the same way,
and no step of either run ends without an event.  No specification
change.

**Checks.**  Clean without `--retry` at Z3 seeds 0, 1 and 2, the impl
modules with the Makefile's `--z3refresh` (seconds, seeds 0/1/2):
`FFStop` 139/139/139, `Impl.FFGen` 551/545/550, `Impl.CodeEnd`
305/305/303, `Impl.CodeExample` 312/315/314, `Impl.CodePagesExample`
374/374/382 (rechecked because they depend on `FFGen`).  No admits or
assumes; rlimits 20 and 40.

Clean `gmake -k -j3 verify` from an empty cache in a scratch worktree
(2h40m): 651 checked files.  The one failure is the known Darwin timeout
in akhil's `GC.Gen.Run.NurseryFrame` (line 185), as at every checkpoint
since §18.15.

### 18.18 First-fit: a witness run whose sweep coalesces (2026-11-30)

§15.5 and §17.7 left the sweep's coalescing case without a witness run:
the first-fit runs keep garbage away from free blocks.  Rather than change
their layout (32 modules depend on `FFWState.wst`), a separate, short run
covers it.

**The run** (`FFWCoal.es_coal`, sequential style, from the allocator's
initial heap, under `ff_room`):

| # | Event | What happens |
|---|---|---|
| 0 | `EAlloc 2 0 [1; 1]` | A, right above the free block at 0 |
| 1 | `ERoots []` | A is garbage |
| 2 | `EStart` | nothing reachable, nothing greyed |
| 3 | `EHandover` | nothing to mark |
| 4 | `ESweep` | the free block, left alone |
| 5 | `ESweep` | A, white, right after the free block: **merged** |
| 6 | `EEnd` | the cycle ends |

At event 5 akhil's fused sweep takes its merge case (the previous block is
free, the current one white): it writes one header, the free block's,
growing it over A, and leaves the free-list pointer alone.

**New modules.**
- `GC.Spec.Top.FFWCoalHeap` (the heaps and the merge on the bytes).
  - `mM`: the model heap after the merge.  It is one free block of
    `msize - 1` fields, whose fields hold A's old words: A's header word
    and A's two fields.  The model reads a free block's field words, so
    they are part of the heap.  A's old header word is read the way the
    abstraction reads any word (`absv`).  The nursery's size is abstract
    in `GC.Gen.Base`'s interface, so whether that word reads as an
    integer or as a nursery offset is not fixed, and the proof does not
    need to fix it.
  - `okM`: `mM` is representable (`same_shape` with the initial heap).
  - `sweep_merge_step`: akhil's `FusedSweep.sweep_step` at a white block
    right after the free block writes `free_header (f + wz + 1)` at the
    free block and nothing else, keeps `fp`, and moves the cursor past the
    block.  It is the merge-case counterpart of `FFWSweep.sweep_white`.
  - `sweep_merge`: the first-fit sweep step (`FFSweep.ffstep`) at A takes
    a heap that represents the heap before the merge to one that
    represents `mM`, with the cursor at the end of the heap.
- `GC.Spec.Top.FFWCoal` (the run).
  - `hm`: as `FFWStep.holds`, for a configuration described by any model
    heap (the last two configurations are not `wst` records).
  - `h0`-`h7`: what each configuration is, through `next`.  `ok0`-`ok6`:
    each event is allowed.
  - `coal_run_ok`: `run_ok` of the run.  `ff_vacuity_coal`: every
    hypothesis of `gc_correct` and `gc_correct_local` holds of it
    (`components_ok`, `run_ok`, `run_hyps`).
  - `coal_merges`: before event 5 the heap has two blocks, the free block
    of `msize - 4` fields and A (white, 2 fields, right after it).  After
    it the free block has `msize - 1` fields, A is no block, and the run
    then ends idle.

**The memory problem.**  The first version, one module, was killed twice
for low memory without reaching a result.  Split into the two modules, its
heap part reached its first error in seconds: the old proof that A's
header word is an integer (`VInt 2048`) could not hold, because the
nursery's size is abstract.  The proof normalised `pack_header`'s 64-bit
operations to get 2048 (`assert_norm`), which is the likely memory cost.
Both are gone: the word is `absv hA`.  Three other proof steps were
filled in (`mM_shape`, a bound in `sweep_merge`, `no_dark` at the start),
and the `ok` lemmas take the run's length as a precondition, as
`FFWSeq`'s do.

**Not covered.**  A merge of two free blocks (a free block after a free
block) does not happen: the sweep visits the free block before A, and
first-fit never makes two adjacent free blocks in this run.  The merged
block is not allocated from afterwards.

**Checks.**  Clean without `--retry` at Z3 seeds 0, 1 and 2, each seed on
its own throwaway copy of the cache, one check at a time (seconds, seeds
0/1/2): `FFWCoalHeap` 24/25/25, `FFWCoal` 22/24/23.  No admits or assumes;
rlimits 20 and 40.  Both are in `ROOT_MODULES`.  No specification change.

Clean `gmake -k -j3 verify` from an empty cache in a scratch worktree
(1h51m), with steps 2 and 3 in the tree: 653 checked files.  The one
failure is the known Darwin timeout in akhil's `GC.Gen.Run.NurseryFrame`
(line 185).

### 18.19 Physical equality in T1 (2026-12-01)

T1 (§16.15) says the collector is invisible to the program: every run
with no failed allocation is `transparent` for a reference program, under
renamings `ι i` from reference objects to blocks.  It did not say that the
program's `==` is preserved.  Now proved, for T1's own witness, at every
point of the run.  `t1` and `transparent` are unchanged (option (A),
approved 2026-12-01).

**New module `GC.Spec.Top.T1Phys`.**
- **Statements.**
  - `phys_eq ι x`: two values the program holds (`Run.held`: its roots,
    and the pointer fields of the major and young blocks it can reach)
    are equal exactly when the reference values they stand for (`vcorr`)
    are.
  - `phys_words enc ι x`: the same for the machine words, `enc v1 ==
    enc v2` exactly when the reference values are equal, for any encoding
    `enc` that is one to one on the words the heap can hold (`enc_ok`).
  - `held_named ι x`: every value the program holds stands for a
    reference value, so the two statements are not vacuous.
  - `t1_phys c sty`: T1's shape, with all three at every point `i <=
    length es` for the same `prog` and `ι`.
- **Results.**
  - `t1_phys_ok c sty`: `t1_phys`, for any components and either style
    (from `T1Rep.t1_run2`, the witness of T1).
  - `byte_enc_ok`: the byte heap's encoding `Word.concv` is one to one on
    the words it can hold (from `absv_concv`).  `ff_words`,
    `pages_words`: so for the first-fit and pages collectors (`FFComps.fc`,
    `PagesComps.pc`), two machine words the program holds are equal
    exactly when their reference values are.
- **Proof.**
  - Values.  A reference value fixes the value (`T1Tr.tv_unique`).  A
    pointer the program holds targets a visible block (`TrVis.vis_root`,
    `vis_field`), and `scorr` renames one reference object to each
    visible block (`inj`), so the value fixes the reference object; the
    offset follows (`phys_pair`, `phys_at`).
  - Words.  Every value the program holds is a storable word
    (`held_storable`):
    - an integer stands for a reference integer, and every reference
      integer came from a run event whose values the program's
      obligations make storable (`rints`, by induction on the reference
      program: `rints_step`, `event_of`, `rints_upto`);
    - a pointer resolves inside a block with a field (its reference
      object has one, `rints`) of a well-formed heap (`gc_correct`'s
      `concl_point`), so it is in range, and the representation is
      faithful, so it is storable.
- **Not vacuous.**  A variant claiming `v1 == v2 <==> rv1 =!= rv2` fails to
  check (scratch copy, not kept).

**akhil's result.**  `GC.Gen.Run.Observation.physical_equality` is the
analogous result in akhil's run model: two words that represent valid
ideal values (`value_rep`) under his simulation invariant (`sim_inv`) are
equal exactly when the values are.  It is not used here: our runs
(`GC.Spec.Top.Run`) are not linked to his `sim_inv`; only the minor
collection is (§18.11).  Linking the two run models would be a separate
piece of work.

**What it does not cover.**  The values are the program's roots and the
pointer fields of the blocks it can reach.  A word of a no-scan block is
raw bytes and stands for itself; it is not compared with values.  The
stop-the-world replay of part 2 has its own `transparent`, so the same
lemmas apply to it, but `t1_phys` states the property for the run only.

**Checks.**  Clean without `--retry` at Z3 seeds 0, 1 and 2, one seed at
a time on throwaway caches (seconds, seeds 0/1/2): `T1Phys` 20/16/25.  The
first version passed at seed 0 and failed at seeds 1 and 2 (an index
bound under `move_requires` in `ev_words`); the allocation case now goes
through `alloc_words`.  No admits or assumes; rlimit 20.  In
`ROOT_MODULES`.  No specification change: `t1` and `transparent` are
unchanged; `t1_phys` and its definitions are new statement text in the
new module, as approved.  Full clean `gmake -k -j3 verify` in a scratch
worktree (nothing else running): 654 files checked, 499 `Verified
module` lines (496 before plus `FFWCoalHeap`, `FFWCoal` and `T1Phys`),
6642 s; one error, the known Darwin timeout in akhil's
`GC.Gen.Run.NurseryFrame` line 185, unrelated to this change.  The only
"admitted" lines are the usual interfaces without implementations
(`GC.Impl.ArrayWord`, `GC.Spec.ZeroAddr`, Pulse/F* library), the same as
at step 2.

### 18.20 The runtime's first-fit minor collection: `FFMinorGen` (checkpoint 1, 2026-12-01)

Goal: the OCaml runtime's minor collection, for first-fit, calls our
`GC.Impl.FFMinor.minor_collect` (exactly the model's `collect (fftal ph)`,
§18.14) instead of akhil's `minor_collect_with`; `VERGC_MINOR` chooses,
with akhil's the default until the benchmarks pass.  The bridge holds
akhil's collector state (`GC.Gen.Impl.gc_state`), so the call goes through
an adapter with his `minor_collect` contract (the user's option (B)).
Update (2026-12-03): the benchmarks passed; see section 18.21.  In the merged runtime (runtime-select, decision 1 of 2026-12-21) the default minor collection is akhil's, and VERGC_MINOR=ff is opt-in.

**The extra condition (option B+, the user's decision 2026-12-01).**  Our
collection's precondition includes the first-fit allocator's invariant
`(fftal ph).inv = FFWrite.fshape ph`, and akhil's state does not give it:
- every block in use has a field (`FFAlloc.nz`), in every phase -- his
  invariants (`well_formed_heap_with`, `major_heap_shape`, `phase_shape`)
  have no such clause, though his `allocate` asks wosize >= 1;
- idle, the sweep's invariant at a finished cursor (`FFAlloc.ishape`,
  including `no_adjacent_free`); his idle shape
  (`collection_heap_shape`) does not state coalescing.
So an adapter with exactly his contract is not provable.  B+ adds
`FFWrite.fshape (iph ph) s fp` as the one extra precondition and gives it
back in the postcondition; it is a new trusted condition of the bridge
(§18.5), checked at run time under `VERGC_CHECK_HEAP=1`.  B++ (later)
proves akhil's other entry points keep it; option (C), generalising
FFForward/FFMinor over the invariant, was declined (it changes modules in
the open PR).

**New modules.**
- `GC.Spec.Top.FFMinorGen` (spec):
  - `failed_oom`: a failed promotion (`Promote.Fail.failed (fftal ph)`) is
    akhil's `cheney_oom` at `gph ph`: the first refused allocation,
    carried to his loop state (`FFCheney.toc`), is an attempt of his run
    (`cheney_attempts`) whose promotion fails (`promote_fails_for`).  By
    induction through the root, field and scan loops, with his equation
    lemmas and `FFCheney.one_eq`/`fields_eq`/`roots_eq`.  Needs no shape.
  - `closure_no_oom`: a promotion that did not fail is his
    `cheney_no_oom` (the converse of `FFCheney.no_oom_closure`): from
    `PromoteFail.promote_failed` (every root and every queued object's
    fields covered, the queue's invariant) to `fwd_well_formed`.
  - `iph`, akhil's phase as the model's, and `iph_eq`
    (`gph (iph ph) == ph`, `ffree_of (iph ph) == phase_free ph`).
- `GC.Impl.FFMinorGen` (Pulse): `minor_collect gh roots nroots fwd_arr
  queue slots nslots`, with akhil's `GC.Gen.Impl.minor_collect` pre and
  post verbatim (`gc_state` at `'ph 'sp`, `minor_slots_ok`,
  `minor_collect_post_with 'ph (phase_free 'ph)`, the marking roots
  condition), plus `fshape (iph 'ph)` before and after.  `pre_of`: his
  state gives `Loop.cpre` (his nursery shape includes `minor_infix_wf`),
  the guards (`gd_of_complete`) and the remembered set for
  `ffree_of = phase_free`.  `post_eqs`: our result is his
  (`FFCheney.collect_eq`, `promote_all_eq`), which keeps his shape
  (`CheneyGeneric.cheney_collect_with_preserves_shape`), and the
  invariant is kept (`Collect.collect_inv`).  `post_flag`: the two
  lemmas above and the isomorphism.  The collector-state lemmas are
  copies of akhil's private ones in `GC.Gen.Impl.fst`
  (`minor_collect_keeps_shape`, `mark_cache_minor_at`,
  `mark_state_minor`, `minor_collect_with_isomorphism_post`); his modules
  are unchanged.

**Checks.**  Each module on its own (`tools/try-module.sh`, no `--retry`,
`--z3refresh` for the impl module), seeds 0/1/2: spec 10.8/10.4/7.7 s,
impl 10.3/13.4/14.4 s.  No admits or assumes; rlimit at most 40.  In
`ROOT_MODULES`.  Full clean `gmake -k -j3 verify` of the worktree before
the change (nothing else running): 654 files, 499 `Verified module`
lines; one error, the known Darwin timeout in akhil's
`GC.Gen.Run.NurseryFrame` line 185.

**Witness (2026-12-02).**  `GC.Impl.FFMinorGen.init_pre`: the initial
heap at Idle (`FFAlloc.init_heap`, one free block; the empty nursery
`m_empty`; no roots, no remembered slots, a zero forwarding array) meets
the adapter's precondition: akhil's `phase_shape … Idle scan_none`, his
`minor_slots_ok`, and `fshape (iph Idle)`.  The rest of `gc_state` is
memory the bridge allocates.  `m_empty` is `noextract` (a spec value).
Seeds 0/1/2: 7.9/7.7/7.8 s, no retry, `--z3refresh`.

### 18.21 Extraction and the bridge (checkpoint 2, 2026-12-02)

**Extraction.**  `GC.Impl.FFMinorGen` is a Custard entry module and an
API module of the main C bundle.  With `--ext fly_deps` F* takes one file,
and the adapter is not a dependency of `GC.Gen.Impl.Barrier`, so the
extraction's root is now `GC.Gen.Impl.Extract`, a module that only names
both (it extracts to nothing; in the generational `ROOT_SRC` and the root
`ROOT_MODULES`).  `GC.Impl.FFMinor` and `GC.Impl.FFForward` are API
modules too: as internal (static) functions KaRaMeL gave them the short
names `minor_collect`, `scan_loop`, `forward_if_minor` and renamed akhil's
public ones (`minor_collect0`, ...) instead.  As API modules they keep
their prefix (`GC_Impl_FFMinor_*`, `GC_Impl_FFForward_*`).  The bridge
calls `GC_Impl_FFMinorGen_minor_collect`.

**Snapshot.**  Split at blank lines, every block of the old snapshot is in
the new one byte for byte (the "KaRaMeL invocation" line aside), in every
file; some of akhil's declarations moved in `GC_Gen_Impl.h`.  The
additions are the 14 functions of FFMinorGen, FFMinor and FFForward (in
`GC_Gen_Impl.c` and `.h`).  `krmlinit.c` is not copied (the snapshot keeps
its own).

**Bridge** (`verified_gc/alloc_gen.c`).
- `VERGC_MINOR=akhil|ff|compare` (default ff since 2026-12-03, akhil
  before; an unknown value is ff, with a warning): every verified minor
  collection goes through `run_minor_collect`.  `compare` runs akhil's,
  restores the inputs, runs ours and compares the flag, major heap, free
  list head, phase record, bump, cleared nursery, roots and forwarding
  array; a difference is fatal.  Ours is kept.  It copies the heap twice
  per collection: for tests only.  Its buffers grow with the heap,
  nursery and forwarding array (a first version sized them once and
  `gc_explicit.native`, which resizes the nursery, overran them).
- `VERGC_CHECK_HEAP=1`, in every mode, before every minor collection: a
  walk of the major heap that ends exactly at its end, every block in use
  has wosize >= 1, and at Idle no two adjacent blocks are both free (the
  B+ condition above).
- The stw full collection runs `full_gc`'s body itself, in every mode
  (the user's decision 2026-12-02): `run_minor_collect`, `start_cycle`,
  `major_slice(UINT64_MAX)` until idle.  The minor heap snapshot it kept
  for counting promoted words is gone: they are counted right after the
  minor step, as in `do_minor_gc_core`.
- `VERGC_MINOR_STATS=1`: a `vergc-minor:` line at exit, with the mode,
  the promoted words, the comparisons, and count/mean/max microseconds of
  the verified call alone, the whole minor collection and the whole full
  collection.

**Tests (2026-12-02).**  `make test` and `make test-native` under
`VERGC_MINOR=compare` and `=ff`, each with `VERGC_MAJOR=stw` and
`incremental`, all with `VERGC_CHECK_NURSERY=1 VERGC_CHECK_HEAP=1`: all
eight pass (correctness tests, smoke tests, the five differential checks
against stock).  Compare found no difference between the two collections.
Bytecode compare runs take 8-17 minutes (two copies of the heap per
collection); ff runs 8 s-2 min.

**OCaml testsuite (checkpoint 3, 2026-12-02).**  `VERGC_MINOR=ff
VERGC_CHECK_HEAP=1`, as testsuite.yml (world.opt and ocamltest built under
the mode, `make all`, TIMEOUT=300), stw then incremental, on this Mac:
both modes 2929 passed, 54 failed, 6 errors, 41 skipped of 3141;
`testsuite_report.py`: 0 new failures, and 6 expected failures now pass in
both modes (eintr.ml bytecode and native, output-complete-obj test.ml
1.1.1 and 2.1.1, typing-modules merge_constraint.ml,
unboxed-primitive-args test.ml).  The same six pass under
`VERGC_MINOR=akhil` on the same build, so they are not our collection's
doing; the list's reasons for them (MAX_ROOTS, which `alloc_gen.c` no
longer has; -output-complete-obj packaging) look stale or specific to
Linux CI.  The expected-failure lists are unchanged.

**Benchmarks (checkpoint 4, 2026-12-02).**  Native, the 16 programs of
pgc-pages-rt's `tools/pages-bench.py` with its heap sizes, akhil against
ff in stw and incremental, 3 interleaved runs (configuration order
reversed on the middle run), each started at a 1-minute load below 2.5
(1.79-2.50, median 2.28), medians; every output equal to stock's.
livegraph runs out of major heap in stw at 16 M words under both
collections, so it was rerun (all four configurations) at 32 M words.
- ff's minor pause mean, GC time, wall time and peak RSS are at most
  akhil's +0.4% in every program and mode (wall: 0.75-1.004; GC time:
  0.68-1.001; mean pause: 0.67-1.000; RSS: 0.73-1.000).
- The median of the worst minor pause is above akhil's by more than 5%
  in five cases: markbench stw 1.15 and inc 1.65, bt18 inc 1.08, fft inc
  1.10, livegraph stw 1.18.  In the first four the worst pause varies
  about 2x between runs of one configuration (akhil markbench stw:
  5.3/9.9/6.1 ms) and the ranges overlap; in livegraph stw ff's three
  (5.5/6.5/9.1 ms) are all at or above akhil's (5.4/5.6/5.6 ms).

**Default ff (2026-12-03).**  `VERGC_MINOR` unset (or unknown) is now ff;
`akhil` and `compare` stay selectable.  After the rebuild, `make test` and
`make test-native` with `VERGC_MINOR` unset, `VERGC_CHECK_NURSERY=1
VERGC_CHECK_HEAP=1`, stw and incremental: all four pass (stw 121 s and
24 s, incremental 63 s and 30 s); `VERGC_MINOR_STATS` reports mode=ff
when unset.

The five worst-pause cases above, rerun: native, 7 interleaved runs each
(akhil and ff alternating which goes first), each started at a 1-minute
load below 2.5 (1.90-2.50, median 2.33), livegraph at 32 M words; all 70
outputs equal to stock's.  Worst minor pause, median [range] in ms:

| Case | akhil | ff | ff ÷ akhil |
|---|---|---|---|
| markbench stw | 6.33 [4.97-9.19] | 5.69 [4.00-8.43] | 0.90 |
| markbench inc | 6.31 [5.22-13.05] | 5.19 [4.81-10.16] | 0.82 |
| bt18 inc | 9.13 [6.75-74.16] | 6.59 [3.98-44.49] | 0.72 |
| fft inc | 4.90 [4.47-9.24] | 4.94 [3.89-7.75] | 1.01 |
| livegraph stw | 5.69 [4.51-8.51] | 5.13 [3.40-5.68] | 0.90 |

None is above akhil's by more than 5%; every pair of ranges overlaps, and
the spread within one configuration (up to 11x in bt18 inc, one outlier
run each) is far larger than any difference between them, so the
checkpoint-4 flags were noise.  In the same runs ff's mean minor pause is
0.88-1.002 of akhil's, and wall time 0.92-1.004.


### 18.22 The runtime's pages mode through the wrappers: `TopRt` (step B, checkpoints 1-2, 2026-12-03)

Goal of step B: the OCaml runtime's pages mode (`VERGC_ALLOC=pages`)
calls our verified page promotion for every minor collection, in every
phase and both modes, with no unverified glue.  The user's route B: the
runtime drives the pages code through `GC.Impl.Pages.TopMark` (§18.15),
whose `crep3 c sty es` (the code's state represents the configuration
after the events `es`) is the precondition of every wrapper and the
postcondition of the one before, so the page invariant of every phase is
proved and none is a trusted condition of the bridge.  `TopMark` and the
other modules of PR #66 are unchanged.

**Extraction (checkpoint 1).**  `TopMark` (and now `TopRt`) are Custard
entry modules, named by `GC.Gen.Impl.Extract`, and API modules of the
main bundle; so are `Pages.Minor`, `Pages.Cheney` and `Pages.Forward`
(else their `minor_collect`, `scan_loop`, `scan_one` and
`forward_if_minor` take the short names and akhil's become `*0`, as with
`FFMinor`, §18.21) and `Pages.TopMinor` (else its `fsz`, the forwarding
array's length, is a static folded from the spec's 2048-byte nursery; as
the public `GC_Impl_Pages_TopMinor_fsz` the snapshot's `krmlinit.c`
resets it from the runtime's nursery size, checkpoint 3).  `GC.Spec.Heap`
is no longer extracted without its prefix: it put no symbol in the C
before, and the wrappers call its `hd_address`, which clashed with
`GC.Impl.Heap`'s.  Every block of the old snapshot is in the new
extraction byte for byte; only functions were added; the C compiles with
the runtime's flags.

**The adapter, `GC.Impl.Pages.TopRt` (checkpoint 2).**  What the runtime
needs and the wrappers do not offer as they are; each function keeps
`crep3`:
- `alloc_rt c wz tag w v`: `EAlloc wz tag [v; ...; v]` (`ealloc`, the Fill
  `rep wz v`), every field the word `w = concv v`, not a young pointer
  (the runtime passes `Val_unit`).  `alloc3` asks the table for room for
  every field (`tcap - n >= wz`), a million entries for `Array.make` of a
  million; a Fill with no young word remembers nothing
  (`ynew_const`: `CodeMinor.ynew_s` is empty), so `alloc_rt` does not
  touch the table.  It is `Pages.Top.alloc_top` with a constant Fill
  (`fill_const`) and `TopMark.alloc_side3` for the rest of `crep3`.
  Returns the block, or 0 when the heap has no room (no change).
- `grow_rt c nt ncap`: the table copied into the caller's array `nt`
  (`ncap >= tcap`); returns the state with the new table
  (`with_tbl c nt ncap`); the old array is the caller's again.
  `caml_modify` cannot run a minor collection (its C callers hold unrooted
  values), so a full table grows, as 4.14's does, and `write3` is retried.
  (`tbl_prefix`: the table is its first `n` words.)
- `minor_rt c fa q yr k0 mr`: `EMinor` by `minor_run3` (the collection of
  the phase, `Pages.Minor.minor_collect` at `CM.mtal`), then the first
  `k0` words of its roots, the rewritten young roots, copied back into
  `yr` in order (`roots_back`, from `Own.roots_after`), and its vector
  freed (`minor3` frees them unread).  False is the model's `OutOfRoom`
  (`stopped3`).
- `sweep_rt c budget`: up to `budget` steps of `sweep3`, `EEnd` included;
  true when the sweep has ended (idle), and always when `budget >
  n_pages` (`sweep_moves`: each step moves the cursor past a unit; from
  the last page on, the step is the end).
- `full_rt`: a whole cycle at once (stw): `start3`, one unbounded
  `slice3` (it ends marking and hands over), then `sweep_rt` with a budget
  of `n_pages + 1`; `cycled`: the run after the start, then the rest of
  the cycle with a hand-over, idle again.  Never fails on an empty
  nursery.
- `phase_rt`: the phase code (0 idle, 1 marking, 2 sweeping; akhil's
  `ps_kind` numbers them 0 idle, 1 sweeping, 2 marking), which tells the
  bridge which wrapper it may call.
`nextu_ge`, `allowed_last` and `sweep_moves` are copies of
`CodePagesExample`'s, so that `TopRt` does not depend on the witness
run's modules.

**Witness (vacuity rule).**  `GC.Impl.Pages.TopRtExample.toprt_example`,
with `GC.Spec.Top.PagesRtExample` for the model's side: on a fresh state
(`CodePagesExample.fresh`), the first seven events of the pages
incremental witness run (`PWIncB.es_inc`): A = [1; 1], B = [1] and C = [B]
by `alloc_rt`; K (a closure with an infix header) by `alloc3`; the table
moved from 16 to 32 words by `grow_rt`; A.0 := B and B.0 := the infix
pointer into K by `write3`; roots [A].  Then `full_rt` on the roots [A],
which does not fail (the nursery is empty; `CodePagesExample.start7`).
Then a cycle step by step with a minor collection with one young root in
each phase (`young_minor`: roots dropped, a young block holding 1
allocated by `yalloc3`, then `minor_rt` with that block's word as its one
young root, `Own.kof` = 1): marking (after `start3`), sweeping (after an
unbounded `slice3`), idle (after `sweep_rt` with budget `n_pages + 1`).
The model's side: `last_step`, `nil_allowed` (`ERoots []` is allowed in
any phase), `yalloc_ok`, and `yroot_word` (after that allocation from no
roots, the promotion's young roots are one word, 8 below the bump
pointer).  A collection that promotes needs a major allocation, which
the model does not promise here, so from the first of those on the run
goes on only while each collection succeeds.

**Checks.**  `GC.Impl.Pages.TopRt`, `GC.Spec.Top.PagesRtExample` and
`GC.Impl.Pages.TopRtExample` each verify at `--z3seed` 0, 1 and 2,
without `--retry` (`RETRY=" "`), with the Makefile's flags
(`--z3refresh` included for the impl modules); rlimits 40 or below, no
admits or assumes.  `PagesRtExample`'s slowest query at seed 1 takes
0.07 s (`--query_stats`; the module 6.7 s); `TopRtExample` takes about
70 s, F* at about 1.6 GB.  (A seed run that took three hours did so
because the machine slept, dark wakes only; none of the checks is slow.)
`TopRt` and `TopRtExample` are in `ROOT_MODULES` (`PagesRtExample` is
checked as the witness's dependency).

**Young words as the runtime stores them (checkpoint 3, 2026-12-04; this
branch only, not PR #66).**  The model's young pointer is a nursery
offset (`Word.is_young_w`: aligned, `8 <= w < minor_heap_size`), but OCaml
stores a young value in a field as its absolute address
(`minor_base_addr + offset`).  akhil's code reads such a word through
`GB.to_minor_offset_u64` (his barrier's `GC.Gen.Barrier.is_young`,
`Pages.Cheney`'s field scan, `UpdatePtrs.rewrite_heap_slots`); the proofs
equate the two forms by the trusted `GB.to_minor_offset_stable_above_minor`
(`compat.c`; `CodeFFMinor.young_eq` rests on it).  Two of the pages
wrappers tested the stored word as an offset, so at run time:
- `TopMark.write3`'s remember test (`TM.young_u64 w && not (TM.young_u64
  old)`) would never remember a major-to-young store;
- `TopMinor.count_young` and `fill_roots` (`ysel_u64`) would add no
  remembered slot's young target to the promotion's roots, so a block
  reachable only from a remembered slot would not be promoted.
The witness runs never store a young value into a major block, so they
did not show it.  The user's choice (option 2 of two; the other was
translating in the bridge): the tests translate first, as akhil's barrier
does.  `TopMinor.young_tr` and `ysel_tr` are `young_u64` and `ysel_u64` of
`to_minor_offset_u64 w`, with the same refinements, proved by `tmo_id`
(`to_minor_offset w == w`, from `to_minor_offset_in_minor_range` and the
trusted `to_minor_offset_stable_above_minor`).  `write3` remembers by
`young_tr`; `count_young` counts by `ysel_tr`, and `fill_roots`' `push_if`
pushes the translated word (the offset; in the model the same word).  No
statement changed; `young_u64` and `ysel_u64` are unchanged (`alloc2`'s
and `alloc3`'s Fill and `GC.Impl.FFGen` still use them: the runtime's
`alloc_rt` fills with `Val_unit`).  The trust is the one akhil's
generational code already has; nothing new is trusted.

Checks: `GC.Impl.Pages.TopMinor` and `GC.Impl.Pages.TopMark` at seeds 0, 1
and 2, one at a time, without `--retry`, with `--z3refresh`, nothing else
running: TopMinor 204, 219, 227 s; TopMark 365, 350, 329 s.  The new
functions' largest query uses 0.54 of 40 (`fill_roots`); `write3`'s
5.8 of 40.  Not changed, and the closest to the limit: `TopMinor.alloc2`
up to 34.2/40 (86%, seed 2; 64% at seeds 0 and 1) and `TopMark.alloc3` up
to 30.5/40 (76%, seed 0).  Their dependents (`.depend`), seed 0, no `--retry`, the Makefile's flags:
`GC.Impl.Pages.TopRt` 86 s, `GC.Impl.FFGen` 249 s, `GC.Impl.CodeEnd` 18 s,
`GC.Impl.CodePagesExample` 59 s, `GC.Impl.Pages.TopRtExample` 66 s,
`GC.Impl.CodeExample` 23 s, `GC.Gen.Impl.Extract` 2 s; no query failed,
the largest 22.3/40 (`FFGen.allocg`).  (The first run of three of them
took 1-2 hours each because the machine slept with its lid closed, which
`caffeinate -i` does not prevent; they spent under 30 s in Z3, and were
rerun awake.)

**The start-up is trusted (checkpoint 3, 2026-12-05; the user's
decision, option 1 of two).**  `init3` is `init_top` (`zero_heap`, then
the layout step `init`, `pr := 0`, `cr := 0`) followed by
`minor_heap_reset` and `tn := 0`.  `zero_heap` writes zero to the spec
heap `[0, heap_size)`; under the bridge's NULL-base trick (`heap.data =
NULL`, every offset an absolute address, §18.21) that is every byte of
the process below the end of the major heap, and the first pages run
crashed in it.  The build's hooked copy of the C
(`verified_gc/pages/hook_allocate.py`, which writes
`GC_Gen_Impl_hooked.c` from the snapshot; the snapshot is unchanged)
appends `vergc_pages_init3_nozero`: `init3` minus `zero_heap`, the same
calls in the same order.  The script checks that `init3` and `init_top`
have exactly the bodies it was written against, so a change to either
stops the build.  The major heap comes from `calloc`, so it is zero on
`[zero_addr, heap_size)`, the only part the collector reads or writes;
the model's initial heap also calls the bytes below `zero_addr` zero,
and nothing reads them.  So pages start-up is now trusted, like
first-fit's (§18.5, §18.13 item 5).  **The later fix (option 2):**
`Pages.Top` and its spec zero from `zero_addr`, not from 0, after PR #66
merges; then the bridge calls `init3` itself.

**Option 2, done another way (2026-12-21).**  Instead of changing where
`Pages.Top` and its spec zero from, `GC.Impl.Pages.TopRt` has
`init_top_zero` and `init_rt`.  They are `Pages.Top.init_top` and
`TopMark.init3` without `zero_heap`, and they require that the heap is zero
on entry (`is_heap heap PAl.zero_heap`), as first-fit's `FFRt.init_rt` does
(§18.31).  `Pages.Top` and `TopMark` are unchanged.  `pages_init`
(`alloc_gen.c`) calls the extracted `GC_Impl_Pages_TopRt_init_rt`, and
`hook_allocate.py` no longer appends `vergc_pages_init3_nozero`.  So the
start-up code is proved; the trusted part is only its precondition, that
`calloc` zeroes the major heap and nothing writes it before the call.  The
witness: `TopRtExample.toprt_example` now starts from `fresh_rt`, which
calls `init_rt` on a zero heap.

### 18.23 The bridge in pages mode, stw (checkpoint 3, 2026-12-06)

`VERGC_ALLOC=pages` (stw only; with `VERGC_MAJOR=incremental` it is a
fatal error for now) runs the runtime's major heap through the verified
wrappers of `TopMark` and `TopRt`; first-fit mode (`VERGC_ALLOC` unset or
`firstfit`) is unchanged.

**The bridge** (`verified_gc/alloc_gen.c`, "Pages mode"):
- start-up: the page state's arrays from `calloc` (a page record per page,
  `w_len` = 272 words, the remembered table of 1024 entries, the phase,
  cursor and length cells), akhil's mark cells reused, then `init3`
  without `zero_heap` (trusted, §18.22);
- a major allocation (`caml_alloc_shr`, direct or by the runtime) is
  `alloc_rt` with `Val_unit`; 0 is the usual failure path (a full
  collection and a retry, then `Out_of_memory`);
- `caml_modify`, `caml_initialize` (and `caml_array_fill` through them) on
  a major field is `write3`, its block found from the field's address
  (`pages_block_of`: pool arithmetic, or the run's head page from a cache
  checked against the page records, then a header walk), the table grown
  by `grow_rt` and `write3` retried when it is full; the runtime's
  `caml_ref_table` gets nothing;
- a minor collection is `minor_rt` on the young roots (the roots that are
  nursery offsets, in `caml_do_roots` order, plus static slots that
  `caml_ref_table` remembered), written back in order;
- a full collection is `minor_rt` then `full_rt` on the major roots
  (`Own.mr_ok`), with no young root;
- the phase predicates read `pr` (TopMark's codes 0/1/2 = idle, marking,
  sweeping; akhil's `ps_kind` numbers sweeping 1 and marking 2);
- `krmlinit.c` sets `GC_Impl_Pages_TopMinor_fsz` from the runtime's
  nursery (`minor_heap_size / 8`).
`VERGC_MINOR` in pages mode: `pages` (the default), `akhil` and
`compare`.  `akhil` runs akhil's `minor_collect` on the page heap, its
promotions sent to `alloc_rt` by a hooked `allocate` (the build's copy of
the C, `pages/hook_allocate.py`), with each remembered slot's young value
added to its roots (it promotes from roots only, as in first-fit mode);
TEST ONLY, UNVERIFIED, never the default.  `compare` runs it, restores
the input, runs ours, and stops unless the heap, the page records and
words, the phase, the bump, the table and the young roots agree.

**`TopMinor` for extraction.**  KaRaMeL could not extract `write3` with
`young_tr` and `ysel_tr` inlined (a `let` inside `&&`, Warning 11).  With
the user's approval `inline_for_extraction` was dropped from both and
their bodies bind `let x = to_minor_offset_u64 w` first; no statement or
proof changed.  `TopMinor` and its 8 dependents verified at seeds 0, 1
and 2.  `make snapshot`: every old block byte-identical, only additions.

**`caml_ref_table` in pages mode (audit).**  Every runtime path that
touches it:
- `memory.c` `caml_initialize`, `caml_modify`, and `array.c`
  `caml_array_fill` (through them): `vergc_initialize`/`vergc_modify`
  return 0 for a major field (`write3` remembered it), so they add only
  slots outside both heaps (static data);
- `minor_gc.c` table set-up, `caml_alloc_table` and
  `caml_realloc_ref_table`: growth for those static slots only;
- `minor_gc.c` reset in `caml_set_minor_heap_size`: unreachable after
  start-up; the stock `caml_empty_minor_heap` uses are inside `#if 0`, and
  `caml_empty_minor_heap` and `memprof.c` call the verified minor
  collection;
- `major_gc.c` (stock marking and ephemerons) and `compact.c` (an
  assertion): unreachable, the verified collector runs instead;
- `weak.c` (`ephe_ref_table`): weak references and ephemerons are not
  supported in any mode (§18.5); `obj.c` truncate is disabled;
- the bridge: `collect_minor_roots_and_refs` reads it (static slots as
  roots, written back), the minor and full collections empty it, and only
  first-fit passes it to the collector as slots.
Raw stores into a new block (`caml_alloc_small`, `caml_alloc_shr`
callers) of values that are not young are trusted, as with first-fit.

**Room for a promotion (policy).**  `alloc_exact_promotion` (60% of a
4M-word heap live, then garbage churn) failed in pages mode: the
promotion found no free page.  The page dump at the failure showed 613
pages of class 108 (the dropped victims) and 323 full pages of class 65
(the churn), none free, before the first full collection was due.  Not
the verified code (the failure is the model's `OutOfRoom`), nor a lost
block: the stw safety net counts words promoted since the last full
collection, which is first-fit's space but not a page heap's (a slot
rounds up to its class, at most 1.11 times; a page's tail; a partly used
page per class), so with 60% live it fired too late.  The bridge now
measures the page heap's space in use after each full collection and, in
pages mode, also runs a full collection before a minor one when that
space plus 1.15 times the words promoted since and the nursery, plus a
page per class, exceeds the heap (`pages_room_low`; not right after a
full collection).  The test then passes at 60%, 65% and 70% fill.  (Checkpoint 4 made the estimate stricter: no credit for free slots, the
room of two nurseries, and an exact count of the free pages when it is
tight: §18.24.)

**Tests** (`make test`, `make test-native`; 35 and 17 sections):
`VERGC_ALLOC=pages VERGC_CHECK_NURSERY=1` under `VERGC_MINOR=pages` and
`compare`, and the first-fit default: all pass.  Under `compare`, our
minor collection equals akhil's byte for byte at every collection
(binarytrees 12: 342 collections, the words promoted equal to
first-fit's).

**Measurements** (native, stw, median of 3 interleaved runs, 1-minute
load 2.21-2.48 at each start, every output equal to stock's; first-fit
= `VERGC_MINOR=ff`, pages = `VERGC_ALLOC=pages`; heaps as in the earlier
allocator comparison; start-up RSS = an empty program with the same
heap; GC time = the runtime's minor and full pauses):

| Program | wall s ff / pages | GC s ff / pages | start-up RSS MB ff / pages | peak RSS MB ff / pages |
|---|---|---|---|---|
| bdd (72 MB heap) | 5.92 / 6.17 (1.04) | 1.65 / 1.94 (1.18) | 2 / 13 | 28 / 32 (1.15) |
| minilight (32 MB) | 1.53 / 1.63 (1.06) | 0.56 / 0.67 (1.21) | 1 / 7 | 13 / 15 (1.20) |
| bt16 (512 MB) | 11.91 / 11.98 (1.01) | 10.40 / 10.57 (1.02) | 9 / 75 | 525 / 483 (0.92) |

The barrier (`VERGC_BARRIER_STATS=1`, timed runs): bdd makes 22.6 M
major-field writes, minilight 0.1 M, bt16 none.  On bdd the lookup plus
`write3` take about 0.4 s after the clock's own cost (about 6% of the
run; rough, the clock costs most of what it measures); minilight 0.2%.
The wall-time gap equals the GC-time gap on both (bdd 0.25 s against
0.29 s), so the pages barrier costs about what first-fit's does.
Start-up memory: `init` writes a header into every 32 KB page, which
touches one 4 KB OS page in eight: an empty program holds about an
eighth of the heap (75 MB of a 512 MB heap).  The peak is no worse (bt16
lower), but a small program with a large fixed heap pays it; a lazy
layout (a page's header written on first use) would change the verified
`init` and is not done.

### 18.24 Pages in incremental mode (checkpoint 4, 2026-12-06)

`VERGC_ALLOC=pages VERGC_MAJOR=incremental` now runs; the stw pages mode
and first-fit (both modes) are unchanged.  Every operation is still one
of the verified wrappers, each from `crep3` to `crep3`, at the runtime's
4.14 pacing (`paced_slice`, the same code first-fit mode uses):
- **the start of a cycle** (`start_major_cycle`, after the minor
  collection that the trigger or `begin_cycle_now` runs): `minor_rt` has
  promoted the nursery and the young roots are written back, so
  `pages_start_cycle` calls `start3` with no young root and the major
  roots (`pages_major_roots`, as `full_rt` is given them in stw).  `start3`
  runs a minor collection of its own first (of the empty nursery; it
  cannot fail: `cyng == ms0 ==> ok`) and does not return rewritten roots,
  which is why the runtime's minor collection is `minor_rt` beforehand.
  It runs inside `nursery_begin`/`nursery_end`; native code resets
  `young_ptr` first, so that the window sees the empty nursery;
- **a mark slice**: `slice3` with the slice's budget in words of marking
  work; a finish passes `UINT64_MAX`, which ends marking (`slice3`'s
  `GI.unbounded` clause) and hands over to the sweep;
- **a sweep slice**: `sweep_rt` with the budget in pages (`budget / 4096 +
  1` steps; a step sweeps a page or a run); a finish passes `n_pages + 1`
  steps, which ends the sweep (`sweep_rt`'s `budget > n_pages ==> fin`);
- **a minor collection** in any phase: `minor_rt`, as in stw (the model's
  `EMinor` keeps the phase; its copies black while marking);
- the barrier (`write3`, which darkens the old value while marking) and
  allocation (`alloc_rt`) are stw's.
The phase is read from `pr` (0/1/2 = idle, marking, sweeping).
`vergc_allocation_color` in pages mode is now `alloc_ph`'s rule: black
while marking, white otherwise, mid-sweep included (in stw it answered
black whenever not idle, which never mattered there).

**Room.**  First-fit's incremental check (`ensure_room_for_promotion`)
walks its free list, which is empty in pages mode.  Pages mode uses
`pages_room_low` with the words promoted or allocated since the last
cycle ended (`since_end`; the space is measured in `cycle_ended`).  When
it is low before a minor collection, a cycle in progress is finished
(`finish_promote`); if still low, a whole collection runs (`full_room`).

The first version (§18.23's) credited the free slots of pool pages as
room, and asked for one nursery's room.  Two runs with tiny slices
(`VERGC_SLICE_WORDS` 200 to 20000) failed a promotion:
- livemap (1 M map entries, a 25 M-word heap), mid-mark, with the
  estimate saying there was room: class 1 (3-word slots, the records and
  list cells) was full and no page was free, while class 4 (6-word slots,
  the map's nodes) held 2.3 M free words.  A free slot serves its own
  class only;
- binarytrees 14 (33.5 M words; its 129-word arrays are just over the
  largest class, so each goes in a run), right after a cycle the check had
  finished: about 7800 of 8191 pages in use, 54 free.  What was promoted
  while the long marking ran is black and survives that cycle (floating
  garbage); only a whole collection frees it, and a collection starts
  with a minor collection that needs room of its own, which the check's
  "not right after a collection" rule then refused to run.
`pages_room_low` now asks for the room of two nurseries (this minor
collection's and that of the collection that may have to run before the
next one: need2 = twice 1.15 times the nursery, plus a page per class
once, since the second collection fills the pages the first started), in
both modes:
- cheap: the pages in use (every page not free, no credit for free
  slots), measured after each full collection or cycle end, plus 1.15
  times the words promoted since, plus need2; if that fits, there is
  room;
- otherwise exact: a scan of the page records for the pages free now,
  which must hold need2 (free pages serve every class).
Incremental, low: the cycle in progress is finished, and if still low a
whole collection runs, also right after the cycle ended (at most one per
minor collection).  When the check last passed the free pages held need2
and a minor collection uses at most half of it, so that collection's own
minor collection finds room.  (With the class margin counted twice,
`mark_scanned_writes`, a 1 M-word heap of 255 pages against a 64-page
nursery, finished a cycle mid-mark and failed its own check that marking
ends in slices.)  Both runs then pass at every slice size;
livemap at 25 M words with tiny slices needs about 150 whole collections
(it runs close to the heap's capacity: after a cycle, class 4 holds about
12.7 M free words spread over its partly used pages, and a pool page
returns to the free pages only when it is empty; a size-class heap that
cannot grow and has no compaction pays for that), but completes.

**Per-phase counters.**  `VERGC_MAJOR_STATS=1` now prints `minor_idle`,
`minor_mid_mark` and `minor_mid_sweep` (incremental).

**Tests** (VERGC_CHECK_NURSERY=1): `make test` and `make test-native`
(45 and 27 sections) in incremental under `VERGC_MINOR=pages` and
`compare`; pages stw and the first-fit default (35 and 17): all pass.
`incremental_sweep`'s own variants (64-word slices, a 32 K-word nursery,
an 8-entry mark stack) run minor collections mid-mark and mid-sweep in
pages mode.  Tiny-slice runs (`VERGC_SLICE_WORDS` 200, 2000, 20000) of
binarytrees 14 (33.5 M words), livemap (37.7 M words) and binarytrees 12
(4 M words, also under `compare`): all complete, with minor collections
while marking (198-1622 per run) and, at 2000 and 20000, while sweeping
(79-757); under `compare` every collection (342) agrees byte for byte, in
every phase.  (Forcing `VERGC_SLICE_WORDS=2000` on the whole suite makes
`incremental_sweep`'s 8-entry-stack variant fail its check that a sweep
slice ran, in first-fit mode too: marking never ends in such slices
before a finish; that configuration is not one of the suite's.)

**Measurements** (native, incremental, median of 3 interleaved runs,
load 2.03-2.49 at each start, every output equal to stock's; the room
check never fired in these runs):

| Program | wall s ff / pages | GC s ff / pages | minor pause mean us ff / pages | minor pause max us ff / pages | peak RSS MB ff / pages |
|---|---|---|---|---|---|
| bdd | 4.97 / 5.38 (1.08) | 1.40 / 1.65 (1.18) | 295 / 347 (1.18) | 4781 / 3558 | 28 / 32 (1.13) |
| minilight | 1.34 / 1.53 (1.15) | 0.48 / 0.63 (1.30) | 295 / 381 (1.29) | 2656 / 2592 | 13 / 16 (1.27) |
| bt16 | 11.72 / 11.47 (0.98) | 10.27 / 10.13 (0.99) | 917 / 935 (1.02) | 6451 / 14870 | 525 / 485 (0.92) |

The maximum pause is one event per run and varies widely between runs
(bt16 pages 14870, 3254, 23446 us; first-fit 21971, 6451, 5258), so its
ratio says little.  The pages minor collection's mean pause is 18-29%
above first-fit's on bdd and minilight (as its GC time is in stw,
§18.23), equal on bt16.

(2027-01-01: the room check and the sweep slice's charge described here were
replaced: §18.32.)

### 18.25 Where pages' extra GC time went, and the bridge fixes (2026-12-08)

After checkpoint 4, pages' GC time was 18-23% above first-fit's on bdd
and minilight (§18.23, §18.24).  This section finds where it went and
records the fixes, all in the bridge (`alloc_gen.c`); no F* module, no
TopMark or PR #66 module, changed.

**Cost of verification.**  Pages mode under `VERGC_MINOR=pages` against
`VERGC_MINOR=akhil` (akhil's minor collection on the same page allocator,
test only), native, 3 interleaved runs, load 1.5-2.5: pages' GC time is
0.79 / 0.81 / 0.93 of akhil's on bdd / minilight / bt16 in stw, and
0.74 / 0.76 / 0.89 in incremental.  Verification costs nothing measurable;
akhil's collection is slower mainly because it zeroes its 2 MB queue at
every collection.

**Breakdown.**  rdtsc timers in a copy of the generated
`GC_Gen_Impl_hooked.c` and the bridge (scratch builds only, since
removed), per minor collection, bdd stw, first-fit / pages:

| part | ff | pages |
|---|---|---|
| minor collection, mean | 326 us | 371 us |
| verified call | 172 us | 219 us |
| of it: TopMinor.zero_fwd (minor_run3) | - | 50.7 us |
| of it: count_young, calloc + fill_roots, copy back + free | - | 1.7 us |
| of it: promotion (promote_all) | 5.6 us | 4.5 us |
| of it: update_promoted_objects | 113 us | 110 us |
| of it: minor_heap_reset | 52 us | 51 us |
| bridge: forwarding-array memset | 53 us | 52 us |
| bridge: promoted_words scan | 90 us | 91 us |
| bridge: root scan | 8.4 us | 8.5 us |
| bridge: room check (pages_room_low) | - | 0.1 us |

Same number of minor and full collections in both modes; the room
trigger added no full collection and finished no cycle in any timed run.
Allocation is faster in pages (19 / 36 / 41 ns per call against first-fit's
21 / 45 / 44 on bdd / minilight / bt16), so is the sweep (bt16 1.0 s
against 1.5 s), and mark is the same code.  The whole gap was the second
zeroing of the forwarding array: the bridge's memset, then minor_run3's own
`zero_fwd` (about 50 us per minor collection, 0.23 s of bdd's run).

**Fix 1: one zeroing.**  `zero_fwd_for_call` skips the bridge's memset
when `VERGC_MINOR=pages`, before the minor collection, the cycle start
(start3) and the full collection (full_rt): those wrappers begin with
TopMinor.zero_fwd.  akhil's and compare's runs keep the memset.

**The barrier, side by side.**  The whole barrier (`vergc_modify` and
`vergc_initialize`, rdtsc, timer pairs removed), stw, 3 runs: bdd (22.6 M
writes) first-fit 51.7 ns per write, pages 54.7 ns (0.07 s over the run,
about 1% of it); minilight (0.1 M writes) 59.2 against 48.8 ns.  The
block lookup (`pages_block_of`) alone is below what the timer resolves.
A reciprocal per size class in place of its division (checked
exhaustively at start-up) gave 57.4 ns per write on bdd: it does not close
the gap, so it was not applied.  The rest of bdd's wall-time difference
between the modes varies in sign between campaigns and is not the barrier.

**Fix 3a: the promoted_words scan skips zero blocks.**  The scan tests 8
entries (a cache line) at once and looks inside a block only when one is
set; the sum is the same.  Timed alone (3 runs): 91 to 82 us per minor
collection on bdd, 139 to 114 us on bt16 (first-fit; pages alike),
81 us both on minilight.  The rest is reading the 2 MB array.

**Dropped: 3b.**  The minor collection's scan zeroed the entries it read,
so that the next collection could skip the memset (first-fit, akhil,
compare).  A check under `VERGC_CHECK_NURSERY` found a nonzero entry
where the array should have been all zero (first-fit stw,
`incremental_mark.native`, entry 260), so some path writes the forwarding
array outside the ones traced, or the scan misses an entry.  It was not
investigated further; 3b is reverted, the memset stays.

**Follow-ups** (not changed now):
- 3b and the unexplained nonzero entries above;
- PR #66: `update_promoted_objects` scans the whole forwarding array
  (about 110 us per minor collection on bdd) instead of the promoted
  objects in the queue;
- PR #66: `minor_heap_reset` zeroes the whole nursery at every
  collection (about 52 us), which its spec requires;
- the promoted words could come from the collection itself (the queue's
  length and the copies' headers) instead of the bridge's scan of the
  array, which needs the verified call to return them;
- pages' start-up RSS (page records, about heap/8, §18.23).
Together these nursery-sized costs are most of a minor collection's time
in both modes (about 300 of bdd's 326 us).

**Tests** (VERGC_CHECK_NURSERY=1) after fix 1, after 3a, and on the final
state (fix 1 and 3a): `make test` and `make test-native` in pages mode, stw
and incremental, under `VERGC_MINOR=pages` and `compare`, and the
first-fit default: all pass.

**Measurements** (final state, native, median of 3 interleaved runs, on
AC power, load 1.9-2.5 at each start, every output equal to stock's):

| Program | mode | wall s ff / pages | GC s ff / pages | minor pause mean us ff / pages | peak RSS MB ff / pages |
|---|---|---|---|---|---|
| bdd | stw | 5.66 / 5.40 (0.95) | 1.581 / 1.428 (0.90) | 333 / 301 | 28 / 32 |
| minilight | stw | 1.79 / 1.57 (0.87) | 0.540 / 0.565 (1.05) | 332 / 346 | 13 / 15 |
| bt16 | stw | 13.93 / 13.02 (0.93) | 12.151 / 11.333 (0.93) | 1216 / 1153 | 525 / 483 |
| bdd | incremental | 5.40 / 5.80 (1.07) | 1.550 / 1.561 (1.01) | 326 / 327 | 28 / 32 |
| minilight | incremental | 1.41 / 1.42 (1.01) | 0.511 / 0.501 (0.98) | 312 / 304 | 13 / 16 |
| bt16 | incremental | 14.37 / 13.51 (0.94) | 12.583 / 11.807 (0.94) | 1163 / 1100 | 525 / 485 |

Pages' GC time is now within 5% of first-fit's or below it.  These
campaigns are noisy at this load: two configurations running the same
GC code (pages with and without the barrier reciprocal) differed by up to
15% in GC time, so single ratios within about 15% are not significant;
the per-part timings above are the firmer evidence.  An earlier campaign
on battery (lid closed, a sleep mid-run) is not used.

### 18.26 Pages: the OCaml testsuite and the full benchmarks (checkpoint 5, 2026-12-09)

**OCaml testsuite.**  `VERGC_ALLOC=pages` (`VERGC_MINOR` unset, so pages),
as testsuite.yml: world.opt and ocamltest built under the mode
(`ci/build-verified-toolchain.sh`), then `ci/run-testsuite.sh` (`make
all`, TIMEOUT=300), stw then incremental, one at a time, under
`caffeinate -i`, on AC power.  Both modes: 2931 passed, 41 skipped of
3141; stw 55 failed and 3 errors, incremental 54 failed and 4 errors;
`testsuite_report.py`: 0 new failures in either mode, and 8 expected
failures now pass in both:
- the six that pass under first-fit too (§18.21's run of 2026-12-02:
  eintr.ml bytecode and native, output-complete-obj test.ml 1.1.1 and
  2.1.1, typing-modules merge_constraint.ml, unboxed-primitive-args
  test.ml);
- misc/weaklifetime2.ml, bytecode and native, which pass in pages mode
  only: under first-fit (ff and akhil) the native program stops on the
  bridge's check "internal error — unpromoted root" (after the check in
  incremental, after the full collection in stw; 3 of 3 runs each),
  while pages writes back the roots minor_rt returns and prints the
  reference output.  A first-fit follow-up, not investigated here.
First-fit's run had 2929 passed, 54 failed, 6 errors in both modes; pages
has the same failures less weaklifetime2's two.  The errors are the
three statmemprof timeouts (blocking_in_callback native,
moved_while_blocking bytecode and native, expected failures, in both
modes) and, in incremental, misc/ephetest.ml native ending with a
segmentation fault instead of wrong output (an expected failure:
ephemerons are not implemented); the test's binary segfaults the same
way under first-fit (ff and akhil) in incremental, 3 of 3, and exits 0
in stw under all three (in pages stw the suite fails it on its output).  The expected-failure lists are
unchanged.

**Benchmarks: method.**  The 16 programs of pgc-pages-rt's
`tools/pages-bench.py` (its sources, heaps and arguments; livegraph at
32 M words, as in §18.21), native, configurations stock, ff-stw, ff-inc,
pages-stw, pages-inc and pages with `VERGC_MINOR=akhil` (akhil-stw,
akhil-inc); 3 interleaved runs (order reversed on the middle run),
medians; each run started on AC power at a 1-minute load below a limit:
2.5 at first; the idle Mac's load then stayed above 2.5, so on
2026-12-09 at 05:50, after 128 of the 336 program runs (all of run 0 and
16 of run 1), the campaign was stopped and resumed with the limit at 3.5,
skipping the runs already recorded.  Wall time measured by the driver,
peak RSS the child's ru_maxrss, GC time and minor pauses from the
runtime's timers (`VERGC_MAJOR_STATS=1`; not available for stock),
start-up RSS from an empty program with the same heap and configuration.
Every output (markbench's timing line masked) is compared with stock's;
eight of the programs print nothing, so for them the check is an empty
output and exit code 0.

**Benchmarks: results (campaign c5, 3 runs).**  All 336 program runs
exited 0 with stock's output.  Load at start: min 1.68, median 2.34, max
3.45.  Medians:

| Program | stock wall s | ff-stw | pages-stw | akhil-stw | ff-inc | pages-inc | akhil-inc |
|---|---|---|---|---|---|---|---|
| hamming | 0.12 | 0.19 | 0.18 | 0.19 | 0.20 | 0.22 | 0.23 |
| bt16 | 8.80 | 11.51 | 10.23 | 11.61 | 12.21 | 11.40 | 12.78 |
| bt18 | 44.25 | 55.13 | 48.94 | 56.32 | 60.30 | 57.68 | 61.07 |
| livemap | 3.53 | 15.90 | 4.53 | 4.58 | 20.22 | 4.92 | 4.99 |
| livegraph | 2.45 | 2.40 | 2.70 | 2.62 | 4.59 | 5.62 | 5.63 |
| markbench | 4.18 | 15.86 | 17.00 | 17.05 | 17.23 | 20.95 | 21.58 |
| minilight | 0.87 | 1.64 | 1.45 | 1.77 | 1.44 | 1.46 | 1.80 |
| bdd | 3.32 | 6.28 | 5.77 | 6.51 | 5.80 | 5.75 | 6.55 |
| fft | 2.47 | 4.18 | 4.35 | 4.58 | 4.58 | 4.96 | 5.09 |
| kb | 2.33 | 3.62 | 3.32 | 3.64 | 3.19 | 3.28 | 3.56 |
| kb_no_exc | 1.37 | 1.90 | 1.76 | 1.84 | 1.78 | 1.77 | 1.97 |
| game_of_life | 1.89 | 1.98 | 1.86 | 1.94 | 1.90 | 1.93 | 1.93 |
| sequence_cps | 1.00 | 3.13 | 3.39 | 4.46 | 2.85 | 3.40 | 4.20 |
| alloc | 0.48 | 1.52 | 1.29 | 1.74 | 1.32 | 1.32 | 1.76 |
| durand-kerner-aberth | 0.35 | 0.86 | 0.82 | 1.03 | 0.74 | 0.77 | 0.93 |
| stress | 0.31 | 0.61 | 1.01 | 1.12 | 0.56 | 1.09 | 1.24 |

| Program | GC s ff / pages / akhil, stw | GC s ff / pages / akhil, inc | minor mean µs ff / pages / akhil, stw | minor mean µs, inc | peak RSS MB stock / ff / pages | start-up RSS MB ff / pages |
|---|---|---|---|---|---|---|
| hamming | 0.136 / 0.131 / 0.147 | 0.166 / 0.176 / 0.187 | 2386 / 2512 / 2994 | 2478 / 2617 / 2975 | 32 / 46 / 55 | 2.9 / 20.9 |
| bt16 | 10.18 / 9.06 / 10.43 | 10.72 / 10.01 / 11.35 | 977 / 890 / 1065 | 950 / 907 / 1084 | 523 / 525 / 483 | 8.9 / 74.9 |
| bt18 | 49.30 / 43.71 / 50.74 | 52.99 / 50.77 / 54.06 | 1029 / 927 / 1123 | 1082 / 1074 / 1182 | 2253 / 4165 / 2123 | 64.9 / 578.9 |
| livemap | 14.22 / 2.64 / 2.79 | 18.42 / 2.95 / 3.03 | 19990 / 1984 / 2207 | 25389 / 2050 / 2211 | 191 / 200 / 172 | 2.9 / 28.9 |
| livegraph | 1.003 / 1.041 / 0.950 | 3.120 / 3.840 / 3.802 | 2863 / 3572 / 2920 | 2849 / 4164 / 3652 | 152 / 199 / 167 | 4.9 / 38.9 |
| markbench | 15.67 / 16.34 / 16.44 | 17.42 / 21.21 / 21.83 | 3364 / 3759 / 3861 | 3736 / 3730 / 4253 | 799 / 835 / 1143 | 32.9 / 439.9 |
| minilight | 0.516 / 0.516 / 0.787 | 0.520 / 0.522 / 0.795 | 316 / 316 / 485 | 318 / 317 / 487 | 9 / 13 / 15 | 1.4 / 7.4 |
| bdd | 1.866 / 1.567 / 2.212 | 1.646 / 1.565 / 2.248 | 393 / 330 / 468 | 346 / 329 / 475 | 19 / 28 / 32 | 1.9 / 12.9 |
| fft | 2.503 / 2.147 / 2.314 | 3.053 / 2.746 / 2.857 | 1830 / 1655 / 1789 | 1872 / 1619 / 1729 | 172 / 912 / 263 | 8.9 / 121.9 |
| kb | 1.156 / 1.138 / 1.438 | 1.050 / 1.113 / 1.365 | 591 / 556 / 724 | 532 / 556 / 706 | 8 / 38 / 13 | 1.4 / 7.4 |
| kb_no_exc | 0.653 / 0.699 / 0.808 | 0.680 / 0.694 / 0.844 | 809 / 839 / 996 | 842 / 830 / 1044 | 9 / 38 / 13 | 1.4 / 7.4 |
| game_of_life | 0.003 / 0.003 / 0.003 | 0.000 / 0.000 / 0.000 | – | 58 / 158 / 195 | 17 / 18 / 32 | 1.9 / 12.9 |
| sequence_cps | 1.575 / 1.777 / 2.714 | 1.586 / 1.694 / 2.456 | 274 / 278 / 430 | 276 / 293 / 426 | 3 / 7 / 10 | 1.4 / 7.4 |
| alloc | 0.841 / 0.808 / 1.255 | 0.835 / 0.831 / 1.274 | 276 / 265 / 411 | 274 / 272 / 418 | 3 / 5 / 10 | 1.4 / 7.4 |
| durand-kerner-aberth | 0.361 / 0.442 / 0.643 | 0.374 / 0.381 / 0.550 | 296 / 311 / 461 | 307 / 312 / 452 | 3 / 11 / 11 | 1.4 / 7.4 |
| stress | 0.156 / 0.159 / 0.246 | 0.156 / 0.168 / 0.256 | 310 / 323 / 504 | 314 / 339 / 526 | 7 / 11 / 15 | 1.4 / 7.4 |

(pages' peak RSS is 0.83–1.00 of akhil's, and their start-up RSS is the
same; inc peak RSS is the stw one ±7%, except livegraph pages 149 MB
against 167.)

**Pages against akhil-on-pages (the 5% rule: same allocator, verified
minor collection against akhil's unverified one).**  Pages' wall time is
0.74–1.03 of akhil's in every program and mode, its GC time 0.64–1.05,
except **livegraph**: GC time 1.10 (stw; inc 1.01) and minor mean 1.22
(stw) and 1.14 (inc), confirmed in the 7-run rerun (GC 1.10 / 1.00,
minor mean 1.20 / 1.17).  So the rule holds everywhere except
livegraph's minor collection, where the verified minor is 14–22% slower
per collection than akhil's; elsewhere the verified minor is 3–36%
faster (minor mean 0.64–0.97).  Not investigated (follow-up).

**Pages against first-fit.**  Wall time:
- pages faster: bt16 0.89 / 0.93 (stw / inc), bt18 0.89 / 0.96, livemap
  0.28 / 0.24 (first-fit's minor pauses there reach 437–614 ms; pages'
  5 ms), minilight 0.88 / 1.02, bdd 0.92 / 0.99, kb 0.92 / 1.03, alloc
  0.85 / 1.00, hamming stw 0.93, game_of_life 0.94 / 1.02;
- pages slower: **stress 1.66 / 1.95**, livegraph 1.13 / 1.22, markbench
  1.07 / 1.22 (GC time 1.04 / 1.22), sequence_cps 1.08 / 1.19, hamming
  inc 1.11, fft 1.04 / 1.08.
stress's difference is outside the GC timers (GC time 1.02 / 1.08, 0.16 s
in all three): it comes with the retained writes (`stress 100000 100`
does 25.0 M barrier writes; with 0% retained, ff and pages both take
0.38–0.39 s).  A scratch build with the barrier timed (§18.25's)
measured 16.4–17.5 ns a write in pages against 10.1–14.6 in ff (stw, 3
runs): about 0.1 s of the 0.45 s difference; the per-size-class
reciprocal (§18.25, not applied) did not help (1.18–1.54 s against
1.16–1.23).  akhil-on-pages is as slow (1.12 / 1.24 s), so this is the
pages allocator or barrier path, not verification.  The rest is not
located (follow-up).

Peak RSS: pages is much smaller where first-fit fragments (bt18 0.51,
fft 0.29, kb 0.35, kb_no_exc 0.35, livegraph 0.75–0.84) and larger on
small heaps and markbench (1.13–1.77; markbench 1.37).  Start-up RSS is
5–14× first-fit's (7.4 MB against 1.4 MB at the smallest heap, 579 MB
against 65 MB for bt18, 440 against 33 for markbench): pages touches its
initial heap's pages and page table at start-up, first-fit does not.
Follow-up.

**Both against stock** (wall / peak RSS, ratio of medians; stock has no
GC timers):

| Program | ff-stw | pages-stw | akhil-stw | ff-inc | pages-inc | akhil-inc |
|---|---|---|---|---|---|---|
| hamming | 1.67 / 1.42 | 1.55 / 1.71 | 1.67 / 1.75 | 1.76 / 1.42 | 1.95 / 1.72 | 2.04 / 1.76 |
| bt16 | 1.31 / 1.01 | 1.16 / 0.92 | 1.32 / 0.93 | 1.39 / 1.01 | 1.30 / 0.93 | 1.45 / 0.93 |
| bt18 | 1.25 / 1.85 | 1.11 / 0.94 | 1.27 / 0.94 | 1.36 / 1.85 | 1.30 / 1.01 | 1.38 / 1.01 |
| livemap | 4.50 / 1.04 | 1.28 / 0.90 | 1.30 / 0.91 | 5.73 / 1.04 | 1.39 / 0.95 | 1.41 / 0.96 |
| livegraph | 0.98 / 1.32 | 1.10 / 1.10 | 1.07 / 1.11 | 1.87 / 1.31 | 2.29 / 0.98 | 2.30 / 1.00 |
| markbench | 3.79 / 1.05 | 4.07 / 1.43 | 4.08 / 1.43 | 4.12 / 1.05 | 5.01 / 1.43 | 5.16 / 1.43 |
| minilight | 1.88 / 1.36 | 1.66 / 1.63 | 2.03 / 1.82 | 1.65 / 1.35 | 1.68 / 1.71 | 2.06 / 1.90 |
| bdd | 1.89 / 1.50 | 1.74 / 1.72 | 1.96 / 1.78 | 1.75 / 1.50 | 1.73 / 1.70 | 1.97 / 1.75 |
| fft | 1.69 / 5.30 | 1.76 / 1.53 | 1.86 / 1.54 | 1.85 / 5.30 | 2.01 / 1.60 | 2.06 / 1.62 |
| kb | 1.55 / 4.99 | 1.42 / 1.76 | 1.56 / 1.99 | 1.37 / 4.96 | 1.41 / 1.83 | 1.52 / 2.07 |
| kb_no_exc | 1.39 / 4.46 | 1.29 / 1.57 | 1.35 / 1.80 | 1.30 / 4.43 | 1.30 / 1.73 | 1.44 / 1.95 |
| game_of_life | 1.05 / 1.05 | 0.98 / 1.85 | 1.03 / 1.85 | 1.00 / 1.04 | 1.02 / 1.85 | 1.02 / 1.84 |
| sequence_cps | 3.13 / 2.41 | 3.38 / 3.32 | 4.46 / 3.95 | 2.85 / 2.38 | 3.40 / 3.41 | 4.20 / 4.06 |
| alloc | 3.18 / 1.92 | 2.69 / 3.38 | 3.63 / 4.07 | 2.75 / 1.92 | 2.75 / 3.38 | 3.68 / 4.08 |
| durand-kerner-aberth | 2.46 / 3.54 | 2.35 / 3.26 | 2.94 / 3.82 | 2.12 / 3.50 | 2.19 / 3.32 | 2.67 / 3.90 |
| stress | 1.99 / 1.60 | 3.32 / 2.14 | 3.67 / 2.31 | 1.83 / 1.60 | 3.57 / 2.16 | 4.05 / 2.34 |

Both verified collectors take 0.98–5.7× stock's wall time (markbench,
sequence_cps, alloc and stress the worst, as in earlier campaigns); pages
removes first-fit's livemap (4.5–5.7× → 1.3–1.4×) and fft/kb RSS
(4.5–5.3× → 1.5–1.8×) outliers.

**Worst minor pause: the 7-run rerun (campaign c5w).**  The 3-run
campaign flagged 18 (program, mode, other) cases where pages' median
worst pause exceeded first-fit's or akhil's by more than 5%.  The 12
programs concerned were rerun in all six verified configurations, 7
interleaved runs (504 program runs, all exit 0 with stock's output;
load median 2.51, max 3.50, so the absolute times run 5–20% above c5's).
Median worst minor pause, µs:

| Program | ff-stw | pages-stw | akhil-stw | ff-inc | pages-inc | akhil-inc |
|---|---|---|---|---|---|---|
| hamming | 3967 | 5087 | 5096 | 4496 | 4200 | 5752 |
| bt18 | 7600 | 9204 | 10229 | 9767 | 10910 | 10634 |
| livemap | 517804 | 5729 | 4766 | 681519 | 5370 | 7232 |
| livegraph | 5941 | 7454 | 7701 | 5607 | 8462 | 7268 |
| markbench | 6642 | 6735 | 7153 | 6548 | 7940 | 8904 |
| bdd | 5044 | 4771 | 5421 | 4937 | 4231 | 4377 |
| fft | 5006 | 5415 | 7713 | 6246 | 6098 | 7704 |
| kb | 2268 | 2498 | 3551 | 2796 | 2015 | 3782 |
| game_of_life | – | – | – | 54 | 169 | 195 |
| sequence_cps | 1546 | 1795 | 2813 | 2194 | 1858 | 3671 |
| durand-kerner-aberth | 1617 | 1968 | 3047 | 1665 | 1801 | 2898 |
| stress | 4963 | 4588 | 5916 | 4663 | 4791 | 5737 |

- Against akhil, 1 of 6 c5 flags holds: livemap stw (1.12 → 1.20); new
  in c5w: livegraph inc (1.03 → 1.16, with its minor mean, above); bt18 inc
  (2.60 → 1.03), markbench inc (2.03 → 0.89), livemap inc (1.42 → 0.74),
  bdd stw and stress inc do not reproduce.
- Against first-fit, held in both campaigns: hamming stw (1.23 / 1.28),
  durand-kerner-aberth stw (1.10 / 1.22) and inc (1.19 / 1.08), fft stw
  (1.71 / 1.08), bt18 inc (1.25 / 1.12), livegraph inc (1.83 / 1.51),
  markbench inc (2.83 / 1.21), game_of_life inc (58 → 158 µs / 54 → 169:
  a handful of minor collections; pages' fixed per-minor costs, §18.25);
  not reproduced: kb, sequence_cps and stress inc; new in c5w: bt18,
  livegraph, kb and sequence_cps stw (1.10–1.25).
- In absolute terms pages' worst minor pause is at most 11 ms in every
  program (c5w), against first-fit's 518–682 ms on livemap.  The flags
  that hold are 1–4 ms, of the size of the fixed per-minor costs of
  §18.25 (forwarding array, promoted-words scan, PR #66's
  update_promoted_objects and minor_heap_reset) plus scheduling noise of
  a single sample; the worst pause is one sample per run, and flags move
  between campaigns (8 of 18 did not reproduce, 5 new appeared).

**Follow-ups.**
1. livegraph: the verified minor collection is 14–22% slower per
   collection than akhil's on the same allocator (the one breach of the
   5% rule), and 25–46% slower than first-fit's.
2. stress: pages (and akhil-on-pages) 1.7–1.9× first-fit's wall time with
   equal GC time; the barrier explains about a quarter.
3. Pages' start-up RSS (5–14× first-fit's).
4. weaklifetime2 under first-fit ("unpromoted root"), above.
5. §18.25's: PR #66's update_promoted_objects and minor_heap_reset, 3b's
   nonzero forwarding entries.

The scripts: `bench16.py` (campaign, `--resume`, `table`, `ratios`) and
the testsuite driver are in the session scratchpad, not the repository;
no source file changed in checkpoint 5.

### 18.27 Three follow-ups of checkpoint 5 measured (2026-12-10)

Measured only; no repository file changed except this section.  Scratch
builds (session scratchpad `perf2/`): the generated C and the bridge
copied, with rdtsc timers around each part (`diag2_patch.py`,
`bridge2_patch.py`), with the barrier run twice (`var_patch.py`), or
with memory probes (`mem_patch.py`).  Timers are subtracted for their
own cost; cycles are TSC cycles at 1.9968 GHz.  Instruction and cycle
counts come from `/usr/bin/time -l`.  Runs were interleaved, on AC power,
under `caffeinate -i`, at a 1-minute load below 3.5.

**1. livegraph: the verified minor collection against akhil's.**
Medians of 5 runs; µs per minor collection (each part's total divided
by the 145–147 minor collections, including those of full collections).

| part | pages-stw | akhil-stw | pages-inc | akhil-inc | ff-stw |
|---|---|---|---|---|---|
| whole collection (bridge) | 3747 | 3211 | 4325 | 3759 | 3079 |
| bridge: root gathering | 12.8 | 12.9 | 14.2 | 14.0 | 337 |
| bridge: fwd-array memset | 0 | 77 | 0 | 79 | 76 |
| bridge: remembered set → roots | – | 355 | – | 364 | – |
| TopMinor.zero_fwd | 82 | – | 82 | – | – |
| **TopMinor.count_young** | **608** | – | **630** | – | – |
| **calloc + TopMinor.fill_roots** | **410** | – | **436** | – | – |
| promotion (Cheney) | 1351 | 1474 | 1576 | 1710 | 1477 |
| of which akhil's queue fill | – | 80 | – | 79 | – |
| update_promoted_objects | 341 | 339 | 546 | 555 | 276 |
| rewrite_heap_slots | 456 | 478 | 471 | 481 | 463 |
| root rewrite loop | 102 | 106 | 109 | 110 | 108 |
| minor_heap_reset | 73 | 75 | 73 | 76 | 63 |
| minor_rt copy back + free | 10 | – | 10 | – | – |
| bridge: write-back | 0.01 | 2.5 | 0.01 | 2.5 | – |
| bridge: promoted_words | 253 | 258 | 383 | 385 | 204 |

Counts per minor collection (one counting run per configuration):
40,500–40,800 remembered-set entries; 779 roots, 1 of them young; 155,000
promoted words in 40,500–40,800 blocks.  Each remembered slot holds a
different young block.

- The gap (stw +536 µs, inc +566 µs) is in the remembered-set passes.
  Pages reads the table twice before the collection:
  `TopMinor.count_young` (608 µs, 15 ns an entry), then
  `TopMinor.fill_roots` into a calloc'd array (410 µs, 10 ns an entry).
  akhil's bridge reads it once (355 µs, 8.8 ns an entry).  Difference
  +663 µs.
- Pages is faster elsewhere: promotion −123 µs (akhil fills its whole
  queue first: 80 µs), the rest −26 µs.  Sum +524 µs, of the measured
  +536.
- Both passes are verified code: `GC.Impl.Pages.TopMinor` (count_young,
  fill_roots), called by `GC.Impl.Pages.TopMark.minor_run3` (a PR #66
  module).  The bridge and the adapter (minor_rt, its copy back, the
  young-root selection, the write-back) cost about 11 µs.
- Why the first pass costs 15 ns an entry and akhil's 8.8 ns: unknown.
  Both read each slot in the major heap.
- Against first-fit, the same passes: first-fit gathers the table as
  roots in the bridge (337 µs).
- Estimate, not measured: one pass, like akhil's, would bring pages to
  about 3,080 µs (stw), below akhil's 3,211.

Options (all need approval: verified code, TopMark is PR #66):
1. One pass in `minor_run3`: allocate `k0 + tn` (tn bounds the young
   entries) and let `fill_roots` return the count.  Removes
   `count_young`.  Changes TopMinor and TopMark's minor_run3 and their
   proofs.
2. Leave the table's young values to the collection: promote straight
   from the slots, as `rewrite_heap_slots` already reads them.  Larger
   change to Pages.Minor and its spec link.

**2. stress: 1.7–1.9× first-fit's wall time with the same GC time.**
`stress 100000 100` makes 25,021,414 barrier writes (into the `retain_list`
reference, a major block); `stress 100000 0` makes none.  Medians of 5
runs (3 for inc):

| | ff-stw | pages-stw | akhil-stw | ff-inc | pages-inc | akhil-inc |
|---|---|---|---|---|---|---|
| wall s, retain 100 | 0.68 | 1.19 | 1.26 | 0.62 | 1.17 | 1.21 |
| user s | 0.64 | 1.14 | 1.20 | 0.60 | 1.13 | 1.18 |
| sys s | 0.01 | 0.01 | 0.01 | 0.00 | 0.01 | 0.01 |
| instructions, G | 6.41 | 8.51 | 8.53 | 6.45 | 8.90 | 8.93 |
| cycles, G | 2.14 | 3.81 | 3.99 | 2.01 | 3.75 | 3.92 |
| max RSS MB | 11.0 | 14.8 | 16.0 | 11.0 | 14.9 | 16.1 |
| page reclaims | 3135 | 4101 | 4404 | 3133 | 4138 | 4433 |
| page faults (I/O) | 0 | 0 | 0 | 0 | 0 | 0 |
| wall s, retain 0 | 0.39 | 0.39 | 0.41 | | | |
| instructions, G, retain 0 | 3.42 | 3.42 | 3.44 | | | |

- Memory is not the gap: about 1,000 more page reclaims (4 MB) and no
  page faults; sys time is the same.
- The gap is user-mode work with the barrier: +2.10 G instructions and
  +1.67 G cycles in stw, 84 instructions and 67 cycles a write (65 in the
  barrier runs' own plain pair, below).  With no
  barrier writes (retain 0) pages and ff are equal.
- The barrier, measured by running it a second time per write (warm, so
  a lower bound; 3 runs each):

  | per write | instructions | cycles | ns |
  |---|---|---|---|
  | ff: modify_field again | +8 | +1.9 | +0.4 |
  | pages: pages_block_of + write3 again | +107 | +57 | +19 |
  | of which pages_block_of (a divide) | +23 | +8.6 | +3.0 |
  | of which passing the 160-byte state by value (`rep movsq`, 20 words) to an empty function | +16 | +40 | +14 |

  So write3's by-value state record costs about 40 cycles a write, the
  block lookup about 9, write3's body about 8.  The barrier difference
  (≈55 cycles a write) is 83–85% of the measured 65–67.  The other
  10–12 cycles a write (15–17%) are not located; the warm second pass may
  understate the first.
- §18.26's "the barrier explains about 0.1 s" understated it: an rdtsc
  pair around the whole call measured 16–17.5 against 10–14.6 ns a
  write.  The difference counts above put it at ≈0.4 s of the ≈0.5 s.
- Allocation is not the gap.  Timed per call (the per-allocation build,
  3 runs): about 200,000 major allocations (promotions), pages alloc_ph
  13–14 ns, ff 14 ns, about 3 ms in all; akhil's hook (alloc_rt) 30–35
  ns.  No direct major allocation (alloc3) in either percent.
- akhil-on-pages pays the same barrier, so this is the pages barrier
  path, not the verified minor collection.

Options:
1. Pass the state record by reference to write3 (pointer to `pcs`), or
   give write3 only the fields it uses (heap, pr, tb, tcap, tn, stk, ovr).
   Removes the 40-cycle copy.  Changes TopMark.write3's signature and
   its callers' proofs: **approval needed** (TopMark, PR #66).
2. Bridge-only, no approval: keep `pages_pcs()` from rewriting the nursery
   record on every write (it copies `gc_gen_heap.minor` into `vergc_pc`
   each call).  Saves 3 stores, not the copy: small; not measured.
3. The divide in pages_block_of (bridge, trusted glue): a reciprocal per
   size class.  §18.25 tried it: no gain on bdd; on stress 1.18–1.54 s
   against 1.16–1.23 s.  Not worth it.

**3. Pages start-up memory.**  Memory probes (mach `task_info`,
resident and footprint) after each start-up step; empty program;
`MIN_EXPANSION_WORDSIZE` as in the benchmarks.

| step | ff, bt18 heap (4 GiB) | pages, bt18 heap | pages, 32 MiB heap (stress) | pages, 256 MiB (livegraph) |
|---|---|---|---|---|
| before | 0.8 | 0.8 | 0.8 | 0.8 |
| heap, mark stack, nursery, fwd array, queue calloc | +0 | +0 | +0 | +0 |
| caml_page_table_add (OCaml's page table) | +64.0 | +64.0 | +0.5 | +4.0 |
| page state calloc (tpm, tw, table, run heads) | – | +0 | +0 | +0 |
| init3: layout step `init` (one header per page) | – | **+512.0** | **+4.0** | **+32.0** |
| init3: minor_heap_reset (nursery) | – | +2.0 | +2.0 | +2.0 |
| at exit (MB resident) | 64.9 | 578.9 | 7.4 | 38.9 |

- `zero_heap` is already skipped (trusted start-up, §18.22): the heap is
  calloc'd and stays untouched until used.
- `GC.Impl.Pages.Init.init` writes a header word at the start of every
  32 KB page.  Each write makes one 4 KB OS page resident: heap/8.  That
  is the whole difference except the nursery's 2 MB.
- The nursery's 2 MB: first-fit touches it at its first allocations, so
  this is not extra over a run.
- The forwarding array and queue are touched at the first minor
  collection, in both modes.
- OCaml's page table (64 MB at 4 GiB) is the same in both modes.

Options:
1. Lay pages out lazily: write a page's header when the allocator first
   takes the page, not at start-up.  Start-up then touches nothing per
   page.  Changes Pages.Init, the page invariant (every page has a
   header), and the allocator's page-taking and sweep proofs: **approval
   needed** (verified code).
2. Keep page headers in the page records (`tpm`) instead of the heap.
   Removes the per-page heap word for good.  A change of the page layout
   in the spec: **approval needed**, the largest change.
3. Larger pages (256 KB): headers touch heap/64 (64 MB at 4 GiB).  A
   verified parameter (`page_wsize`); also changes size-class waste,
   sweep units and pause sizes: **approval needed**.
4. Lay out only the part of the heap in use, and extend the layout as
   the heap grows.  Heap growth is not modelled: **approval needed**.
5. No code change: reserve a heap closer to what the program uses.
   Start-up is heap/8 of the reservation (bt18 reserves 4 GiB and peaks
   at 2.1 GB in pages).  Pages mode cannot grow the heap, so the
   reservation must still cover the peak.

Unknown: why count_young's pass costs 15 ns an entry against 8.8 ns for
akhil's single pass; the last ≈15% of stress's gap; whether option 1 of
part 1 gives the estimated 3,080 µs.

### 18.28 Fixes 1 and 2 of §18.27: one remembered-set pass, the state by reference (2026-12-10)

Approved by the user for this branch only: changes to
`GC.Impl.Pages.TopMinor` and `GC.Impl.Pages.TopMark`.  pgc-plug and
PR #66 are unchanged.  Start-up memory (fix 3) is unchanged.

**What changed.**

- `TopMinor.fill_roots_n` (new): one pass over the table.  It writes the
  program's young roots `yv`, then the table's young words, into an array
  with room for the young roots and the whole table (`k0 + n` words), and
  returns how many it wrote.  Contract: given `tbl_addrs g tv n`,
  `|yv| = k0` and `k0 + n <= |ra|`, it returns `len = k0 + |ypre_tbl g tv n|`,
  and the array's first `len` words are `yv ++ ypre_tbl g tv n`.
- `TopMinor.copy_prefix`, `fill_copy`, `gather_roots` (new).
  `gather_roots` fills into the queue `q` when `k0 + n` fits in it (the
  collection uses the queue only later), else into a scratch vector it
  frees.  It then copies the roots into a vector of exactly their length.
  Contract: the vector holds `yv ++ ypre_tbl g tv n` and is full; the
  count is in an out-cell; `q` keeps its length.  Livegraph's table
  (≈40,500 entries) fits in the queue (262,144 words).
- `TopMinor.count_young` and `fill_roots` are unchanged.  First-fit's
  `GC.Impl.FFGen` still uses them, and it is not ours to change here.
  They are no longer extracted: no extracted function calls them.
- `TopMark.minor_run3`: contract unchanged.  The body calls
  `gather_roots` instead of `count_young`, `calloc`, `fill_roots`.
- `TopMark.write3r` (new): `write3` with the state record behind a
  reference.  Contract: `write3`'s, plus `R.pts_to cp #q c` in and out;
  the code reads `c` from `cp`.  Why: the record is 160 bytes, and C
  passes a struct that large by copying it onto the stack on every call.
- `TopMark.write3`: contract unchanged.  The body puts `c` in a local
  cell and calls `write3r`.  The examples still call `write3`.
- `TopMinor.field_addr` (new, `inline_for_extraction`, `Pure`): the
  address `o + 8 * vk` with its overflow checks proved in a small
  context.  `alloc2` and `alloc3` use it; their contracts are unchanged.
  Why: those two checks in `alloc2` used 64–86% of their rlimit (seed
  dependent), and in `alloc3` 76%, above the 75% rule.  Now 20% and 48%.
  The extracted C of `alloc2` and `alloc3` is the same.
- `crep2`, `crep3`, `end_ok`, `pages_end` and every other contract are
  unchanged.
- Bridge (`alloc_gen.c`, trusted glue): the barrier calls
  `write3r(pages_pcp(), ...)`; `pages_pcp()` stores the nursery record
  in `vergc_pc`, as `pages_pcs()` does, and returns its address.

**Verification.** No admits or assumes; rlimits 20 and 40.  No-retry
checks (`--z3refresh`, as the Makefile's impl flags) with query stats:
TopMinor and TopMark at seeds 0, 1, 2; their dependents at seed 0
(FFGen, CodeExample, TopRt, CodePagesExample, TopRtExample, CodeEnd,
Gen.Impl.Extract).  All pass.  Largest share of a query's rlimit:
TopMinor 24% (`yalloc2`/`alloc2`), TopMark 48% (`alloc3`); new
functions below 20%.  Extracted and snapshot updated: only the functions
above changed in `GC_Gen_Impl.{c,h}`.  The runtime rebuilt.  The local
suites (`tests/`: pages stw and incremental, compare, ff; bytecode and
native, `VERGC_CHECK_NURSERY=1`) pass.

**Measurements.** Scratch builds outside the repository (session
scratchpad `perf2/`, `ck7/`): "before" is the code of cc5cc3f7 (the
§18.27 builds and the checkpoint-5 binaries), "after" this change.
Before and after interleaved, 5 runs each, on AC power, under
`caffeinate -i`, at a 1-minute load below 3.5, nothing else running.

*livegraph, per part* (µs per minor collection, medians; timed builds
as in §18.27):

| part | pages-stw before | after | akhil-stw | pages-inc before | after | akhil-inc |
|---|---|---|---|---|---|---|
| whole collection (bridge) | 3877 | **3113** | 3210 | 4568 | **3831** | 3848 |
| count_young | 635 | – | – | 646 | – | – |
| calloc + fill_roots | 431 | – | – | 444 | – | – |
| gather_roots (one pass + copy) | – | **476** | – | – | **514** | – |
| akhil: bridge table → roots | – | – | 364 | – | – | 359 |
| zero_fwd | 87 | 81 | – | 85 | 87 | – |
| promotion | 1377 | 1268 | 1480 | 1596 | 1537 | 1740 |
| update_promoted_objects | 349 | 333 | 336 | 601 | 572 | 562 |
| rewrite_heap_slots | 471 | 472 | 477 | 499 | 507 | 502 |
| minor_heap_reset | 79 | 76 | 75 | 76 | 77 | 74 |

(akhil columns: the after build; akhil's code is unchanged.)  Counts
per collection, the same before and after: 40,543 (stw) and 40,797 (inc)
table entries, 779 roots (1 young), 155,268 / 156,587 promoted words.

- The table passes went from 1066 to 476 µs (stw) and 1090 to 514 µs
  (inc): 11.7 and 12.6 ns an entry, against akhil's 8.8–9.0 ns.
- Promotion also dropped, by 109 and 59 µs.  Cause not measured; the queue
  is warm after serving as scratch space, but that is a guess.
- The whole collection is now 3% below akhil's (stw) and equal (inc) in
  these timed builds.

*Barrier* (stress 100000 100, stw, 25,021,414 writes; run-twice
differences as in §18.27, from `/usr/bin/time -l` counts):

| per write | instructions | cycles |
|---|---|---|
| pages barrier again, before | +107.0 | +55.9 |
| pages barrier again, after | +110.0 | +27.7 |
| ff modify_field again | +8.0 | +2.9 |
| pages − ff, whole run, before | +83.7 | +62.7 |
| pages − ff, whole run, after | +92.7 | +26.2 |

- The change saves 36.5 cycles a write and adds 9 instructions a write
  (`write3r` loads the fields through the pointer).
- After: the barrier's difference to ff (24.8 cycles) is 95% of the
  remaining gap (26.2).  It is the block lookup's divide (§18.27: ≈9)
  and write3r's body; not split further.

*Benchmarks* (6 programs; medians of 5; "before" = pagesB):

| | ff-stw | pages-stw | akhil-stw | before | ff-inc | pages-inc | akhil-inc | before |
|---|---|---|---|---|---|---|---|---|
| **wall s** | | | | | | | | |
| livegraph | 2.36 | 2.49 | 2.45 | 2.73 | 4.49 | 5.17 | 5.13 | 5.52 |
| stress | 0.54 | 0.81 | 0.83 | 0.97 | 0.51 | 0.76 | 0.83 | 1.00 |
| bdd | 5.02 | 5.06 | 5.75 | 5.27 | 4.86 | 4.94 | 5.85 | 5.52 |
| minilight | 1.35 | 1.40 | 1.53 | 1.33 | 1.32 | 1.35 | 1.58 | 1.33 |
| bt16 | 10.53 | 9.96 | 11.20 | 9.89 | 11.55 | 11.01 | 12.36 | 10.92 |
| markbench | 14.87 | 15.56 | 15.43 | 16.01 | 15.62 | 18.86 | 19.08 | 19.02 |
| **GC s** | | | | | | | | |
| livegraph | 0.996 | 0.965 | 0.955 | 1.039 | 3.060 | 3.619 | 3.581 | 3.768 |
| stress | 0.148 | 0.146 | 0.230 | 0.143 | 0.141 | 0.155 | 0.226 | 0.145 |
| bdd | 1.411 | 1.402 | 2.062 | 1.374 | 1.353 | 1.388 | 2.105 | 1.464 |
| minilight | 0.478 | 0.490 | 0.666 | 0.469 | 0.462 | 0.471 | 0.684 | 0.459 |
| bt16 | 9.347 | 8.820 | 10.039 | 8.751 | 10.135 | 9.654 | 10.987 | 9.592 |
| markbench | 14.678 | 14.810 | 14.955 | 14.944 | 15.767 | 19.195 | 19.404 | 19.234 |
| **minor pause mean µs** | | | | | | | | |
| livegraph | 2894 | 3050 | 3024 | 3614 | 2908 | 3546 | 3483 | 4256 |
| stress | 300 | 295 | 471 | 290 | 284 | 314 | 463 | 293 |
| bdd | 297 | 295 | 436 | 289 | 284 | 291 | 444 | 307 |
| minilight | 293 | 300 | 410 | 287 | 282 | 286 | 418 | 278 |
| bt16 | 894 | 869 | 1026 | 859 | 893 | 876 | 1048 | 867 |
| markbench | 3231 | 3283 | 3558 | 3342 | 3326 | 3460 | 3677 | 3390 |
| **worst minor pause µs** | | | | | | | | |
| livegraph | 4985 | 4910 | 5553 | 5539 | 4350 | 5356 | 5602 | 9033 |
| stress | 4358 | 4331 | 5608 | 4450 | 4333 | 4479 | 5390 | 4403 |
| bdd | 4167 | 4384 | 4213 | 4323 | 4038 | 4056 | 3860 | 3930 |
| minilight | 2411 | 2048 | 3173 | 1971 | 2099 | 1917 | 2933 | 1984 |
| bt16 | 3894 | 6364 | 6522 | 5027 | 3770 | 4557 | 6616 | 5557 |
| markbench | 5204 | 5704 | 6674 | 8074 | 5394 | 6131 | 7418 | 5440 |

All 240 runs exited 0 with stock's output.  Load at start: median 2.28,
max 3.50.

- livegraph: the minor pause is now pages/akhil 1.01 (stw) and 1.02
  (inc); before 1.19 and 1.22.  The one breach of the 5% rule in
  §18.26 is gone.  GC time pages/akhil 1.01 in both modes.
- stress: wall pages/ff 1.50 (stw) and 1.49 (inc); before 1.80 and
  1.96.  GC time is equal.  The rest is the barrier (above).
- Mean minor pause pages/akhil ≤ 1.02 on all six, both modes; GC time
  pages/akhil ≤ 1.01.
- Worst pause: pages above akhil's by more than 5% in one case, bdd
  inc (4056 against 3860, 1.05).  Against ff: bt16 stw 1.63 and inc
  1.21, bdd stw 1.05, markbench 1.10 and 1.14, livegraph inc 1.23.  akhil is above ff
  there too.  §18.26 found such single-run maxima mostly not
  reproducible; not rerun here.
- markbench inc: pages 18.86 s against ff 15.62 s (GC 19.2 against
  15.8).  Pages before (19.02) and akhil (19.08) are the same: not
  caused by this change, and pages ≤ akhil.  Cause not investigated.
- minilight wall, pages after against before, is 1.40 against 1.33 (stw)
  with GC time 0.490 against 0.469.  Within the run-to-run spread of
  §18.25 (±15% at this load); not investigated.

*OCaml testsuite, pages mode* (VERGC_ALLOC=pages, after the change,
ci/run-testsuite.sh):

| mode | passed | failed | new failures | skipped | considered | time |
|---|---|---|---|---|---|---|
| stw | 2931 | 58 (all expected) | 0 | 41 | 3141 | 55 min |
| incremental | 2931 | 58 (all expected) | 0 | 41 | 3141 | 64 min |

- Both toolchain builds and both runs exited 0.
- The 8 expected failures that pass are the same 8 as in §18.26.
- The failure lists equal §18.26's line for line, in both modes.  That
  includes ephetest.ml native in incremental mode, a signal 11.  It
  is on ci/expected-failures.txt.

Unknown: why the one pass costs 11.7–12.6 ns an entry against akhil's
8.8–9.0; why promotion got faster after the change; the split of the
remaining 25 cycles a write between the block lookup and write3r's
body, after the change.

### 18.29 Weak references, ephemerons and finalisers: refused at creation (2026-12-10)

**Replaced at the merge of main (2026-12-24).**  main has its own refusal
(PR #45, commit e56328ed): `VERGC_UNSUPPORTED` in `caml_ephemeron_create`
and `generic_final_register`, in every mode, after the argument checks (an
invalid argument still raises `Invalid_argument`).  `sheera/runtime-select`
uses it; the macros and messages described below, and the
`vergc_no_weak`/`vergc_no_finalisers` functions of §18.31, are gone.  The
rest of this section is the record of 2026-12-10.

Cherry-picked from `sheera/verified-promotion-runtime` (commit 14bbb655),
where this is §18.22.  In this section "this branch" means that branch.
Pages had the same gap: `pages_minor` writes every young root back with
no check.

**Symptom.**  `tests/misc/weaklifetime2.ml`, native, built with
`ci/run-verified.sh`, stopped with "internal error — unpromoted root".
On this branch: 3 runs of each of ff and akhil, stw and incremental, 12 of
12 stopped.  In stw the check that fired was "after full collection"
(`rewrite_root_from_forwarding`); in incremental it was "after check"
(`write_back_rewritten_roots`).

**The root** (measured with a temporary env-gated print, now removed; all
four configurations alike).  Root 690 of 720, at collection 4 (stw, the
full collection) or 3 (incremental, a minor collection):
- its slot was a C local root (`CAMLparam`/`CAMLlocal`), found on
  `Caml_state->local_roots`;
- its value was a nursery address; the word before it was not a header
  (it read as a pointer), so it named no block;
- the same value was field 2 (the key) of three major ephemerons, the
  test's three weak arrays at one index;
- `ephe_ref_table` had 1497 entries: nothing empties it.

**Cause.**  Read in the code:
- `Weak.set` of a young value into a major weak array adds the field to
  `ephe_ref_table` (weak.c `do_set`, 206-212).
- Stock 4.14 fixes these fields at every minor collection (stock
  minor_gc.c): a key whose block was promoted is rewritten to the copy, and
  a dead key and its data become `caml_ephe_none` (379-398); young data of
  a live ephemeron is promoted (`caml_oldify_mopup`, 326-352); the table is
  emptied (425).
- The patched runtime keeps that code under `#if 0`
  (`runtime_gen.patch`), and `alloc_gen.c` has no ephemeron code.  So after
  a minor collection a key kept its old nursery address.
- `Weak.get` copies the key into the `CAMLlocal v` of `optionalize`
  (weak.c 326) and then calls `caml_alloc_small`, which can start the next
  minor collection.  That local root then held an address that was no
  longer a block, so no collection promoted it, and the write-back stopped.
  That the slot was this `v` is inferred: it was a local root holding a
  weak key, and `Weak.get` is the only call in the test that copies a key
  into a local root and allocates.
- The major side has the same gap (read; one case measured).  Ephemerons
  are `Abstract_tag` blocks (251, `no_scan_tag`; `GC.Impl.MarkBounded.fst`
  82-88), so the verified mark does not scan them.  It does not clear keys
  whose blocks it frees (stock's `Phase_clean`, major_gc.c 831, 856-870),
  and it does not keep an ephemeron's data alive (stock's `mark_ephe_aux`,
  498).  With the minor side patched in a trial (since removed), stw (ff
  and akhil) showed one local root inside a free major block at collection
  22: a weak key whose block had been swept.

**Why "fail early" did not hold.**  The trusted list (above) says
finalisers, weak references and ephemerons fail early, citing commit
e56328ed.  That commit added `VERGC_UNSUPPORTED` to `caml_ephemeron_create`
and `generic_final_register`.  It is only on the branch
`sheera/unsupported-weak-finalise-roots` (one commit on 5623c7f6); neither
this branch nor `origin/main` contains it.  On this branch the only
fail-early checks were PR #38's `VERGC_STOCK_GC_UNREACHABLE` (stock
collector entry points) and `Obj.truncate`.  So `Weak.create` and
`Weak.set` ran.

**Pages had the same hidden problem** (pgc-pinc `alloc_gen.c`, read
only).  It has no ephemeron code either.  `pages_minor` writes every young
root back with no check (`*py_locs[i] = py_vals[i]`), and the first-fit
write-backs are skipped under `alloc_pages`.  `GC.Impl.Pages.TopRt.minor_rt`
requires the young roots to be the model's young roots (`yv == LV.yroots
...`); a stale address breaks that trusted condition.  What pages wrote
into the slot is unknown (not built there).  The test ignores the result
of `Weak.get`, which may be why its output was still right.

**PR #66 has the same gap** (pgc-plug, branch `sheera/gc-plug` at
7cf9e508, read only; `gh` is not installed, so not checked against
GitHub).  Its `alloc_gen.c` has no ephemeron code; `scan_minor_root`,
`collect_minor_roots_and_refs` and the write-backs do not differ from this
branch's; its `runtime_gen.patch` was byte-identical to this branch's
before the change below.

**Decision (the user's, 2026-12-10).**  The verified collector does not
support weak references, ephemerons or finalisers.  The bridge does not
get partial support; their creation is refused.

**Change (`runtime_gen.patch`, next to `VERGC_STOCK_GC_UNREACHABLE` in
misc.h).**
- `VERGC_NO_WEAK()`: "verified gen GC: weak references and ephemerons are
  not supported", called first in `caml_ephemeron_create` (weak.c 112).
  Every ephemeron and weak array is made there: `caml_ephe_create`
  (`Obj.Ephemeron.create`, so `Ephemeron.K1`, `K2`, `Kn`) and
  `caml_weak_create` (`Weak.create`) call it.
- `VERGC_NO_FINALISERS()`: "verified gen GC: finalisers are not
  supported", called first in `generic_final_register` (finalise.c 356),
  which `caml_final_register` (`Gc.finalise`) and
  `caml_final_register_called_without_value` (`Gc.finalise_last`) call.
- Both come before argument checks, so even an invalid call stops.
- The compiler, `ocamltest` and the tools use none of these (grep of their
  sources), so the toolchain still runs on this runtime.

Measured after a rebuild of every runtime variant: weaklifetime2 stops at
once with the new message, bytecode and native, under ff and akhil, stw
and incremental.  `Ephemeron.K1.make`, `K2.make`, `Kn.make`,
`Obj.Ephemeron.create`, `Weak.create`, `Gc.finalise` and
`Gc.finalise_last` each stop at once with their message; a program using
none of them runs.

Custom blocks' C finalisers (`custom_operations.finalize`) are a different
mechanism and are not covered here.  Whether the verified collector runs
them is not checked.

**OCaml testsuite (2026-12-10, `VERGC_MINOR` unset so ff,
`VERGC_CHECK_HEAP=1`, stw then incremental, under `caffeinate -i` on AC
power).**  Both modes: 2912 passed, 77 failed (60 expected, 17 new), 41
skipped, of 3141.  Against the 2026-12-02 first-fit run (2929 passed), the
only changes are these 17 new failures, the same in both modes.  The 6
tests that newly passed on 12-02 pass again.

| Test | Modes | Uses | Message |
|---|---|---|---|
| backtrace/backtraces_and_finalizers.ml | native | `Gc.finalise` | finalisers |
| basic/opt_variants.ml | native, bytecode | `Weak.Make` | weak |
| lib-bigarray/weak_bigarray.ml | native, bytecode | `Weak.create` | weak |
| lib-hashtbl/htbl.ml | native, bytecode | `Ephemeron.K1/K2/Kn.Make` | weak |
| lib-marshal/intern_final.ml | native, bytecode | `Gc.create_alarm` (uses `Gc.finalise`) | finalisers |
| misc/ephe_infix.ml | native, bytecode | `Weak.create`, `Ephemeron.K1` | weak |
| misc/ephe_issue9391.ml | native, bytecode | `Ephemeron.K1.create` | weak |
| misc/finaliser.ml | native, bytecode | `Gc.finalise`, `Gc.finalise_last` | finalisers |
| misc/weaktest.ml | native, bytecode | `Weak.Make`, `Gc.create_alarm` | weak |

Each is a signal 6 abort; its output holds the message in the last column
(read from the `_ocamltest` outputs).  I read each source: all use weak
arrays, ephemerons or finalisers.

Expected failures that now stop on the new messages: alloc_async,
callstack, opaque (`Gc.finalise`); ephe-c-api/test, ephe_infix_new,
ephetest, ephetest2, ephetest2_new, ephetest3, ephetest_new, weaklifetime,
weaklifetime2, pr5233, t340-weak, t350-heapcheck.  They failed before too.
Why each failed on 12-02 is unknown: those logs are gone.

The 17 are now in `ci/expected-failures.txt` (they fail in both modes, so
not in `expected-failures-incremental.txt`), each test under the comment
"uses weak references, ephemerons or finalisers: refused at creation
(§18.29)".  `ci/testsuite_report.py` on both logs then reports 0 new
failures (exit 0); the 6 newly passing tests are still listed.

**On this branch, pages mode (2026-12-11).**  The patch applies to a
clean 4.14.2 tree (`git apply`, exit 0).  The runtime was rebuilt with it.
- weaklifetime2 with `VERGC_ALLOC=pages`, `ci/run-verified.sh`: bytecode
  and native, stw and incremental, each stops at once (2-3 s for both
  variants) with "weak references and ephemerons are not supported".
  `Gc.finalise` stops with "finalisers are not supported".  A program
  using neither runs and prints the right result.
- OCaml testsuite, `VERGC_ALLOC=pages`, stw then incremental, one at a
  time, under `caffeinate -i` on AC power:

| mode | passed | failed | new failures | skipped | considered | time |
|---|---|---|---|---|---|---|
| stw | 2912 | 77 (all expected) | 0 | 41 | 3141 | 96 min |
| incremental | 2912 | 77 (all expected) | 0 | 41 | 3141 | 103 min |

- `ci/testsuite_report.py` on each log (incremental with both
  expected-failure files): 0 new failures, exit 0.
- Against §18.28's run, 19 test variants newly fail, the same 19 in both
  modes: the 17 added entries, and weaklifetime2 bytecode and native.
  weaklifetime2 was already expected; it passed in pages mode before.
  Each is a signal 6 abort in both logs.
- In the incremental run each of the 19 printed the refusal message in its
  `_ocamltest` output.  The stw run's output files were overwritten by the
  incremental run, so for stw only the signal 6 is read.
- Each source uses weak arrays, ephemerons or finalisers (grep):
  backtraces_and_finalizers (`Gc.finalise`), opt_variants (`Weak.Make`),
  weak_bigarray (`Weak.create`), htbl (`Ephemeron.K1/K2/Kn.Make`),
  intern_final (`Gc.create_alarm`, which uses `Gc.finalise`), ephe_infix
  (`Weak.create`, `Ephemeron.K1`), ephe_issue9391 (`Ephemeron.K1.create`),
  finaliser (`Gc.finalise`, `Gc.finalise_last`), weaklifetime2
  (`Weak.create`), weaktest (`Weak.Make`, `Gc.create_alarm`).
- The 6 expected failures that pass are the same in both modes (eintr ×2,
  output-complete-obj ×2, merge_constraint, unboxed-primitive-args).  The
  other 2 of §18.28's 8 were weaklifetime2.
### 18.30 Young words as the runtime stores them (pages wrappers, 2026-12-12)

**What changed.**  The model's young pointer is a nursery offset
(`Word.is_young_w`: aligned, `8 <= w < minor_heap_size`), but OCaml stores
a young value in a field as its absolute address (`minor_base_addr +
offset`).  Three pages wrappers tested the stored word as an offset, so at
run time `TopMark.write3` would never remember a store of a young value into
a major block, and `TopMinor.count_young` and `fill_roots` would add no
remembered slot's young target to the promotion's roots.  They now
translate first, as akhil's barrier does (`GC.Gen.Barrier.is_young`):
`TopMinor.young_tr` and `ysel_tr` are `young_u64` and `ysel_u64` of
`to_minor_offset_u64 w`, with the same refinements, proved by `tmo_id`
(`to_minor_offset w == w`, from `GC.Gen.Base.to_minor_offset_in_minor_range`
and the trusted `to_minor_offset_stable_above_minor`, the lemma
`CodeFFMinor.young_eq` already rests on).  `write3` remembers by `young_tr`,
`count_young` counts by `ysel_tr`, and `fill_roots`' `push_if` pushes the
translated word (in the model, the same word).  This ports pgc-pinc's
f1401ecd and the `TopMinor` part of bfed293d (`young_tr` and `ysel_tr` not
`inline_for_extraction`, for KaRaMeL).

**No statement changed.**  No specification, proof statement or other
module changed; nothing new is trusted.  `young_u64` and `ysel_u64` are
unchanged, and `alloc2`'s and `alloc3`'s Fill still use them.

**Latent in first-fit.**  `GC.Impl.FFGen.writeg` (its remember test) and
`allocg`'s Fill still test the raw word with `TM.young_u64`.  No runtime
calls `GC.Impl.FFGen` today, so this is latent; it is to be fixed when
FFGen is connected to a runtime.  **Fixed** on 2026-12-14 (§18.31, D1):
both now test `TM.young_tr`.

**Ported from pgc-pinc 0e02a2f5: `field_addr` only.**  `alloc2` and
`alloc3` were at 86% and 76% of their rlimit (figures below).  pgc-pinc's
0e02a2f5 moved their field-address overflow checks into a small helper,
`TopMinor.field_addr o vk wz` (`o + 8 * vk`, under `vk < wz` and
`o + 8 * wz <= heap_size`, proved in its own small context;
`inline_for_extraction`).  Only that helper and its two uses (`alloc2`'s and
`alloc3`'s `let a = field_addr o vk wz`) are taken.  Nothing else from that
commit is taken: no `write3r`, `gather_roots`, `fill_copy`, `copy_prefix` or
`minor_run3` change.  No contract, specification or proof statement changed,
and no rlimit was raised.

**Checks (2026-12-12, before `field_addr`).**  Full clean `gmake -k -j3
verify` in a scratch worktree with the young-word change, nothing else
running, under `caffeinate -i`: 654 files checked, 499 `Verified module`
lines (as at §18.19), 8877 s; one error, the known Darwin timeout in akhil's
`GC.Gen.Run.NurseryFrame` line 185, unrelated.  Largest share of the rlimit
over Z3 seeds 0, 1 and 2: `write3` 5.8/40 (14%), `fill_roots` 0.54/40,
`count_young` 0.18/40, `push_if` 0.04/20, `tmo_id` 0.01/20, `young_tr` and
`ysel_tr` 0.  Not changed by it, and above 75%: `TopMinor.alloc2` 34.2/40
(86%, seed 2) and `TopMark.alloc3` 30.5/40 (76%, seed 0), as pgc-pinc
measured before its `field_addr`.

**Checks (2026-12-13, with `field_addr`).**  The CI verify steps, run in a
scratch worktree at c4622f32 plus `field_addr`, under `caffeinate -i`, from
a clean cache:
- `make -k -j4`: 499 `Verified module` lines, with `TopMinor`, `TopMark`,
  `CodeEnd`, `CodeExample`, `CodePagesExample` and `FFGen` among them.  The
  only error is `NurseryFrame` line 185 again, which timed out at seeds 1 to
  6 on this machine.
- `make -C spot`: one Darwin timeout in `GC.SPOT.MutatorRun` line 198,
  which passed at seed 3.
- Neither the `spot` nor the `generational` dependency graph contains
  `TopMinor` or `TopMark`.
- With `NurseryFrame` lax-checked in the throwaway cache, only so that
  extraction could run, `make extract` and `make -C generational snapshot`
  left `generational/snapshot` unchanged apart from each file's KaRaMeL
  invocation line.
- No admits or assumes beyond the usual interfaces without implementations.

`TopMinor` and `TopMark` at seeds 0, 1 and 2, one at a time, without
`--retry`, with `--z3refresh` and `--query_stats`, passed with no failed
query (s): TopMinor 147, 153, 156; TopMark 249, 239, 246.  Share of the
rlimit at seeds 0, 1, 2:

| Function | Seed 0 | Seed 1 | Seed 2 |
|---|---|---|---|
| `alloc2` | 7.8/40 | 8.3/40 | 9.3/40 (23%) |
| `alloc3` | 19.2/40 (48%) | 17.8/40 | 19.0/40 |
| `field_addr` | 0.02/20 | 0.03/20 | 0.03/20 |

The other changed functions are as before: `write3` 5.8/40 (14%),
`fill_roots` 0.54/40.  No function in either module reaches 50%; after
`alloc3`, the next largest is `yalloc2`, at 9.6/40 (24%).  Every rlimit is
20 or 40.  The committed extracted C (`mark-and-sweep/pages-c`,
`generational/snapshot`) includes neither `TopMinor` nor `TopMark`, and is
unchanged.

The testsuite workflow (setup, bytecode and native smoke tests, known gaps,
`world.opt`, `ocamltest`, `testsuite make all`, `ci/testsuite_report.py`),
run with `VERGC_MAJOR=stw` and with `VERGC_MAJOR=incremental`: each mode
considered 3141 tests, with 2929 passed, 54 failed and 6 errors.  No failure
was new; all 66 expected failures are listed, and 6 of them now pass.  The
smoke tests passed, and no known gaps were reported.

### 18.31 Plan: the first-fit runtime on `FFGen` (route D, 2026-12-14)

This section is a plan; checkpoint D1 below is the only part built.
Route D is from the scoping note (`unify-notes/scoping.md`, option (D)).
In first-fit mode, the runtime stops calling akhil's composed entry points
`major_slice`, `minor_collect`, `full_gc`, `start_cycle` (on `gc_state`),
`modify_field` and `initialize_field`.  Instead it drives the major heap
only through the wrappers of `GC.Impl.FFGen`, each going from `crepg` to
`crepg`.  So every first-fit event the runtime performs is a run of the
top model, and `CodeEnd.ff_gen_end` gives `end_ok`.

The precedent is pgc-pinc's pages mode: `GC.Impl.Pages.TopRt` (pinc
§18.22), the stw bridge (pinc §18.23) and incremental mode (pinc §18.24).
No incremental-GC module changes (`GC.Gen.*`, `MarkSlice`,
`FusedSweepCoalesce`, `Allocator`, `MarkBounded`): `FFGen` already calls
them as they are.

**What `FFGen` offers, and what the runtime needs in addition.**
`initg`, `allocg`, `writeg`, `minorg`/`minor_run`, `startg`, `sliceg` and
`sweepg` exist.  Four gaps stand between them and the runtime.

1. *Allocation.*  `allocg` asks the table for room for every field
   (`tcap - n >= wz`), and returns 1 with no event when the table lacks it.
   The runtime allocates a major block of any size (`Array.make` of a
   million), and fills its fields afterwards through `caml_initialize`.
2. *Growth.*  `writeg` returns false when the table is full.
   `caml_modify` cannot run a minor collection (its C callers hold
   unrooted values), so the table must grow, as 4.14's does.
3. *Roots back.*  `minorg` frees the rewritten roots.  `minor_run` returns
   them in a vector (`Gl.roots_after`), but the runtime needs the young
   roots written back in place, in order.
4. *Start-up.*  `initg` calls `FFTop.initf`, which starts with
   `Pages.Top.zero_heap`: it zeroes the spec heap `[0, heap_size)`.  Under
   the bridge's NULL-base trick (`major.data = NULL`, every offset an
   absolute address) that is every byte of the process below the end of the
   major heap, as pinc found for `init3` (pinc §18.22).

**The adapter, `GC.Impl.FFRt` [new].**  Each function keeps `crepg`; it is
`TopRt`'s list, with first-fit's pieces:
- `alloc_rt c wz tag w v`: `EAlloc wz tag [v; ...; v]` with a constant
  Fill.  The word `w = concv v` is not young (the bridge passes
  `Val_unit`), so the Fill remembers nothing and the table is not touched.
  The function is `allocg`'s body with a constant Fill (TopRt's
  `fill_const`, `ynew_const`) and no room test.  It returns the block, or 0
  when the heap has no room (no event).
  - (Risk resolved in D2: `Gl.alloc_g` asks for no table room, so no new
    glue lemma was needed.)
- `grow_rt c nt ncap`: the table copied into the caller's array `nt`
  (`ncap >= tcap`).  It returns `{ c with tb = nt; tcap = ncap }`, and the
  old array goes back to the caller (TopRt's `with_tbl`, `tbl_prefix`).
- `minor_rt c fa q yr k0 mr`: `minor_run`, then its first `k0` words (the
  rewritten young roots) copied back into `yr` (TopRt's `roots_back`), and
  the vector freed.  False means the model's `OutOfRoom` (`stoppedg`): the
  bridge stops with `Out_of_memory`, as it does today when a promotion
  fails.
- `start_rt`: `startg` with `k0 = 0`, called after `minor_rt` (as pinc's
  `start3`).  On the empty nursery its own collection cannot fail
  (`cyng == ms0 ==> ok`).  The major roots are the bridge's, under
  `Gl.mr_ok`.
- `sweep_rt c budget`: `sweepg`, then whether the run is idle.
  `full_rt`: `start_rt`, then `finish_rt` (marking to its end, then the sweep
  to its end), in loops whose termination is trusted (§18.13 item 6).  See
  D2 below for how this was built.
- `init_rt`: `initg` without the zeroing.  It requires that the heap is
  zero (`is_heap heap (Seq.create heap_size 0uy)`), and then calls
  `FFTop.initf`'s own steps after `zero_heap` (`init_words`, `init_hdr`,
  the blue block, `fp`, the phase).  So the start-up code is proved, and
  the only trusted part is its precondition: `calloc` zeroes
  `[zero_addr, end)`, and nothing reads below `zero_addr`.  This is better
  than pinc's hooked C (option 1 there), which trusts the C itself.
  - (Risk resolved in D2: `initf`'s steps are reachable, and `init_rt` is
    proved.)
- `phase_rt`: the bridge could read `ps_kind` itself, since FFGen keeps
  akhil's `phase_ref` (0 idle, 1 sweeping, 2 marking).  D2 added it anyway,
  because the loops of `finish_rt` need the phase as a proved fact.

`FFRt` depends only on `FFGen`, `FFTop` and the spec glue.  Like TopRt, it
copies the helpers it needs and does not depend on the witness modules.

**Witness (vacuity rule).**  `GC.Impl.FFRtExample`, with a spec-side
`GC.Spec.Top.FFRtExample`.  From a fresh state (`init_rt` on a zero heap):
- three blocks by `alloc_rt`;
- the table grown by `grow_rt`;
- (not built in D2) a major-to-young store by `writeg`, see D2 below;
- `minor_rt` with one young root, written back;
- `full_rt`;
- a cycle step by step, with a minor collection in each phase (marking,
  sweeping, idle).

The model side gives `allowed` for each event, as `PagesRtExample` does.
The existing first-fit witness runs (`CodeExample`, FF runs f876b0b2) are
reused where they fit.

**Extraction.**  As pinc checkpoint 1 (pinc §18.22) and pgc-promo §18.21:
- `GC.Gen.Impl.Extract` names `GC.Impl.FFRt`.  It goes into
  `CUSTARD_ENTRY_MODS`.
- The bundle's API list gets `FFRt`, `FFGen`, `FFMinor` and `FFForward`,
  plus `Pages.TopMinor` (D3: `Pages.Cheney` and `Pages.Forward` put no
  clashing name in the C, so they stay internal).  Without them:
  - akhil's `minor_collect`, `scan_loop`, `scan_one` and
    `forward_if_minor` become `*0`;
  - `TopMinor.fsz`, the forwarding array's length, is folded to a static
    from the spec's 2048-byte nursery.  As the public
    `GC_Impl_Pages_TopMinor_fsz`, `krmlinit.c` resets it from the
    runtime's nursery.
- `-no-prefix GC.Spec.Heap` is dropped: `FFGen.writeg` calls its
  `hd_address` (D3).
- Check: every old block of `generational/snapshot` stays byte-identical
  (KaRaMeL path line apart); only functions are added; the C compiles with
  the runtime's flags.
- `TM.young_tr`, which `FFGen` uses after D1, is already not
  `inline_for_extraction` with its body bound by `let x`, as KaRaMeL
  needed for pinc's `write3` (pinc §18.23).
- **Risk:** `writeg` takes `gcs` by value.  `gcs` holds akhil's
  `gen_heap_t` record (about a dozen words) plus three more.  On the
  `caml_modify` path that is a struct copy per write, as `write3`'s 160
  bytes were (pinc §18.27: about 40 cycles per write).  The user's
  decision (2026-12-15): a by-reference form of `writeg`, like pinc's
  `write3r`, is made only if measurement shows that the barrier breaks
  the 5% rule.

**The bridge mode and switch.**  First-fit mode gets a driver switch,
`VERGC_FF=1` (the FFGen route) against `VERGC_FF=0` (today's path).  The
default is 0 (the user's decision, 2026-12-15).  In mode 1, in
`alloc_gen.c`:
- *Start-up:* the arrays as today, the table from `calloc` (1024 entries),
  then `init_rt` in place of the hand-written blue block.
- *Major allocation:* `alloc_rt` with `Val_unit`.  0 takes the usual
  failure path (a full collection, a retry, then `Out_of_memory`).
- *`caml_modify` and `caml_initialize`* on a major field: `writeg` on the
  field's block.
  - First-fit has no page records, so the block comes from the field's
    address by a header walk, or from the caller.  Today's
    `modify_field` takes only the field address.  **To measure:** the cost
    of finding the block; `caml_modify`'s callers do not pass it.
  - When the table is full: `grow_rt` (doubling), and `writeg` is retried.
- *Minor collection:* `minor_rt` on the young roots, which are
  `caml_do_roots`' young values plus the young targets of the static
  slots that `caml_ref_table` holds.  They are written back in order.
- *Full collection (stw):* `minor_rt`, then `full_rt` on the major roots,
  with no young root.
- *Incremental:* the cycle starts as `minor_rt`, then `start_rt` inside
  `nursery_begin`/`nursery_end` (native code resets `young_ptr` first).
  - A slice is `sliceg` (its budget in words of marking work; a finish
    passes `UINT64_MAX`) or `sweepg` (its budget as akhil's sweep takes it
    today).
  - A minor collection in any phase is `minor_rt`.
  - Pacing, triggers and `ensure_room_for_promotion` (a free-list walk,
    read only) stay as they are: policy (§18.5).
- *Weak references, ephemerons and finalisers:* refused at creation, as
  pgc-promo's 14bbb655 does (§18.5).  FFGen's model has none.  That commit
  is not on this branch, so it is ported.
- *Compare (test only, optional):* akhil's path and FFGen's on copies, in
  the spirit of pgc-promo's `VERGC_MINOR=compare`.  It is worth building
  only if a test fails in a way the checks do not explain.

**The remembered set.**  In `VERGC_FF=1` mode the verified table `c.tb` holds
every remembered slot in the major heap: `writeg` remembers by `young_tr`
(D1), and `side` ties the table to the model's `crem`.  `caml_ref_table`
holds only slots outside both heaps (static data), as in pinc's pages mode,
where the same audit applies (pinc §18.23):
- `vergc_modify` and `vergc_initialize` return 0 for a major field;
- `caml_alloc_table` and `caml_realloc_ref_table` grow only for static
  slots;
- the bridge reads `caml_ref_table` as extra young roots and empties it
  after each collection.

That audit is redone on this branch's runtime patch.

**The runtime patch.**
- `runtime_gen.patch`: the weak/finaliser refusal.  Nothing else is
  expected, because the hooks `vergc_modify`, `vergc_initialize` and the
  minor and major entry points exist already.
- `krmlinit.c`: `fsz` from the nursery.
- Base: this branch is PR #66's head, whose bridge has neither pgc-promo's
  stw split of `full_gc` nor pinc's pages mode.  Route D's mode is
  written fresh here, taking pinc's code as the template, without merging
  either branch, or rebased onto `sheera/pages-promotion-runtime`.  The
  user's decision (2026-12-15): the base is chosen at the bridge
  checkpoint (D4).

**What stays trusted** (§18.5, §18.13):
- the program's obligations (items 1-2);
- the Fill's words: raw stores of non-young values into a new block;
- the C roots (item 3): the young roots equal the model's `yroots`, and
  the major roots satisfy `mr_ok`;
- termination (item 6);
- the C bridge itself and the young fast path (the native nursery window,
  §18.16);
- the platform (`ArrayWord`, `ZeroAddr`, `to_minor_offset_stable_above_minor`);
- start-up's zero heap (`init_rt`'s precondition).

The two nursery conditions of `gc_state` no longer appear on the runtime's
path.  Neither does pgc-promo's `fshape` trust (FFMinorGen, its B+), because
`crepg` carries the model's invariant.

**What it does not do.**  akhil's composed `major_slice`, `start_cycle`
(except as `startg` calls it, at the empty nursery) and `modify_field` are
no longer run in `VERGC_FF=1` mode, rather than proved instances.  Options B2, C1
and E1 of the scoping note can bring them back later.

**Checkpoints.**
- **D1 (this checkpoint, 2026-12-14):** the young-address fix in
  `GC.Impl.FFGen`, and this plan.
- **D2 (done, 2026-12-15):** `GC.Impl.FFRt` and its witness
  (`FFRtExample`, spec and impl).  Seeds 0, 1 and 2, no `--retry`, rlimit
  40 or below, each proof below 75% of its limit; added to
  `ROOT_MODULES`.  See below.
- **D3 (done, 2026-12-15):** extraction.  `Extract.fst`, the Makefile
  bundle, and the snapshot, where only additions are allowed; the C
  compiles with the runtime's flags.  See below.
- **D4 (done, 2026-12-15):** the bridge, stw `VERGC_FF=1` mode.  See
  below.
  - Start-up, allocation, the barrier with growth, minor and full
    collection, the weak refusal, and the `caml_ref_table` audit.
  - `make test` and `make test-native` with `VERGC_CHECK_NURSERY=1`.
  - A quick measure of the barrier and the minor collection against akhil's
    path.
- **D5 (done, 2026-12-15):** incremental `VERGC_FF=1`.  See below.
  every phase, and the room check.
  - The tests, including tiny-slice runs (`VERGC_SLICE_WORDS`).
- **D6 (done, 2026-12-16, benchmarks; the testsuite ran at D4 and D5):**
  the bench against akhil's path under the 5% rule.  See below.  Fixes it calls for (such
  as `write3r`'s by-reference form, or `gather_roots`' single pass from
  pinc §18.28, since FFGen's `minor_run` still makes two passes,
  `count_young` and `fill_roots`) need approval first.

**D1 done (2026-12-14).**  In `GC.Impl.FFGen`, `allocg`'s Fill (`sc &&
TM.young_tr w`) and `writeg`'s remember test (`scn && TM.young_tr w &&
not (TM.young_tr old)`) now test the word as the runtime stores it, as
`TopMark.write3` does.  No statement, specification or other module
changed, and nothing new is trusted: `young_tr` has `young_u64`'s
refinement, through `tmo_id`.  The pages Fills (`TopMinor.alloc2`,
`TopMark.alloc3`) still test `young_u64`.  pinc's runtime does not rely on
them, because its `alloc_rt` fills with `Val_unit`; they are left as they
are.

Checks:
- **Full verify.**  `gmake -k -j6 verify` from an empty cache, under
  `caffeinate -i`, with the fix in place: 654 files and 499 `Verified
  module` lines, `FFGen`, `CodeEnd` and `CodeExample` among them.  The
  only error is the known Darwin timeout in `GC.Gen.Run.NurseryFrame`
  line 185.
- **`FFGen` at seeds 0, 1 and 2**, one at a time, without `--retry`, with
  `--z3refresh` and `--query_stats`: 239, 228 and 238 s, with no failed
  query.  The largest share of the rlimit:

  | Function | Seed 0 | Seed 1 | Seed 2 |
  |---|---|---|---|
  | `allocg` | 22.6/40 (57%) | 23.2/40 (58%) | 23.2/40 (58%) |
  | `writeg` | 3.5/40 (9%) | 3.4/40 (9%) | 3.8/40 (10%) |

  Next largest: `yallocg`, at 18% at most.  `allocg` was 22.3/40 before
  the fix (pinc §18.22).
- **Dependents** (`GC.Impl.CodeEnd` and `GC.Impl.CodeExample`), at seed
  0, without `--retry`: 23 and 27 s, with no failed query, and none above
  2% of its rlimit.
- **The scoping witnesses**, read in place in `unify-notes/witness`
  (nothing copied into the repo), checked against this cache:
  - `NurseryFactsWitness` verified in 8.2 s;
  - `NurseryShapeWitness` (`¬ minor_heap_shape` on both nurseries)
    verified in 0.5 s, against the first witness's `.checked` file in a
    throwaway copy of the cache.

**D2 done (2026-12-15): `GC.Impl.FFRt` and its witness.**  F* only: no C
or bridge changed.  No incremental-GC module and no PR #66 module
(`FFGen` included) changed.

`GC.Impl.FFRt`: each function goes from `crepg` to `crepg`, so every
runtime event is a run of the top model.
- `init_rt` is `FFGen.initg` without the zeroing.
  - It calls `initf_zero`, which is `FFTop.initf` after its `zero_heap`.
  - Its precondition is `GI.is_gen_heap c.gh d b PAl.zero_heap fp`, with
    the mark state at that heap.  That the heap is zero is its only trusted
    part (the runtime's `calloc`).
- `alloc_rt` is `EAlloc wz tag (rep wz v)`, with `w = concv v` not young.
  - It is `allocg` with the constant Fill `fill_const` and no table-room
    test.
  - The table is not touched (`tbl_const`: `CM.ynew_s` of a constant
    non-young Fill is empty).
  - It returns the block, or 0 with no change.
- `grow_rt` gives the state with the new table (`with_tbl`).  The old array
  goes back to the caller.
- `minor_rt` is `FFGen.minor_run`, then its first `k0` words copied back
  into the caller's `yr`.
  - It ensures `roots_back`: they are the first `kof es` words of
    `Gl.roots_after`.
  - False means `stoppedg`, the model's `OutOfRoom`.
- `start_rt` is `FFGen.startg` (`EMinor`, `EStart`); the result is
  `started es`.
- `phase_rt` returns `ps_kind`.  `kind_eq` gives: 0 is idle, 1 sweeping,
  2 or more marking.
- `sweep_rt` is `FFGen.sweepg` with the budget, then `phase_rt`.  It
  returns true exactly when the run is idle, and otherwise the run still
  sweeps.
  - FFGen's own postcondition does not say this; `sw_phase` proves it
    (`CF.slice_cfg`, and `step` of `EEnd` is idle, by `last_step`).
- `finish_rt`, from any phase, is `mark_all` (mark slices with the all-ones
  budget while marking), then `sweep_all` (`sweep_rt` while sweeping).
  Afterwards the run is idle.
- `full_rt`, at idle, is `start_rt` then `finish_rt`.  Its result is
  `cycled`: the run after the start and then the rest, idle; or
  `stoppedg`.  It never fails on an empty nursery.

Changes from the plan:
- `mark_all`, `sweep_all`, `finish_rt` and `full_rt` are Pulse `divergent`
  functions, partial correctness: their loops have no termination measure.
  - Two facts are not in FFGen's postconditions: that `sliceg` with the
    all-ones budget ends marking, and that a sweep budget ends the sweep.
  - Termination of the collector was already trusted (§18.13 item 6).
  - A caller of these functions is divergent too, the witness included.
    The bridge calls them from C.
- `cycled` does not record that `EHandover` is among the events, as
  pinc's does; it records idleness only.
- `finish_rt` (any phase to idle) and `phase_rt` are new.  The bridge needs
  `finish_rt` for incremental mode's `finish_cycle_now`.
- The witness does no major-to-young store.  `writeg` remembers by
  `young_tr`, whose refinement is `young_u64`'s, so the proof covers that
  store.  Building a witness of it would need a model run with a young value
  written into a major block; pinc's witness has none either.

Witness (vacuity rule), `GC.Impl.FFRtExample` with
`GC.Spec.Top.FFRtExample` (the model's side):
- `fresh` builds akhil's record and a 16-entry table, then calls
  `init_rt` on a zero heap.
- `seven` performs the first seven events of `FFWInc.es_inc`:
  - A = [1; 1] and B = [1] by `alloc_rt`;
  - C = [B] and K (a closure with an infix header) by `allocg`;
  - the table moved to 32 entries by `grow_rt`;
  - A.0 := B and A.1 := the infix pointer into K by `writeg`;
  - roots [A].
- Then `ff_gen_end`, and `CodeExample.nontrivial` of those seven events.
- `full_rt` on the roots [A], which cannot fail (`CodeExample.start7`: the
  nursery is empty).
- At idle: roots dropped, a young block holding 1 (`yallocg`), and
  `minor_rt` with that block's word as its one young root (`yroot_word`:
  8 below the bump pointer).
- Then roots dropped, `start_rt` with no roots (`no_roots`), the same
  young minor collection during the cycle, and `finish_rt`.
- `ff_gen_end` of the idle run that results.

A collection that promotes, or a start after one, needs a major allocation
that the model does not promise here.  So, as in pinc, the run goes on only
while each succeeds.  The result says: true, an idle run, `end_ok`, and the
seven events non-trivial; or false.

Checks:
- `gmake _cache/GC.Impl.FFRtExample.fst.checked`, with the Makefile's
  flags: all three modules verified.
- Each at seeds 0, 1 and 2, one at a time, without `--retry`, with
  `--query_stats` (`--z3refresh` for the impl modules), under
  `caffeinate -i`:
  - `FFRt` took 54 s at each seed, `FFRtExample` (spec) 9.5 s, and
    `FFRtExample` (impl) 51-57 s.  No query failed.
  - No admits or assumes.  Every rlimit is 20 or 40.

The largest share of the rlimit, at seeds 0, 1 and 2:

| Function | Seed 0 | Seed 1 | Seed 2 |
|---|---|---|---|
| `FFRt.grow_rt` | 0.07/20 | 0.12/20 | 0.41/20 (2%) |
| `FFRt.initf_zero` | 0.40/20 (2%) | 0.40/20 | 0.40/20 |
| `FFRt.minor_rt` | 0.28/40 | 0.28/40 | 0.24/40 |
| `FFRt.alloc_rt` | 0.06/40 | 0.06/40 | 0.06/40 |
| `FFRtExample.ffrt_example` (impl) | 10.1/40 (25%) | 10.1/40 | 10.1/40 |
| `FFRtExample.cycle_rest` (impl) | 4.2/40 | 7.4/40 | 8.2/40 (20%) |
| `FFRtExample.fresh_block` (spec) | 1.3/40 | 1.2/40 | 1.3/40 (3%) |

No other function of `FFRt` reaches 2%.

The spec module's `yalloc_ok` first used 86% of its rlimit at seed 1.  It
was split into `value1`, `fill1`, `store1` and `ey_w`, and now stays below
3%; the impl witness was rechecked after the split.  No module depends on
the three new ones, and `FFGen`, `FFTop` and the incremental-GC modules
are unchanged, so nothing else needed checking.  `FFRt` and both example
modules are in `ROOT_MODULES`.

**D3 done (2026-12-15): extraction.**  No F* statement or proof changed;
no bridge or runtime C changed.

What changed:
- New `generational/impl/GC.Gen.Impl.Extract.fst`: it only names
  `GC.Gen.Impl.Barrier`, `GC.Impl.FFGen` and `GC.Impl.FFRt` (module
  abbreviations), so one file reaches all of them.  It defines nothing.  It
  is in the top-level `ROOT_MODULES` and in the generational `ROOT_SRC`.
- `generational/Makefile`:
  - `CUSTARD_ENTRY_MODS` gets `GC.Impl.FFGen` and `GC.Impl.FFRt`.
  - The Custard root is `GC.Gen.Impl.Extract.fst`.
  - The main bundle's API list gets `FFGen`, `FFRt`, `FFMinor`,
    `FFForward` and `Pages.TopMinor`.
  - `-no-prefix GC.Spec.Heap` is dropped.
- `generational/snapshot` was regenerated by `make snapshot`.

Each bundle change fixes a clash that the first pass, with `FFGen` and
`FFRt` alone in the API list, showed:
- `FFMinor`'s `minor_collect` and `scan_loop` and `FFForward`'s
  `forward_if_minor` took the short names, and akhil's became `*0`.
- `GC.Spec.Heap.hd_address` (from `writeg`) clashed with
  `GC.Impl.Heap`'s.
- `TopMinor.fsz` was a `static` 256: the length of the forwarding array,
  folded from the spec's 2048-byte nursery.  It is now the public
  `GC_Impl_Pages_TopMinor_fsz`, which `krmlinit.c` must set from the
  runtime's nursery (D4).  Until then `zero_fwd` clears only 256 entries.

Checks:
- **Every old block is still there.**  Split at blank lines, every
  top-level block of every old snapshot file is in the new one byte for
  byte (KaRaMeL path line apart).  The other differences:
  - `GC_Gen_Impl.h` drops the forward `typedef struct phase_state_s
    phase_state;`, because the struct, unchanged, is now defined at that
    point.
  - `GC_Spec_ZeroAddr.h` swaps its two `extern` lines.
  - Akhil's functions moved within `GC_Gen_Impl.c`, unchanged.
  - Blocks were added: 52 in `GC_Gen_Impl.c`, 50 in `GC_Gen_Impl.h`, and 2
    in the spec bundle (`GC_Spec_Heap_hd_address` among them).
  - `krmlinit.c`, `compat.*`, `main.c` and the vendored krmllib are
    unchanged.  The extracted `krmlinit.c` differs from the snapshot's only
    by its hand-written lines, so the new code needs no new start-up
    initialisation (`fsz` apart).
- **No clashes.**  No new `*0` name.  With `alloc_gen.o`, `nm` finds no
  symbol defined twice.
- **KaRaMeL:** the same four warnings as before, all on akhil's or the
  spec's declarations (Warning 17 for `heap_size_u64` and `zero_addr`;
  Warning 20 for `Barrier.modify_field`).  None is about the first-fit
  code, and no function is dropped.
- **Compilation with the runtime's flags** (`-O2 -flto -Wall -Wextra
  -Wno-unused-parameter -Wno-unused-variable -include compat.h`), with
  Apple clang 12:
  - The four snapshot C files compile.  The only warnings are akhil's three
    `&&`-within-`||` at `GC_Gen_Impl.c:358`, as before.
  - The unchanged `alloc_gen.c` compiles against the new header, with and
    without `-DNATIVE_CODE`, with its one old warning.  The OCaml 4.14
    headers came from the main checkout; this worktree has no runtime tree.
  - The snapshot's own harness (`main.c`) segfaults before it prints
    anything, identically with the old snapshot.  This predates D3 and is
    not the runtime.
- **Reproducible.**  A clean `make extract` and `make snapshot` reproduce
  the snapshot byte for byte.
- **Darwin.**  The generational `verify` prerequisite of `extract` does not
  finish here.  The generational `.depend` puts the Darwin timeout
  `GC.Gen.Run.NurseryFrame` (§18.30) under `GC.Spec.Top.TrIP`, although
  `TrIP` does not import it, and `NurseryFrame` is not in
  `Extract`'s closure (`fstar --dep`).  So the extraction was run as
  `gmake -o verify -o ../_cache/GC.Gen.Impl.Extract.fst.checked snapshot`.
  The top-level build verified `Extract` and all its dependencies.

**C entry points for D4.**  `GC_Impl_FFGen_gcs` is `{ gen_heap_t gh;
uint64_t *tb; size_t tcap; size_t *tn; }`, 144 bytes.  The F* `crepg`
precondition becomes the bridge's obligation to call these in an order
the model allows.

| C function | Signature |
|---|---|
| `GC_Impl_FFRt_init_rt` | `void (GC_Impl_FFGen_gcs c)`, heap zero (calloc) |
| `GC_Impl_FFRt_alloc_rt` | `uint64_t (gcs c, uint64_t wz, uint64_t tag, uint64_t w)`; 0 = no room |
| `GC_Impl_FFGen_allocg` | `uint64_t (gcs c, uint64_t wz, uint64_t tag, uint64_t *fs)` (Fill given) |
| `GC_Impl_FFGen_yallocg` | `uint64_t (gcs c, uint64_t wz, uint64_t tag, uint64_t *fs)` |
| `GC_Impl_FFGen_writeg` | `bool (gcs c, uint64_t obj, uint64_t i, uint64_t w)` |
| `GC_Impl_FFGen_ywriteg` | `void (gcs c, uint64_t a, uint64_t w)` |
| `GC_Impl_FFRt_grow_rt` | `GC_Impl_FFGen_gcs (gcs c, uint64_t *nt, size_t ncap)`; the caller keeps the result and frees the old `tb` |
| `GC_Impl_FFRt_minor_rt` | `bool (gcs c, uint64_t *fa, uint64_t *q, uint64_t *yr, size_t k0)`; false = out of room |
| `GC_Impl_FFRt_start_rt` | `bool (gcs c, uint64_t *fa, uint64_t *q, uint64_t *yr, size_t k0, uint64_t *mra, size_t km)` |
| `GC_Impl_FFGen_sliceg` | `bool (gcs c, uint64_t budget)` |
| `GC_Impl_FFRt_sweep_rt` | `bool (gcs c, uint64_t budget)`; true = idle |
| `GC_Impl_FFRt_finish_rt` | `void (gcs c)` (loops; termination trusted) |
| `GC_Impl_FFRt_full_rt` | `bool (gcs c, fa, q, yr, k0, mra, km)` (loops) |
| `GC_Impl_FFRt_phase_rt` | `uint64_t (gcs c)`: 0 idle, 1 sweeping, 2+ marking |
| `GC_Impl_Pages_TopMinor_fsz` | `extern size_t`, set at start-up from the nursery |

Array sizes in C:
- `fa` holds `fsz` words.
- `q` holds `queue_size` words.
- `yr` holds the young roots, `k0` of them.
- `mra` holds the major roots, `km` of them.

**KaRaMeL issues for D4:**
- Every function takes `gcs` by value: a 144-byte copy per call, on the
  `caml_modify` path included (`writeg`).  This is the risk above, and the
  user's rule applies: a by-reference form only if measurement needs it.
  `tcap` lives in the struct, so after `grow_rt` the bridge must use the
  returned struct; `tn` is a pointer and is shared.
- No `inline_for_extraction` problem came up.  `young_tr` and `ysel_tr`
  were already in the form KaRaMeL needs.
- `GC_Impl_FFRt_ones` (the all-ones budget) is a global constant.
- Also public, though the bridge need not call them: `FFGen`'s helpers
  (`copy_into`, `darken_if`, `push_if_rc`, `minor_run`, `minorg`,
  `initg`, `startg`, `sweepg`), `FFRt`'s `with_tbl`, `fill_const`,
  `initf_zero`, `mark_all` and `sweep_all`, and `FFMinor`'s, `FFForward`'s
  and `TopMinor`'s functions.  Custard does not make definitions private
  for a module with no interface, as pinc noted.

**D4 done (2026-12-15): the stw bridge, `VERGC_FF=1`.**  The base is this
branch, per the user's decision at this checkpoint.  No F* statement or
proof and no incremental-GC module changed.  `VERGC_FF=0`, the default, is
today's path: the hooks below are branches on `vergc_ff`, and the
integration tests pass in that mode as before.

What changed:
- **New `verified_gc/ff_bridge.c` and `ff_bridge.h`** hold the whole mode.
  Another open PR changes `alloc_gen.c` heavily, so `alloc_gen.c` gets only
  single-branch hooks (25 lines added, 9 removed):
  - `ensure_heap` reads the mode (`vergc_ff_read_mode`).  With
    `VERGC_FF=1` it skips its two hand-written heap words (the blue block
    and the free-list terminator) and ends with `vergc_ff_init`.
  - `collect_minor_roots_and_refs`: a `caml_ref_table` slot's young target
    is a root whose slot is known, so that it is written back.
  - `do_minor_gc_core` calls `vergc_ff_minor` and `do_full_gc_stw` calls
    `vergc_ff_full`; neither does its own write-back in this mode.
  - The barrier (`vergc_modify`, `vergc_initialize`) on a major slot calls
    `vergc_ff_write`.
  - Allocation: `allocate_timed` calls `vergc_ff_alloc`, and
    `verified_allocate_minor` calls `vergc_ff_yalloc`.
- `verified_gc/Makefile`: `ff_bridge.o` added.
- `snapshot/krmlinit.c`: `GC_Impl_Pages_TopMinor_fsz` is now the nursery's
  words, set wherever `queue_size_sz` is, including on native code's window.
- `runtime_gen.patch`: pinc's refusal (§18.29 there) was ported, with one
  difference.
  - `misc.h` declares `VERGC_NO_WEAK()` and `VERGC_NO_FINALISERS()`;
    `weak.c` (`caml_ephemeron_create`) and `finalise.c`
    (`generic_final_register`) call them first.
  - Pinc's macros call `caml_fatal_error` at once.  Here they call
    `vergc_no_weak` and `vergc_no_finalisers` in `ff_bridge.c`, which stop
    only when `VERGC_FF=1`, so that mode 0 behaves as before.  (Both
    removed on 2026-12-24 for main's refusal, in every mode: §18.29.)
  - Nothing else in the patch changed.

`VERGC_FF=1` with `VERGC_MAJOR=incremental` was a fatal error until D5
(below).

What each runtime event is:

| Event | Call | Note |
|---|---|---|
| start-up | `init_rt` | on the `calloc`'d heap, with nothing written to it first |
| major allocation | `alloc_rt` | Fill `Val_unit`; 0 takes the usual path (a full collection, a retry, then `Out_of_memory`) |
| young allocation, bytecode's slow path | `yallocg` | Fill `Val_unit`; the inline fast paths and native `young_ptr` are unchanged |
| `caml_modify`, `caml_initialize`, `caml_array_fill` on a major slot | `writeg` on the field's block | `grow_rt` doubles the table when `writeg` returns false, then `writeg` again; the returned struct is kept and the old table freed |
| minor collection | `minor_rt` | the young roots written back in place, in order |
| full collection | `minor_rt`, then `full_rt` | `full_rt` on the major roots, with no young root |

**The remembered set.**  The verified table holds every remembered slot in
the major heap.  `vergc_modify` and `vergc_initialize` return 0 for a major
slot, so `caml_ref_table` receives only slots outside both heaps (native
code's static data).  The audit of this branch's patch:
- `add_to_ref_table` is called only after `vergc_modify` (`caml_modify`,
  `caml_array_fill`) or `vergc_initialize` (`caml_initialize`) returns
  true.  The weak tables (`ephe_ref_table`) cannot fill, since ephemerons
  are refused.
- The bridge reads `caml_ref_table` as extra young roots, written back to
  their slots, and empties it after each collection.

**Changes from the plan:**
1. **Finding a field's block, the block map (new trusted glue).**
   `caml_modify` gives only the field's address; `writeg` needs the block
   and the index.
   - `ff_bridge.c` keeps one bit per heap word, set at a block's header,
     and for each 64-word card the header of the block covering the card's
     first word.  A lookup reads one word of the bitmap and at most one card
     entry.
   - A block is recorded when it appears: `alloc_rt`'s blocks, and each
     block `minor_rt` promotes (read from the forwarding array).
     Recording sets the block's bit, clears its fields' bits and points its
     cards at it.  Major blocks never move and two live blocks never
     overlap, so a live block's entries stay right while it lives.
   - `intern.c` takes one block from `caml_alloc_shr` and writes the
     headers of the values it rebuilds inside it, back to back.  For a
     field past the first value, the lookup walks that header chain forward
     and records each value it passes.
   - `VERGC_CHECK_HEAP=1` checks every lookup against the block's header.
     Over the integration tests, 36,110,808 lookups were checked, with no
     failure.
   - Today's path is not affected: its `modify_field` takes the address
     only.
   - Not measured yet.  It adds one pass over the forwarding array per
     minor collection (`promoted_words` already makes one) and O(size / 64)
     work per major allocation.
2. **`max_young_wosize`.**  The spec's value is 128 (`GC.Gen.Base`), so
   `yallocg` refused young blocks of 129 to 256 words, which OCaml makes:
   `incremental_sweep`, run stw, stopped with "minor allocation
   unexpectedly returned OOM".
   - `GC.Gen.Base.fsti` declares it abstract.  The proofs use only `n >= 1`
     and `(n + 1) * 8 <= minor_heap_size`.
   - So `vergc_ff_init` sets the extracted global to `Max_young_wosize`
     (256), as `minor_heap_size_u64` is set from the runtime.  The interface
     fact holds: `ensure_heap` keeps the nursery, and native code's window
     (`VERGC_WINDOW_MIN`), at least 257 words.
   - Mode 0 never reads it, and keeps 128.
3. **The refusal applies only with `VERGC_FF=1`** (see above), so that
   mode 0 stays exactly as today; pinc's refusal is unconditional.
4. **`young allocation`** is `yallocg` only on bytecode's slow path.  The
   inline fast path (`Alloc_small` in `memory.h`) and native code's
   `young_ptr` bump the nursery without calling the bridge, as before.
   They are trusted, as in the plan.
5. **Full collection and the forwarding array.**  `full_rt` begins with a
   minor collection of the empty nursery, which zeroes the forwarding
   array.  `vergc_ff_full` restores it afterwards, so that `alloc_gen.c`
   counts the words promoted from it as on its own path.
6. **Not done here:** the quick measurement of the barrier and the minor
   collection against akhil's path.  This checkpoint's request did not
   include it, so it moves to D5 or D6.

**What `ff_bridge.c` trusts:**
- `init_rt`'s precondition, a zero heap: `calloc`, and `ensure_heap`
  writes nothing into the heap first in this mode.
- The block map.  `writeg` is given the block holding the field and its
  index, as worked out above.
- No write to a no-scan block (added 2026-12-16, "No-scan blocks not
  recorded" below).  The runtime never calls `caml_modify` or
  `caml_initialize` (`vergc_modify`, `vergc_initialize`) on a field of a
  block whose tag is `No_scan_tag` or more.  So the block map does not
  record the no-scan blocks `minor_rt` promotes.  `VERGC_CHECK_HEAP=1`
  makes a violation fatal: a write whose block is no-scan, or whose lookup
  finds no recorded block.
- The program's events are the ones the wrappers see:
  - raw stores into a new block of values that are not young (stock's
    rule; the model sees the Fill `Val_unit`);
  - the runtime's own header writes (`intern.c` re-tiling, `Obj.set_tag`),
    as on every verified path;
  - the inline young fast paths.
- The roots:
  - the young roots given to `minor_rt` are the program's roots that are
    nursery blocks (as offsets, in `caml_do_roots`' order), plus the young
    targets of the `caml_ref_table` slots;
  - the major roots given to `full_rt` are the roots that are major blocks
    after the minor collection (`Gl.mr_ok`).
- Runtime constants: `fsz` and `max_young_wosize` from the nursery, as
  `minor_heap_size_u64` already is.
- Termination of `full_rt`'s loops (§18.13 item 6).
- A false `minor_rt` or `full_rt` (the model's `OutOfRoom`) is fatal, as a
  failed promotion is today.
The heap's invariant, the remembered set's soundness and the
representation are the wrappers' postconditions.

Tests, one at a time, under `caffeinate -i`:
- **Integration tests** (`make test` and `make test-native`), with
  `VERGC_FF=1 VERGC_CHECK_NURSERY=1 VERGC_CHECK_HEAP=1`, then
  `VERGC_FF=1` alone, then `VERGC_FF=0`:
  - Native passes in all three.
  - Bytecode with `VERGC_FF=0` passes.
  - Bytecode with `VERGC_FF=1` (both runs) passes everything except
    `no_scan`.  Its section 4 calls `Gc.finalise`, so the refusal stops it.
    Every other step passes: infix closures, `make_vect_barrier`,
    `tiny_globals` (intern), `gc_explicit`, `large_alloc_garbage`,
    `gray_overflow`, the five differential tests (same output as stock),
    and the smoke tests.
    `make test` stops at `no_scan`, so these runs used `make -i`.
- **The OCaml testsuite**, stw, `VERGC_FF=1`, after
  `ci/build-verified-toolchain.sh`: 2912 passed, 77 failed (60 expected,
  17 new), 41 skipped, 3141 considered.
  - The 17 new failures are 9 tests, each stopped by the refusal ("weak
    references and ephemerons are not supported with VERGC_FF=1", or
    "finalisers are not supported with VERGC_FF=1"):
    `backtrace/backtraces_and_finalizers` (native),
    `basic/opt_variants`, `lib-bigarray/weak_bigarray`,
    `lib-hashtbl/htbl`, `lib-marshal/intern_final`, `misc/ephe_infix`,
    `misc/ephe_issue9391`, `misc/finaliser` and `misc/weaktest`.
  - They are the same 9 tests, and the same counts, as pinc's pages mode
    with the refusal (pinc §18.29).  No other test fails newly.
  - 6 expected failures passed: `lib-systhreads/eintr` (2),
    `output-complete-obj/test` (2), `typing-modules/merge_constraint` and
    `unboxed-primitive-args/test`.

**D5 done (2026-12-15): incremental `VERGC_FF=1`.**  No F* statement or
proof and no incremental-GC module changed.  As in D4, all the code is in
`ff_bridge.c`, and `alloc_gen.c` gets two more one-line hooks.  The bridge's
pacing (when a slice runs and its budget: `paced_slice`, `stw_slice`,
`finish_cycle_now`, `ensure_room_for_promotion`) is mode 0's, unchanged;
only the calls change:

| Mode 0 | `VERGC_FF=1` | Where |
|---|---|---|
| `start_cycle(root_values)` after a minor collection | `start_rt` on the major roots, with no young root (the nursery is empty) | `start_major_cycle` |
| `major_slice(budget)` | phase 2 (marking): `FFGen.sliceg(budget)`, reported not idle; phase 1 (sweeping): `sweep_rt(budget)`, idle when it returns true; phase 0: idle | `run_major_slice` |
| the phase | `phase_ref`, the same cell that `phase_rt` reads | `vergc_idle`, `vergc_marking`, `vergc_sweeping` |
| minor collection, in or out of a cycle | `minor_rt` (D4) | `do_minor_gc_core` |
| finishing a cycle | `run_major_slice(UINT64_MAX)` until idle, as in mode 0; that is `finish_rt`'s loop, written in C | `finish_cycle_now` |
| full collection | finish the cycle in progress, then a minor collection, `start_rt`, and finishing that cycle, as mode 0 does | `do_full_gc` |
| barrier while marking | `writeg`, which greys (D4) | `vergc_modify`, `vergc_initialize` |

Mode 0's `major_slice` does what the wrappers do, case by case: marking is
`mark_slice_at` (the same `mark_slice`, then Sweeping from the heap's
first block), and sweeping is the same `sweep_slice_impl`.  So the pacing's
reading of the phase, the cursor and the mark counters
(`run_major_slice`'s statistics, `model_heap_fit`) is unchanged.

Trusted, in addition to D4's list:
- The cycle's roots: `start_rt` is given, through their locations, the
  roots of the minor collection that has just run (the program's roots and
  the young targets of `caml_ref_table`).  As in mode 0, they are read
  right after that collection, with no mutator step in between.  A root
  without a location is a fatal error.
- Stores into slots outside both heaps (roots, static data) do not darken
  while marking, as in mode 0: the roots were darkened when the cycle
  started.
- The bridge's choice of when and how far to slice (the pacing) is outside
  the model, which allows a slice of any budget at any time.
- `start_rt` begins with a minor collection of the empty nursery, which
  zeroes the forwarding array.  `ff_start` saves and restores it (as
  `vergc_ff_full` already did, and now shares).

Statistics: in mode 1 the barrier's own counters (`modify_mid_mark`,
`barrier_darken`) stay 0, because `vergc_ff_write` does not count.  The
other `vergc-major` counters are the same as in mode 0.

Tests, one at a time, under `caffeinate -i`, all with
`VERGC_MAJOR=incremental`:
- **Integration tests** (`make -i test`, `make -i test-native`) with
  `VERGC_FF=1 VERGC_CHECK_HEAP=1 VERGC_CHECK_NURSERY=1`, then `VERGC_FF=1`
  alone, then `VERGC_FF=0`:
  - All pass, except bytecode `no_scan` in mode 1 (its `Gc.finalise`,
    refused, as in D4).
  - The differential tests' `REQUIRE_MID_SWEEP`, `REQUIRE_MID_MARK` and
    `REQUIRE_MARKS_ENDED` checks pass, so the cycles really ran in slices
    through `sliceg` and `sweep_rt`.  For example, `write_barrier`
    bytecode, with `VERGC_SLICE_MIN_WORDS=64 MINOR_HEAP_WORDS=32768`, ran
    72 cycles with 923 mark slices and 3012 sweep slices.
  - The block-map check made 61,786,225 lookups (bytecode) and 47,227,475
    (native), with no failure.
- **The OCaml testsuite**, incremental, `VERGC_FF=1`, compared with
  `ci/expected-failures.txt` and `ci/expected-failures-incremental.txt`:
  2912 passed, 77 failed (60 expected, 17 new), 41 skipped, 3141
  considered.
  - The 17 new failures are the same 9 tests as in D4's stw run, each
    stopped by the refusal (checked in each test's output).
  - The 6 expected failures that passed are the same as in stw.
- **A build pitfall, now handled.** `ci/build-verified-toolchain.sh` does not relink the
  native tools (`ocamltest`, `ocamlopt.opt`, `ocamlc.opt`, `tools/*.opt`)
  when only the runtime library changes.  The first incremental run
  therefore ran D4's `ocamltest`, which refused incremental mode, and the
  run considered 0 tests.  Those tools were deleted and rebuilt, and the
  rebuilt tools were checked for the old code before the run counted here.
  D4's stw run is not affected: its tools held D4's final code, and every
  test program links the current runtime.

**D6 done (2026-12-16): benchmarks.**  No code changed.  The measurements
show no bug: every output equals stock's.  They do show costs over the 5%
rule, described below with their causes, for a decision.

**Method.**
- The 16 programs, sources, heaps and arguments of pgc-pages-rt's
  `tools/pages-bench.py` (livegraph at 32 M words, as in pinc's campaign
  c5), native only.  Sandmark is at commit 5605805, from pgc-parmark-proto.
- Configurations:
  - stock (the reference);
  - this tree's runtime with `VERGC_FF=0` and `VERGC_FF=1`, each in stw and
    in incremental: ff0-stw, ff1-stw, ff0-inc, ff1-inc.
  - ff0 is akhil's path, ff1 is FFGen's wrappers.  Both are first-fit, the
    same allocator.
- 3 interleaved runs, the order reversed on the middle run; medians.
- Each run started on AC power, at a 1-minute load below 3.5; all 240 runs
  were on AC.  Load at start: min 2.17, median 2.84, max 3.50.
- The driver is a copy of `pages-bench.py` with these configurations (in
  the session's scratchpad, not in the tree).
- Measures:
  - wall time, taken by the driver;
  - peak RSS, the child's `ru_maxrss`;
  - GC time and minor pauses from the runtime's timers
    (`VERGC_MAJOR_STATS=1`).
  - No tool attached to a process.
- **Outputs: 240 of 240 runs exited 0 with stock's output** (markbench's
  timing line masked; minilight's image compared).

Run time, s (medians):

| Program | stock | ff0-stw | ff1-stw | ff0-inc | ff1-inc |
|---|---|---|---|---|---|
| hamming | 0.10 | 0.21 | 0.20 | 0.21 | 0.25 |
| bt16 | 8.67 | 12.68 | 13.17 | 13.46 | 14.25 |
| bt18 | 44.99 | 63.58 | 64.29 | 68.18 | 68.39 |
| livemap | 3.52 | 16.16 | 16.22 | 20.29 | 20.68 |
| livegraph | 2.65 | 2.70 | 2.91 | 4.73 | 5.14 |
| markbench | 4.75 | 17.66 | 18.70 | 18.38 | 19.88 |
| minilight | 0.94 | 2.02 | 2.05 | 1.93 | 2.09 |
| bdd | 3.73 | 7.36 | 8.26 | 7.29 | 8.45 |
| fft | 2.66 | 4.37 | 6.15 | 5.03 | 6.86 |
| kb | 2.58 | 3.97 | 4.21 | 3.90 | 4.13 |
| kb_no_exc | 1.41 | 2.08 | 2.24 | 2.01 | 2.16 |
| game_of_life | 1.98 | 2.04 | 2.04 | 2.02 | 2.05 |
| sequence_cps | 1.07 | 4.53 | 6.04 | 4.35 | 5.97 |
| alloc | 0.48 | 2.14 | 2.22 | 2.14 | 2.20 |
| durand-kerner-aberth | 0.38 | 1.16 | 1.36 | 1.08 | 1.23 |
| stress | 0.31 | 0.72 | 1.52 | 0.72 | 1.50 |

GC time, s (minor and major; not measured for stock), and ff1 / ff0:

| Program | ff0-stw | ff1-stw | ratio | ff0-inc | ff1-inc | ratio |
|---|---|---|---|---|---|---|
| hamming | 0.153 | 0.157 | 1.02 | 0.169 | 0.210 | **1.24** |
| bt16 | 11.01 | 11.81 | **1.07** | 11.90 | 12.67 | **1.06** |
| bt18 | 57.25 | 58.08 | 1.01 | 60.44 | 60.96 | 1.01 |
| livemap | 14.06 | 14.27 | 1.02 | 18.41 | 18.61 | 1.01 |
| livegraph | 1.049 | 1.166 | **1.11** | 3.227 | 3.327 | 1.03 |
| markbench | 17.44 | 18.17 | 1.04 | 18.57 | 19.92 | **1.07** |
| minilight | 0.934 | 1.026 | **1.10** | 0.915 | 1.059 | **1.16** |
| bdd | 2.738 | 2.976 | **1.09** | 2.750 | 3.128 | **1.14** |
| fft | 2.836 | 3.254 | **1.15** | 3.397 | 3.953 | **1.16** |
| kb | 1.645 | 1.892 | **1.15** | 1.599 | 1.809 | **1.13** |
| kb_no_exc | 0.944 | 1.117 | **1.18** | 0.889 | 1.038 | **1.17** |
| game_of_life | 0.003 | 0.003 | 0.92 | 0.000 | 0.003 | (3 ms) |
| sequence_cps | 3.139 | 3.919 | **1.25** | 2.965 | 3.786 | **1.28** |
| alloc | 1.573 | 1.676 | **1.07** | 1.583 | 1.644 | 1.04 |
| durand-kerner-aberth | 0.725 | 0.952 | **1.31** | 0.670 | 0.812 | **1.21** |
| stress | 0.289 | 0.350 | **1.21** | 0.287 | 0.339 | **1.18** |

Mean minor collection, µs (minor collections in ff1-stw):

| Program | ff0-stw | ff1-stw | ff0-inc | ff1-inc | minors |
|---|---|---|---|---|---|
| hamming | 2812 | 2843 | 2710 | 3229 | 28 |
| bt16 | 1097 | 1197 | 1106 | 1197 | 7531 |
| bt18 | 1248 | 1278 | 1294 | 1308 | 34570 |
| livemap | 19634 | 19950 | 25312 | 25569 | 658 |
| livegraph | 2983 | 4029 | 3057 | 4070 | 139 |
| markbench | 4066 | 4575 | 4114 | 4810 | 382 |
| minilight | 575 | 630 | 563 | 647 | 1601 |
| bdd | 578 | 629 | 582 | 661 | 4676 |
| fft | 2078 | 2477 | 2088 | 2583 | 991 |
| kb | 839 | 920 | 845 | 923 | 1529 |
| kb_no_exc | 1173 | 1254 | 1128 | 1256 | 561 |
| game_of_life | – | – | 42 | 60 | 0 |
| sequence_cps | 520 | 562 | 517 | 592 | 4797 |
| alloc | 515 | 548 | 519 | 538 | 3050 |
| durand-kerner-aberth | 555 | 606 | 552 | 599 | 914 |
| stress | 591 | 710 | 587 | 691 | 478 |

Peak memory (max RSS), MB:

| Program | stock | ff0-stw | ff1-stw | ff0-inc | ff1-inc |
|---|---|---|---|---|---|
| hamming | 32 | 49 | 51 | 47 | 49 |
| bt16 | 536 | 529 | 546 | 527 | 544 |
| bt18 | 2253 | 3930 | 4298 | 4167 | 4296 |
| livemap | 191 | 203 | 210 | 201 | 208 |
| livegraph | 152 | 203 | 209 | 201 | 207 |
| markbench | 798 | 838 | 864 | 836 | 861 |
| minilight | 10 | 17 | 17 | 15 | 15 |
| bdd | 19 | 32 | 34 | 30 | 31 |
| fft | 172 | 915 | 943 | 913 | 941 |
| kb | 8 | 42 | 44 | 40 | 41 |
| kb_no_exc | 9 | 42 | 43 | 40 | 41 |
| game_of_life | 17 | 18 | 21 | 18 | 25 |
| sequence_cps | 3 | 11 | 12 | 9 | 9 |
| alloc | 3 | 9 | 9 | 7 | 7 |
| durand-kerner-aberth | 3 | 15 | 16 | 13 | 14 |
| stress | 7 | 14 | 15 | 12 | 13 |

ff1's extra peak memory includes the block map: heap/32 bytes, resident
only where the heap is used (at most 128 MB for bt18's 4 GB heap).

**The 5% rule (GC time, ff1 over ff0).**  Within the rule:
- in both modes: bt18 and livemap;
- in stw only: hamming and markbench;
- in incremental only: livegraph and alloc;
- game_of_life in both modes.  It spends 3 ms in the GC; its incremental
  ratio is 0.000 s against 0.003 s.

It is broken in stw by bt16, livegraph, minilight, bdd, fft, kb, kb_no_exc,
sequence_cps, alloc, durand-kerner-aberth and stress.  In incremental it is
broken by hamming, bt16, markbench, minilight, bdd, fft, kb, kb_no_exc,
sequence_cps, durand-kerner-aberth and stress.

The runtime's timers split each excess into two parts, both found by
measurement:

1. **About 0.54 ms more per cycle start or full collection.**
   - Examples: sequence_cps stw full collections take 0.642 s → 1.216 s
     over 929 of them; inc starts take 0.001 s → 0.388 s over 728; kb,
     0.074 s over 134 starts; durand-kerner-aberth, 0.084 s over 155.
   - Cause: three passes over the 2 MB forwarding array (`fsz` = nursery
     words).
     - `start_rt` runs a minor collection of the empty nursery, whose
       `zero_fwd` zeroes the whole array (about 100 µs here, measured out
       of cache).
     - The bridge saves and restores the array around it, two `memcpy`s
       (about 213 µs each), so that `promoted_words` can count.
   - This is most of the excess for:
     - sequence_cps: 0.57 of 0.78 s (stw), 0.39 of 0.82 s (inc);
     - durand-kerner-aberth: 0.18 of 0.23 s (stw);
     - kb and kb_no_exc: about half.
   - Bridge-only fixes would save the two copies.  The incremental start
     needs no save, since `promoted_words` has already run.  A full
     collection can count before `full_rt`.  The `zero_fwd` of the empty
     minor collection is FFGen's: removing it means a start without a minor
     collection when the nursery is empty, a change to FFGen.
2. **Slower minor collections**, from 30 µs each (bt18) up to 1050 µs
   (livegraph).
   - About 30–50 µs a collection is fixed, out of FFGen's and the bridge's
     own passes.  `do_minor_gc_core` zeroes the array; `minor_run` zeroes
     it again (`zero_fwd`); and the bridge scans it once more to record the
     promoted blocks (`ff_record_promoted`).  These passes find the array
     in cache, so they cost much less than the out-of-cache figures above.
   - The rest grows with what is promoted (livegraph +1050 µs, markbench
     +510, fft +400, stress +120 per collection).  The likely cause is
     recording each promoted block in the block map (a few random accesses
     to the bitmap and card table, 4 MB each for livegraph's heap).
     FFMinor's own promotion code may add to it; separating the two needs
     timers, which is a code change.
   - Bridge-only fixes:
     - skip `do_minor_gc_core`'s `memset` in ff mode, since `minor_run`
       zeroes;
     - merge `ff_record_promoted` with `promoted_words` into one pass.
   - The second `count_young`/`fill_roots` pass in `minor_run` (pinc
     §18.28's `gather_roots`) would be an FFGen change.

**Barrier cost (`writeg`).**  It is mutator time, outside the GC timers;
the rule above does not cover it, but the run time shows it.
- Barrier writes into the major heap per program, counted with
  `VERGC_CHECK_HEAP=1`, ff1-stw:
  - fft 47.2 M, sequence_cps 28.6 M, stress 25.0 M, bdd 22.6 M,
    markbench 11.0 M, livegraph 6.0 M;
  - game_of_life 1.0 M, livemap 1.0 M, minilight 0.1 M;
  - hamming, durand-kerner-aberth: a few thousand or fewer;
  - none in bt16, kb, kb_no_exc and alloc.
- The extra mutator time, (run − GC) of ff1-stw minus ff0-stw, divided by
  those writes, is steady:
  - stress 0.74 s / 25.0 M = 29.5 ns;
  - fft 1.36 s / 47.2 M = 28.9 ns;
  - sequence_cps 0.73 s / 28.6 M = 25.5 ns;
  - bdd 0.66 s / 22.6 M = 29 ns;
  - markbench 0.32 s / 11.0 M = 29 ns.
  So about 29 ns per write is FFGen's barrier over `modify_field`.
- The disassembly of `vergc_ff_write` (`-O2 -flto`) shows two `rep movsq`
  block copies on each write before the out-of-line call to
  `GC_Impl_FFGen_writeg`:
  - one copies `gc_gen_heap` (120 bytes) into `ff_gcs()`'s local;
  - one copies the 144-byte `gcs` onto the stack for the by-value
    argument.
- A microbenchmark of exactly that call shape, with the same flags, 25 M
  calls, 3 repetitions: 23.4 ns a call by value, against 1.35 ns by
  pointer.  **About 22 ns a write is the struct copies**, three quarters of
  the barrier's extra.
  - `rep movsq` has a high start-up cost on this x86_64 CPU.
- So a by-reference `writeg` would save about 0.55 s of stress's 1.52 s
  (ff1-stw), 1.0 s of fft's 6.15 s, 0.63 s of sequence_cps's 6.04 s and
  0.50 s of bdd's 8.26 s.
- **Recommendation:** a by-reference form of `writeg`.  The 12-15
  decision was to make one if the barrier broke the 5% rule.  The barrier
  is not GC time, but it costs up to 2.1x in run time (stress) and 22 ns a
  write is only the copy.  `alloc_rt` has the same call shape; its cost was
  not measured.  This is an FFGen change and needs approval.
  - A bridge-only partial step would keep one persistent `gcs`, updated
    whenever `gc_gen_heap` or the table changes, which saves the first
    copy (about 11 ns).
  - The remaining ~7 ns a write is the block-map lookup and the call.

**Final route D round (2026-12-18, on a92d65fb).**  This is the same
method and driver as D6, on the committed tree after every later step in
this section: the bridge fixes, the no-scan skip, the FFGen checkpoint and
Fix B.
- The 16 programs, native, interleaved, `VERGC_FF=0` (ff0) and
  `VERGC_FF=1` (ff1), stw and incremental.
- 3 runs each, markbench 5: 200 runs.
- All 200 exit 0 with stock's output.
- All ran on AC power.  Load at each start: min 1.95, median 2.83,
  max 3.49.
- The major collections are equal in every pair except
  durand-kerner-aberth stw (290 against 295).

GC time, median seconds, ratio ff1/ff0, and run time, median seconds:

| Program | stw ff0 GC | stw ff1 GC | ratio | inc ff0 GC | inc ff1 GC | ratio | stw ff0 run | stw ff1 run | inc ff0 run | inc ff1 run |
|---|---|---|---|---|---|---|---|---|---|---|
| hamming | 0.138 | 0.140 | 1.01 | 0.165 | 0.170 | 1.03 | 0.19 | 0.18 | 0.20 | 0.21 |
| bt16 | 11.27 | 10.48 | 0.93 | 11.49 | 11.13 | 0.97 | 12.60 | 11.82 | 13.00 | 12.64 |
| bt18 | 56.11 | 52.97 | 0.94 | 57.47 | 55.69 | 0.97 | 62.29 | 59.06 | 64.86 | 63.28 |
| livemap | 14.16 | 14.35 | 1.01 | 18.30 | 18.16 | 0.99 | 16.09 | 16.25 | 20.17 | 20.18 |
| livegraph | 1.071 | 1.010 | 0.94 | 3.230 | 2.941 | 0.91 | 2.54 | 2.62 | 4.75 | 4.64 |
| markbench | 15.06 | 17.34 | **1.15** | 16.30 | 16.46 | 1.01 | 15.26 | 17.62 | 16.18 | 16.40 |
| minilight | 0.718 | 0.502 | 0.70 | 0.730 | 0.536 | 0.73 | 1.60 | 1.38 | 1.62 | 1.43 |
| bdd | 2.306 | 1.565 | 0.68 | 2.277 | 1.562 | 0.69 | 6.63 | 5.58 | 6.18 | 5.54 |
| fft | 2.479 | 2.403 | 0.97 | 2.975 | 2.886 | 0.97 | 3.88 | 4.20 | 4.44 | 4.70 |
| kb | 1.343 | 1.142 | 0.85 | 1.328 | 1.116 | 0.84 | 3.43 | 3.24 | 3.43 | 3.24 |
| kb_no_exc | 0.776 | 0.733 | 0.94 | 0.762 | 0.731 | 0.96 | 1.81 | 1.77 | 1.86 | 1.77 |
| game_of_life | 0.003 | 0.003 | n/a | 0.000 | 0.001 | n/a | 1.85 | 1.84 | 1.84 | 1.87 |
| sequence_cps | 2.577 | 1.851 | 0.72 | 2.537 | 1.799 | 0.71 | 3.87 | 3.24 | 3.90 | 3.21 |
| alloc | 1.229 | 0.918 | 0.75 | 1.244 | 0.867 | 0.70 | 1.69 | 1.40 | 1.70 | 1.32 |
| durand-kerner-aberth | 0.588 | 0.447 | 0.76 | 0.537 | 0.411 | 0.77 | 0.98 | 0.82 | 0.90 | 0.77 |
| stress | 0.244 | 0.151 | 0.62 | 0.242 | 0.160 | 0.66 | 0.65 | 0.72 | 0.64 | 0.74 |

**The 5% rule (GC time, ff1 over ff0).**
- **Over the rule: markbench stw, 1.15.**
  - Every ff1 run (17.04–17.70 s) is slower than every ff0 run
    (15.00–15.31 s).
  - Known cause: cause (a) of "markbench's major gap" below.  ff1 starts
    each cycle from the program's major roots (about 57), where mode 0
    also darkens the targets of the remembered slots.  Marking then visits
    the list cells in a costlier order.
  - The fix for it (Fix A) is not applied: it would pass `start_rt`
    values that are not roots of the program.
  - Since Fix B, both modes run the same cycles, so the cost shows in
    full.
- game_of_life spends 0–3 ms in the GC, so it has no ratio.
- **Every other program is within the rule in both modes**, most of them
  below 1.  Mode 0's glue zeroes and scans the whole forwarding array at
  each minor collection; `VERGC_FF=1` does so only over the window.
- **Run time:**
  - ff1 is slower on fft (1.08 stw, 1.06 incremental) and stress (1.11,
    1.16), and on livegraph stw (1.03).
  - These programs write many major fields.  What remains there is the
    bridge's block-map lookup and FFGen's barrier, as at the FFGen
    checkpoint.
  - That time is outside GC time, so the rule does not cover it.

**Open points after D6:**
1. Approve, or not, the FFGen changes the measurements call for:
   - a by-reference `writeg` (and perhaps `alloc_rt`, not measured);
   - a cycle start without the empty minor collection's `zero_fwd`;
   - `gather_roots`' single pass in `minor_run`.
2. (Done, below.)  The bridge-only fixes above: no fa save and restore; no
   second `memset`; one pass for `promoted_words` and
   `ff_record_promoted`; one persistent `gcs`.  Then measure again.
3. Timers to separate the block map's recording from FFMinor's own
   promotion cost, if the per-promoted-block excess remains after 2.  (It
   does: see below.)
4. No change is needed in the expected-failure lists: the 9 refused tests
   fail only with `VERGC_FF=1`, whose testsuite run is not in CI.

**Bridge fixes done (2026-12-16).**  The bridge-only fixes of open point 2,
in `ff_bridge.c` and `alloc_gen.c` only.  No F* change, and nothing changes
with `VERGC_FF=0`.
- **No forwarding-array save and restore.**  `ff_record_promoted` now
  counts the words promoted in the pass that records the promoted blocks in
  the block map, right after `minor_rt`, before anything sweeps.  It
  returns the count to `alloc_gen.c` (`vergc_ff_minor`'s and
  `vergc_ff_full`'s new `promoted` argument), which uses it instead of
  `promoted_words` with `VERGC_FF=1`.  So nothing reads the forwarding
  array after `start_rt`'s or `full_rt`'s empty minor collection, and
  `ff_start` no longer copies it out and back.  `do_full_gc_stw` also skips
  its copy of the nursery (`minor_snapshot`) in this mode.
- **No second zeroing.**  With `VERGC_FF=1`, `alloc_gen.c` no longer
  `memset`s the forwarding array before a minor or full collection:
  `minor_rt` zeroes it (`TopMinor.zero_fwd`).  `zero_fwd` zeroes `fsz`
  entries, which is the nursery or native code's window in words
  (`krmlinit_globals` resets it when the window opens and closes).  The
  bridge's scan reads only those entries, so a stale entry beyond `fsz`
  from an earlier, larger window is never read.
- **One persistent `gcs`.**  `ff_c` holds the state the wrappers take.
  `gh` is a copy of `gc_gen_heap`, refreshed by `vergc_ff_sync_heap`: at
  start-up and when `native_window_open` or `native_window_close` changes
  it.  Those are the only writes to `gc_gen_heap` after `ensure_heap`.
  `tb` and `tcap` come from `grow_rt`'s result.  Every call now passes
  `ff_c`, so a write makes one struct copy (the by-value argument) instead
  of two.  With `VERGC_CHECK_HEAP=1`, every write checks that `ff_c.gh`
  equals `gc_gen_heap` (trusted glue, like the block map).

*Integration tests*, under `caffeinate -i` on AC: `make -i test` and
`test-native` in stw and incremental, each in mode 1 with
`VERGC_CHECK_HEAP=1 VERGC_CHECK_NURSERY=1`, mode 1, and mode 0.
- Every program passes except bytecode `no_scan` with `VERGC_FF=1`, which
  is the finaliser refusal, as at D4 and D5.
- The incremental logs are identical to D5's, apart from addresses.
- The block-map lookups checked (with the `gcs` check alongside) are as at
  D4 and D5:
  - stw: 20,433,108 bytecode, 15,677,700 native;
  - incremental: 61,786,225 bytecode, 47,227,475 native.

*Benchmarks*, same method and driver as D6: the 16 programs, native, 3
interleaved runs, the four setups.
- 192 runs, all with stock's output, all on AC power.
- Load at each start: min 2.32, median 2.87, max 3.50.
- Run 2 had load spikes: bdd and stress are noisy there, in both modes.
  The medians below hold, and `VERGC_FF=0` (unchanged code) agrees with
  D6.

GC time, median seconds, and ratio ff1/ff0 (D6's ratio in brackets):

| Program | stw ff0 | stw ff1 | ratio (D6) | inc ff0 | inc ff1 | ratio (D6) |
|---|---|---|---|---|---|---|
| hamming | 0.148 | 0.146 | 0.98 (1.02) | 0.174 | 0.172 | 0.99 (1.24) |
| bt16 | 11.40 | 10.74 | 0.94 (1.07) | 12.57 | 12.02 | 0.96 (1.06) |
| bt18 | 64.73 | 57.63 | 0.89 (1.01) | 59.84 | 58.19 | 0.97 (1.01) |
| livemap | 15.86 | 15.84 | 1.00 (1.02) | 20.69 | 20.94 | 1.01 (1.01) |
| livegraph | 1.128 | 1.225 | **1.09** (1.11) | 3.487 | 3.552 | 1.02 (1.03) |
| markbench | 17.67 | 17.96 | 1.02 (1.04) | 18.70 | 19.70 | **1.05** (1.07) |
| minilight | 0.962 | 0.708 | 0.74 (1.10) | 0.925 | 0.732 | 0.79 (1.16) |
| bdd | 2.741 | 2.070 | 0.76 (1.09) | 2.747 | 2.128 | 0.77 (1.14) |
| fft | 2.856 | 3.061 | **1.07** (1.15) | 3.398 | 3.686 | **1.08** (1.16) |
| kb | 1.623 | 1.430 | 0.88 (1.15) | 1.592 | 1.426 | 0.90 (1.13) |
| kb_no_exc | 0.936 | 0.864 | 0.92 (1.18) | 0.906 | 0.845 | 0.93 (1.17) |
| game_of_life | 0.003 | 0.003 | 0.95 (0.92) | 0.000 | 0.002 | n/a |
| sequence_cps | 3.146 | 2.430 | 0.77 (1.25) | 2.998 | 2.424 | 0.81 (1.28) |
| alloc | 1.567 | 1.134 | 0.72 (1.07) | 1.588 | 1.128 | 0.71 (1.04) |
| durand-kerner-aberth | 0.738 | 0.593 | 0.80 (1.31) | 0.692 | 0.586 | 0.85 (1.21) |
| stress | 0.289 | 0.228 | 0.79 (1.21) | 0.286 | 0.249 | 0.87 (1.18) |

Mean minor collection (µs, median of runs), stw ff0 / ff1, incremental
ff0 / ff1:
- livegraph 3303 / 4289, 3362 / 4312;
- markbench 4064 / 4285, 4139 / 4343;
- fft 2108 / 2300, 2106 / 2333;
- bt18 1434 / 1235, 1276 / 1223;
- the small-heap programs about 130–150 µs faster with `VERGC_FF=1`
  (e.g. sequence_cps 522 / 384, stress 590 / 465).

Peak memory is unchanged from D6: `VERGC_FF=1` is 0–12% higher on the large
heaps (bt18 4294 MB against 3823), and lower on the small ones.

- **The 5% rule now breaks on three programs:**
  - livegraph, stw (1.09);
  - fft, both modes (1.07, 1.08);
  - markbench, incremental (1.053, on the edge).
  - game_of_life, incremental, spends 2 ms in the GC: no ratio.
  - The cycle-start cost (cause 1 of D6) is gone: sequence_cps,
    durand-kerner-aberth, kb and kb_no_exc are now 8–23% *faster* than
    `VERGC_FF=0`.
- **Why `VERGC_FF=1` is now often faster than `VERGC_FF=0`.**  Mode 0's
  glue still `memset`s all of the forwarding array, `queue_size_sz` (the
  whole nursery, 2 MB), before every minor collection, and scans all of it
  for `promoted_words`.  `VERGC_FF=1` zeroes and scans only `fsz` entries,
  which in native code is the window that holds the blocks.  That is the
  130–150 µs a minor collection on the small-heap programs.  It is a cost
  of mode 0's glue, not of `minor_collect`.  The same narrowing in mode 0
  would make this comparison fair again, but that is outside this
  checkpoint.
- **The remaining cause is D6's cause 2:** minor collections that cost
  more in proportion to what they promote.  Examples: livegraph +990 µs per
  minor collection, markbench +210, fft +200.  These programs promote a lot
  each minor collection: large live graphs, and fft's arrays.
  - The candidates are the block map's recording of each promoted block
    (`bm_record_hdr`, which clears the block's bits and writes its cards),
    and FFMinor's own copy and scan.
  - Separating the two needs timers around `ff_record_promoted` (open
    point 3).
  - If it is the block map, a cheaper recording is possible inside the
    bridge: set the header bit only, and clear bits lazily at lookup.
- **Barrier.**  The extra mutator time a major-heap write, (run − GC time)
  ff1 − ff0 over the D6 write counts, is about 18–20 ns:
  - fft 18.8 ns (stw) and 17.9 ns (incremental), against 27.8 and 27.3 at
    D6;
  - stress 19.7 ns (incremental), against 29 at D6;
  - sequence_cps 13.6 and 16.3 ns, against 25.4 and 27.4.
  - The persistent `gcs` saved the ~11 ns the D6 microbenchmark predicted
    for the first copy.
  - The second copy, the by-value argument of `writeg`, remains: about
    11 ns of the 18–20.
- **stress's run time**, median seconds:
  - stw: ff0 1.06, ff1 1.16 (D6: 0.72, 1.52).  ff0's median here is noisy:
    its runs were 1.06, 0.72 and 1.25, against D6's 0.72.
  - incremental: ff0 0.73, ff1 1.18 (D6: 0.72, 1.50).
  - So `VERGC_FF=1` is still about 1.6x `VERGC_FF=0`'s run time on stress.
    About half of the remaining excess is the struct copy in `writeg`'s
    argument.

**Open points after the bridge fixes:**
1. The FFGen changes still stand, for approval:
   - a by-reference `writeg`, which removes the remaining ~11 ns a write
     (and perhaps `alloc_rt`);
   - `zero_fwd` and `gather_roots`' passes.  They now cost little: the
     cycle start no longer shows in GC time.
2. (Done, below.)  Timers around `ff_record_promoted` and `minor_rt`, to
   tell the block map's cost from FFMinor's on livegraph, fft and
   markbench.  Then, if it is the block map, a cheaper recording in the
   bridge.
3. Mode 0's glue zeroes and scans the whole forwarding array.  This makes
   the ratios above flatter than a comparison of the collectors alone.
   Narrowing it to the window, as FFGen does, is outside route D; it is
   for the user to decide.

**Minor-collection timers (2026-12-16).**  C only, in `alloc_gen.c` and
`ff_bridge.c`, and only with `VERGC_MAJOR_STATS=1`.  No F* change.
- `alloc_gen.c` prints `vergc-minor-split:`, in both modes.  It gives the
  mean of each phase of `do_minor_gc_core`, timed lap by lap:
  - `begin`, `roots` (root gathering, with `caml_ref_table`'s slots),
    `zero` (mode 0's `memset`), `collect` (`minor_collect` or
    `vergc_ff_minor`), `count` (`promoted_words`), `writeback` and `end`;
  - the words promoted a collection.
- `ff_bridge.c` prints `vergc-ff-minor:`, with `VERGC_FF=1`.  It splits
  `vergc_ff_minor` into:
  - `select` (the young roots), `minor_rt`, `writeback`, and `record`
    (`ff_record_promoted`);
  - with `fsz`, the blocks recorded, the remembered table's entries at
    the call, and how many recorded blocks are no-scan.
- Runs: livegraph, fft and markbench, stw and incremental, `VERGC_FF=0`
  and `1`, native, 3 interleaved runs.  All 36 had stock's output, on AC
  power, with the load at 2.80–3.44.  The new counters (table, no-scan)
  came from one more run per program.  The timers' cost does not show: GC
  times equal the bridge-fix campaign's.

To compare like with like, mode 0's collector is its `roots` minus mode
1's `roots`, plus `zero`, `collect` and `writeback`.  The subtraction is
there because mode 0 gathers `caml_ref_table`'s slots as roots, whereas
`VERGC_FF=1` keeps them in FFGen's table, which `minor_rt` reads.  Medians,
µs a minor collection, `VERGC_FF=0` → `1`:

| Program | Minor collection | Collector (→ `minor_rt`) | `count` → `record` | Blocks | Of which no-scan | Table |
|---|---|---|---|---|---|---|
| livegraph stw | 3388 → 4129 (+742) | 3197 → 3665 (+469) | 176 → 400 (+224) | 40,519 | 13,410 | 40,518 |
| livegraph inc | 3542 → 4224 (+682) | 3350 → 3791 (+442) | 178 → 417 (+239) | 40,798 | | |
| fft stw | 1977 → 2162 (+184) | 1833 → 1782 (−50) | 126 → 359 (+233) | 44,511 | 44,511 | 44,510 |
| fft inc | 1983 → 2212 (+228) | 1833 → 1823 (−10) | 131 → 368 (+237) | 44,555 | | |
| markbench stw | 3998 → 4049 (+51) | 3733 → 3360 (−373) | 245 → 616 (+371) | 53,019 | 0 | 3,627 |
| markbench inc | 3859 → 4125 (+266) | 3618 → 3492 (−126) | 222 → 612 (+390) | 53,153 | | |

The GC time by kind (seconds, median, from the runtime's pause timers)
shows where each program's excess lies:
- livegraph, stw: minor +0.093, full −0.021.
- fft: minor +0.18 (stw) and +0.23 (incremental); the major parts are
  within ±0.05.
- markbench, incremental: minor +0.10, mark +0.45, sweep +0.08,
  finish +0.14, full +0.22.  In stw: minor +0.02, full +0.15.

**What causes the excess.**
1. **The block map's recording (bridge, trusted glue): fft's whole minor
   excess, and about a third of livegraph's.**
   - `record` costs 8–12 ns a promoted block, against `promoted_words`'
     3–5 ns.  Both scan the `fsz` forwarding entries and read each copy's
     header.  The extra 5–7 ns is `bm_record_hdr`'s writes to the bit map
     and the cards.
   - It is +220 to +390 µs a minor collection on all three programs.  On
     fft it is all of the excess: `minor_rt` is as fast as mode 0's
     collector there.
2. **FFGen's minor collection (`minor_rt`) on livegraph: about two
   thirds of its excess,** +440 to +470 µs (14%) over mode 0's collector.
   - It is not `minor_rt` in general: on fft it equals mode 0's, and on
     markbench it is 3–10% faster.
   - livegraph combines a large remembered table (40 K entries a
     collection) with promoted blocks that are mostly scannable.  fft has
     the table but only floats; markbench has scannable blocks but a small
     table.
   - FFGen's `minor_run` reads the table in `count_young` and
     `fill_roots`, then again in the promotion.  That extra pass is the
     likely part.  Splitting `minor_rt` further needs timers inside the
     extracted FFMinor C, which this checkpoint did not touch.
3. **markbench's incremental excess is not in its minor collections.**  It
   is FFGen's marking: `sliceg` +13% (0.45 s), the finish +0.14 s and the
   full collections +0.22 s.  Its minor collections cost only +0.10 s,
   all of it the block map, partly offset by a faster `minor_rt`.

**What would fix it.**
- **Bridge change, for the block map.** Do not record promoted no-scan
  blocks (tag ≥ `No_scan_tag`).
  - `caml_modify` and `caml_initialize` never write a no-scan block, so
    `writeg` never asks for one.
  - The lookup for a scannable block stays right: its header bit is set
    and its fields' bits are clear when it is recorded.  Its cards point
    to it until it dies.  An unrecorded no-scan block writes neither.
    Stale bits left inside an unrecorded block would mislead only a lookup
    of that block's own fields, which `VERGC_CHECK_HEAP=1` would catch.
  - The trust this adds: the runtime does not `caml_modify` a no-scan
    block, for example through `Obj.set_field` on a float array.  That
    would already be a misuse in stock OCaml.
  - Expected effect: fft's +230 µs removed (all its blocks are no-scan);
    about a third of livegraph's recording.  markbench is unchanged (no
    no-scan blocks).
  - What is left of the recording, ~6 ns a scannable block, could be cut
    further only by a different map.  An example is a sorted side table
    built at lookup, but lookups (6–47 M a run) outnumber promotions.
- **FFGen change, for livegraph's `minor_rt`.**  `gather_roots`' single
  pass over the remembered table in `minor_run` (pinc §18.28), as already
  listed.  To confirm first: timers in the extracted FFMinor around
  `count_young`, `fill_roots` and the promotion.
- **FFGen change, for markbench's marking.**  Profiling FFGen's
  `mark_slice` against mode 0's `mark_slice_at` is a separate item.

**No-scan blocks not recorded (2026-12-16).**  A bridge change, in
`ff_bridge.c` only.  No F* change, and nothing changes with `VERGC_FF=0`.
- `ff_record_promoted` still counts every promoted copy's words.  It no
  longer records a copy whose tag is `No_scan_tag` or more in the block
  map.
- The trusted list above gains one item: no write to a no-scan block.
- Why lookups stay right.  For a recorded block alive in the heap, its
  bit, its fields' bits and its cards change only when a block whose
  header or fields lie in its range is recorded, and none can while it
  lives.  An unrecorded no-scan copy writes nothing in the map.  Stale bits
  left inside its range could mislead only a lookup of its own fields,
  which the rule rules out.
- `alloc_rt`'s blocks are still all recorded, no-scan or not.  `intern.c`'s
  outer block is among them, so the header-chain walk is unchanged.
- `VERGC_CHECK_HEAP=1` adds two checks to every lookup, both fatal:
  - the block found has its header's bit set (a recorded block);
  - its tag is below `No_scan_tag`.
- The `vergc-ff-minor:` statistics now count `blocks` (recorded) and
  `noscan` (promoted, not recorded) separately.

*Integration tests*, under `caffeinate -i` on AC: stw and incremental, each
in mode 1 with `VERGC_CHECK_HEAP=1 VERGC_CHECK_NURSERY=1`, mode 1, and mode
0, bytecode and native.
- Every program passes, except bytecode `no_scan` with `VERGC_FF=1`: the
  finaliser refusal, as before.
- The lookups checked, now with the two new checks, are the same counts as
  before, with no failure:
  - stw: 20,433,108 bytecode, 15,677,700 native;
  - incremental: 61,786,225 bytecode, 47,227,475 native.
- The logs equal the previous run's, apart from addresses and the
  `vergc-minor-split:` and `vergc-ff-minor:` lines.  Some tests set
  `VERGC_MAJOR_STATS`.

*Benchmarks*: livegraph, fft and markbench, `VERGC_FF=0` and `1`, stw and
incremental, native, 3 interleaved runs.
- All 36 runs had stock's output, on AC power, with the load at
  2.15–3.20.
- The machine ran faster than in the timer campaign: `VERGC_FF=0`'s GC
  times are 5–15% lower in both modes.  So only ratios within one campaign
  compare.

| Program | GC ff0 (s) | GC ff1 (s) | Ratio | Timer campaign | Minor (µs) ff0 → ff1 | `record` (µs) | Blocks recorded / no-scan |
|---|---|---|---|---|---|---|---|
| livegraph stw | 1.036 | 1.089 | **1.051** | 1.073 | 3040 → 3779 | 302 (was 400) | 27,109 / 13,410 |
| livegraph inc | 3.098 | 3.176 | 1.025 | 1.010 | 3022 → 3866 | 321 (was 417) | 27,295 / 13,503 |
| fft stw | 2.543 | 2.519 | 0.991 | 1.068 | 1855 → 1840 | 134 (was 359) | 0 / 44,511 |
| fft inc | 3.035 | 3.048 | 1.004 | 1.092 | 1866 → 1848 | 135 (was 368) | 0 / 44,555 |
| markbench stw | 14.94 | 15.81 | **1.058** | 1.023 | 3536 → 3680 | 575 (was 616) | 53,019 / 0 |
| markbench inc | 16.04 | 17.14 | **1.069** | 1.052 | 3632 → 3918 | 586 (was 612) | 53,153 / 0 |

- **fft now meets the rule in both modes** (0.99, 1.00).  Its minor
  collections are as fast as mode 0's.  `record` is now only the scan of the
  forwarding entries, about what mode 0's `promoted_words` costs.
- **livegraph:** incremental 1.025, within the rule.  stw is 1.051, just
  over.
  - `record` fell by a quarter: a third of its promoted blocks are no-scan.
  - What remains is `minor_rt`'s excess over mode 0's collector (§ timers
    above).  That needs an FFGen change.  The candidate is `gather_roots`'
    single pass over the remembered table.
- **markbench:** over the rule in both modes, 1.058 and 1.069.  The change
  does not touch it: it promotes no no-scan blocks, and its minor
  collections stay at +140 to +290 µs.
  - Its excess is FFGen's major collector.  GC time by kind, ff0 → ff1:
    - stw: full +0.80 s (13.60 → 14.40), against +0.15 s in the timer
      campaign;
    - incremental: mark +0.60 s, finish +0.13, full +0.20.
  - So markbench's ratio, 1.02 to 1.07 across the three campaigns, varies
    with FFGen's marking and sweeping, not with the bridge.
- **Run time** still carries the barrier's struct copy.  fft takes 3.94 →
  4.79 s in stw and 4.50 → 5.30 s in incremental.  Only the by-reference
  `writeg` addresses that.

**Open points after this change:**
1. FFGen changes, for approval (the first two done 2026-12-17, below):
   - by-reference `writeg` (the barrier, ~11 ns a write);
   - `gather_roots`' single pass in `minor_run` (livegraph's `minor_rt`);
   - a profile of FFGen's marking (`sliceg`, `mark_all`) against mode 0's
     `mark_slice_at`, for markbench.
2. Mode 0's glue zeroes and scans the whole forwarding array (see "Bridge
   fixes done").

**FFGen checkpoint: by-reference `writeg`, single-pass `minor_run`
(2026-12-17).**  No specification or theorem statement changed.  No admit
or assume.

*Changes.*
- **`GC.Impl.FFGen.writegr`**, the barrier with the state by reference:
  `(cp: R.ref gcs) ... (#q: perm) (#c: erased gcs)`, requiring and
  returning `R.pts_to cp #q c`, with `writeg`'s contract otherwise.  Its
  body is `writeg`'s former body after `let c = !cp`.  `writeg` keeps its
  signature and is now `writegr` on a stack cell holding `c` (pinc's
  `write3`/`write3r` pattern).  `ywriteg` had the same shape: `ywritegr`
  and the `ywriteg` wrapper likewise.  The runtime uses only `writegr`.
  `GC.Impl.FFRt` has no write wrapper: `ff_bridge.c` calls FFGen's barrier
  directly, as before.  So FFRt is unchanged.  The examples
  (`CodeExample`, `FFRtExample`) still call `writeg`, which now runs
  `writegr`, so both witness runs pass through it.
- **The record copy.**  Pulse reads a field through a reference only by
  reading the whole value.  KaRaMeL turns `(!cp).f` into
  `T __anf0 = cp[0U]; ... __anf0.f`, checked on a scratch module.  So the
  generated `writegr` begins `GC_Impl_FFGen_gcs c = cp[0U];`, as pinc's
  `write3r` does.  Avoiding it in the C text would need a different
  representation of `gcs`: Pulse's C structs with field references.  The
  compiled code has no copy:
  - clang at `-O2` keeps only the fields read, as scalar loads.  Shown on
    pinc's `write3r`: 10 `movq`s, no `rep movs` or `memcpy`.
  - In the runtime (`-O2 -flto`), `vergc_ff_write` passes `&ff_c` and
    `writegr` reads the 14 words it uses straight from the global.  No
    `rep movs`, `memcpy` or vector moves in either function.
- **`GC.Impl.Pages.TopMinor`**: pinc's `fill_roots_n`, `copy_prefix`,
  `fill_copy` and `gather_roots` (0e02a2f5), unchanged apart from comments.
  ffrt's TopMinor was pinc's before that commit, with `field_addr` already
  here.
- **`FFGen.minor_run`**: `TM.gather_roots` (one pass over the table, with
  the queue as scratch space) in place of `count_young` then `fill_roots`.
  Its contract is unchanged.
- `ff_bridge.c`: the barrier calls `GC_Impl_FFGen_writegr(&ff_c, ...)`.

*Verification.*
- Through the Makefile (`--retry 3`): TopMinor, FFGen, then everything
  that depends on them:
  - FFRt, FFRtExample, CodeExample, CodeEnd, TopMark and CodePagesExample;
  - `GC.Gen.Impl.Extract`, at extraction.
  All verified.
- The changed modules alone (`tools/try-module.sh`, `RETRY=" "`,
  `--z3refresh`, seeds 0, 1 and 2): TopMinor OK at 136, 148 and 143 s;
  FFGen OK at 198, 200 and 237 s.  No failed query.
- rlimit use, the maximum over the three seeds:
  - new or changed: `writegr` 4.14/40 (10%), `minor_run` 0.09/40,
    `ywritegr` 0.08/40, `fill_roots_n` 0.41/40, `fill_copy` 0.04/40,
    `gather_roots` 0.03/40, `copy_prefix` 0.08/20, the wrappers 0;
  - the modules' highest, unchanged: FFGen `allocg` 23.2/40 (58%),
    TopMinor `alloc2` 9.3/40 (23%).

*Extraction* (stale `_output/Custard.krml` and `_extract` removed first:
`make -o verify` otherwise reuses them).
- Compared with the previous snapshot, block by block:
  - changed: `GC_Impl_FFGen_minor_run`, `writeg` and `ywriteg` (now
    wrappers);
  - added: `writegr`, `ywritegr`, `fill_roots_n`, `copy_prefix`,
    `fill_copy` and `gather_roots`;
  - gone: `GC_Impl_Pages_TopMinor_count_young` and `fill_roots`, no longer
    reachable from the entry modules.
  Every other block, and the other files, are byte-identical.
- The library and runtime compile with the runtime's flags.  The only
  warnings are `-Wlogical-op-parentheses` at `GC_Gen_Impl.c:358`, an
  unchanged block.

*Integration tests*, under `caffeinate -i` on AC: stw and incremental, each
in mode 1 with `VERGC_CHECK_HEAP=1 VERGC_CHECK_NURSERY=1`, mode 1, and mode
0, bytecode and native.
- Every program passes, except bytecode `no_scan` with `VERGC_FF=1`: the
  finaliser refusal, as before.
- The lookups checked are the same as before: stw 20,433,108 + 15,677,700;
  incremental 61,786,225 + 47,227,475.
- The logs equal the previous checkpoint's, apart from addresses and the
  timer lines.

*Benchmarks*, native, interleaved: livegraph, fft and stress 3 runs;
markbench 5 runs, to separate noise from a gap.
- All 56 runs had stock's output, on AC power, with the load at
  2.58–3.48.

| Program | GC ff0 (s) | GC ff1 (s) | Ratio | Previous | Run ff0 → ff1 (s) |
|---|---|---|---|---|---|
| livegraph stw | 1.230 | 1.121 | 0.91 | 1.051 | 2.86 → 2.89 |
| livegraph inc | 3.612 | 3.500 | 0.97 | 1.025 | 5.31 → 5.33 |
| fft stw | 2.903 | 2.853 | 0.98 | 0.991 | 4.53 → 4.93 (1.09x) |
| fft inc | 3.446 | 3.169 | 0.92 | 1.004 | 5.15 → 5.13 (1.00x) |
| stress stw | 0.255 | 0.188 | 0.74 | 0.79 | 0.70 → 0.83 (1.18x) |
| stress inc | 0.259 | 0.199 | 0.77 | 0.87 | 0.70 → 0.84 (1.19x) |
| markbench stw | 17.43 | 18.83 | **1.08** | 1.058 | 17.83 → 19.14 |
| markbench inc | 19.16 | 21.07 | **1.10** | 1.069 | 18.93 → 20.69 |

- **livegraph now meets the rule** in both modes.  `minor_rt` against mode
  0's collector (its root gathering of the remembered slots, the zeroing,
  `minor_collect` and the write-back):
  - before: +19% (stw), +23% (incremental);
  - now: −4%, +1%.
  The second pass over the table was livegraph's excess.
- **fft and stress meet it**, with room: their minor collections are 5–34%
  cheaper than mode 0's, because mode 0's glue zeroes the whole forwarding
  array.
- **The barrier.**  stress now runs 1.18x `VERGC_FF=0`'s time, against
  1.6x after the bridge fixes and 2.1x at D6.  fft runs 1.09x in stw (was
  1.21x) and 1.00x in incremental.  What remains is the bridge's
  block-map lookup and FFGen's barrier itself.
- **markbench is over the rule in both modes, and the gap is real.**
  - Incremental: each of the five `VERGC_FF=1` runs (20.20–22.15 s) is
    slower than each `VERGC_FF=0` run (18.67–19.67 s).
  - stw: the medians are 8% apart; the runs overlap at one pair.
  - Where (median seconds, ff0 → ff1):
    - stw: full 15.91 → 16.94 (+1.03), minor 1.54 → 1.89 (+0.35);
    - incremental: mark 3.92 → 4.59 (+0.67, +17%), full 12.77 → 13.25
      (+0.48), finish 0.46 → 0.67 (+0.21), minor 1.72 → 1.86 (+0.14),
      sweep +0.10.
  - So most of it is the major collector, as at the previous checkpoint.
  - FFGen's `sliceg` runs akhil's `MarkSlice.mark_slice`, so the marking
    code is the same.  The difference must come from the heap it marks or
    from how it is driven:
    - the layout of FFMinor's promoted copies;
    - `mark_all`'s slice budget against `full_gc`'s mark;
    - the extra darkening of the cycle's start (`startg`'s roots).
    That needs its own measurement.
  - markbench's minor collections, in stw only, cost `minor_rt` +11% over
    mode 0's collector here, against −8% at the previous checkpoint.  But
    the bridge's unchanged `record` step also slowed 27% between the two
    campaigns, and incremental shows no such change.  So it is more likely
    the run state than `gather_roots`.  markbench's table is small (3.6 K
    entries).

**Open points after this checkpoint:**
1. markbench: GC time 8–10% over `VERGC_FF=0`, mostly FFGen's major
   collection (marking, finishing, full).  (Measured 2026-12-17, below:
   two bridge differences, not FFGen.)  Next, measure what differs with
   the same marking code: the heap's layout after FFMinor's promotion,
   `mark_all`'s budget, and the start's darkening.
2. The record copy in the C text of `writegr` stays (Pulse/KaRaMeL).  The
   compiled code reads only the fields it uses.
3. Mode 0's glue zeroes and scans the whole forwarding array (see "Bridge
   fixes done").

**markbench's major gap: measurements (2026-12-17).**  Measurements only:
no F* change, no fix applied.  Open point 1 above.

**What was added (kept, C only, behind `VERGC_MAJOR_STATS=1`).**  In
`alloc_gen.c`:
- `vergc-cycle:` lines, one per cycle at its end, both modes:
  - the kind (`stw-full`, `inc`, or `inc-full` for the cycle a full
    collection starts and finishes);
  - the roots darkened at the start (mode 0: `root_count`; `VERGC_FF=1`:
    the bridge's major roots, `vergc_ff_last_roots`);
  - the words marked;
  - the budgeted mark slices and the sum of their budgets, and the unbounded
    mark calls;
  - the time in mark slices, sweep slices, finishing and (stw) the full
    collection.
- `vergc-mctx:` lines at exit: the marking and sweeping, split by caller
  (budgeted slice, unbounded slice, stw full collection), plus
  `start_cycle`'s calls, time and roots.
- `vergc-heap:` lines, only with `VERGC_HEAP_WALK=N` as well: a census of
  the major heap after every Nth minor collection and at each cycle's end.
  It gives:
  - blocks and words, free blocks and words, the largest free block;
  - the free list's length and words;
  - for fields that point into the major heap: the share within 64 B, 4 KB
    and 64 KB, the share pointing forward, and the mean log2 distance;
  - for two-field list cells: the share whose tail points down, whose
    stride equals the next cell's, and whose head or tail is within 4 KB.
- In `ff_bridge.c`: `vergc_ff_last_roots`, the number of major roots the
  last `start_rt`/`full_rt` darkened.

The per-caller times inside `mark_slice`, `sweep_slice_impl` and
`start_cycle` need timers inside the extracted C.  Those were in a scratch
copy of the snapshot only, built with `make -C verified_gc
SNAPSHOT=<copy>`.  The tree's snapshot was not changed, and the runtime was
rebuilt from it afterwards (no `mark_slice_raw` or `vx_now` symbol in
`ocamlrun` or the benchmarks).  Without the scratch build the `x*_ms`
fields and the `vergc-mctx` lines read 0.

**Runs.**
- Native markbench, ff0 and ff1, stw and incremental, 3 interleaved runs
  each (`bench.py campaign hx`).  The scratch timers were in.
- One census run per mode, untimed.
- Then three scratch experiments of 3 interleaved runs each (below).
- All runs were under `caffeinate -i`, on AC power, with the load at
  2.42–3.48.  Every run had stock's output.

| hx campaign | GC ff0 (s) | GC ff1 (s) | Ratio |
|---|---|---|---|
| stw | 15.37 | 16.05 | 1.044 |
| incremental | 16.47 | 17.73 | 1.077 |

**1. The cycles (medians of the hx campaign).**

| | stw ff0 | stw ff1 | inc ff0 | inc ff1 |
|---|---|---|---|---|
| cycles | 16 | 15 | 25 | 27 |
| roots darkened per start | 18,222 | 57 | 7,307 | 57 |
| words marked | 796 M | 725 M | 944 M | 1,025 M |
| budgeted mark slices | — | — | 226 (411 M words, 3.08 s, 7.5 ns/word) | 212 (484 M words, 3.67 s, 7.6 ns/word) |
| unbounded marks (finishing, full) | 16 (796 M, 12.99 s, 16.3 ns/word) | 15 (725 M, 13.74 s, 19.0 ns/word) | 6 (532 M, 10.38 s, 19.5 ns/word) | 6 (542 M, 10.70 s, 19.7 ns/word) |
| sweep | 0.92 s | 0.83 s | 1.21 s | 1.27 s |
| `start_cycle` | 1.1 ms | 0.01 ms | 0.9 ms | 0.03 ms |

- markbench's five `Gc.full_major` calls, the part it times, cost the same
  in both modes.  Each marks 102.1 M words in about 2.03 s (about
  20 ns/word).
- The gap is in the cycles of the build phase (`make_arr`):
  - stw: ff1 spends 3.58 s marking 215 M words against ff0's 2.80 s for
    285 M (16.6 against 9.8 ns/word).  That 0.78 s is about the whole of
    the gap in marking (13.74 against 12.99 s).
  - incremental: the cost per word is the same (7.5–7.6 ns budgeted,
    19.5–19.7 unbounded).  ff1 runs two more cycles and marks 81 M more
    words (+8.6%).
- Overflows and rescans are 0 in both modes.

**2. The heap after promotion.**  The census finds no difference that
explains the gap.  At the same point in the run (minor collections 50,
100, 200, 300, and the end), the two modes have:
- the same blocks and words (102.1 M words, 21.05 M blocks at the end);
- a free list of one or two blocks, with the largest free block nearly the
  whole free space;
- the same pointer distances: 0% within 64 B, 3.1–3.3% within 64 KB, about
  33% pointing forward, mean log2 distance 19.9–20.0;
- the same list-cell shape: 96.1% of tails point down, and 79.3–79.4%
  have the same stride as the next cell.

Both minor collections are the same Cheney BFS into the same
`allocate`, from the same roots in the same order (stack roots, then the
remembered slots).  FFGen's `writegr` remembers a slot on the same
condition as `caml_modify`.  Resident memory differs by about 22 MB
(879 MB against 902 MB).

**3. How the drivers mark.**  The counts confirm the code:
- `full_rt`/`finish_rt` → `mark_all` calls `sliceg` with `ones`
  (`UINT64_MAX`).  This is one unbounded `mark_slice` per stw cycle: 15
  calls for 15 cycles.
- Mode 0's `full_gc` loops `major_slice(UINT64_MAX)`: one unbounded
  `mark_slice` per cycle, 16 for 16.
- The incremental finishes (`finish_cycle_now`, the full collections) are
  6 unbounded calls in both modes.
- The budgeted slices have the same budgets for the same work
  (`slice_budget`).
So `mark_all`'s budget and slice count are not the cause.

**4. What causes the gap: two differences in how cycles are fed.**

*(a) The roots darkened at a cycle's start (stw).*
- Mode 0's `start_cycle` darkens `root_values`.  These are the program's
  roots plus the targets of the remembered slots the minor collection just
  rewrote: markbench's 1,024 list heads, about 2,350 roots a cycle.
- `VERGC_FF=1` darkens only the major roots, about 57.  Each cycle starts
  right after a minor collection has emptied FFGen's table, so
  `start_rt`'s own `minor_run` has no remembered targets to add.
- Marking then visits the list cells in a different order.  Starting from
  the recently promoted heads follows the order in which promotion laid
  the cells out, which is cheaper.
- Scratch experiments, 3 interleaved runs each:
  - Mode 0 darkening only the program's roots: its build-phase marking goes
    from 10.0 to 18.3 ns/word.  ff1's is 18.4.
  - ff1 with the bridge darkening the previous minor collection's
    remembered targets (copied from the table before `minor_rt`; values
    that are major blocks, added to the major roots): build-phase marking
    8.6 ns/word.  stw GC time 14.28 s against ff0's 15.30 s and ff1's
    15.92 s.
  - Incremental does not change (ratio 1.069).

*(b) The minor collection 4.14 requests when its remembered table fills
(both modes, the cycle schedule).*
- In mode 0, `make_arr`'s `Array.init (1 lsl 20)` writes 1 M young values
  into a major array.  `caml_ref_table` crosses its threshold (minor heap
  words / 8 = 32,768 entries).  `caml_realloc_ref_table` then requests a
  minor collection ("ref_table threshold crossed"), and the table grows
  twice.
- With `VERGC_FF=1` those slots go into FFGen's table, which grows without
  requesting anything.
- So from the second cycle on, minor collections and cycles start at
  different points in the program:
  - at the second cycle's end, mode 0 holds 163,849 `Some` blocks and ff1
    holds 262,152;
  - ff1's heap carries about 0.2 M more words at each cycle's end.
- The 4.14 pacing model then switches from short cycles (7–8 minor
  collections) to long ones later: after minor collection 137 instead of
  122.  That gives ff1 two more short cycles of 33–37 M words.
- In stw it gives one cycle fewer (15 against 16).  With (a) unfixed, that
  happens to hide part of (a).
- Scratch experiment: the bridge requests one minor collection
  (`caml_request_minor_gc`) when FFGen's table reaches minor heap words /
  8.  ff1's cycle ends then match mode 0's to within 10 words (1,376,531
  against 1,376,533 words at the second).

| Experiment (3 runs, median GC s, ratio to ff0) | stw | incremental |
|---|---|---|
| ff0 | 17.54 | 18.92 |
| ff1 | 18.03 (1.028) | 19.96 (1.055) |
| ff1 + (b) request | 19.73 (1.125) | 19.02 (1.005) |
| ff1 + (a) roots + (b) request | 17.71 (1.010) | 19.05 (1.007) |

All times in this round were higher than in the hx campaign (run state),
so compare the ratios within a row.  With both changes, ff1 runs mode 0's
cycles (16 and 25), marks mode 0's words (796 M and 944 M) at mode 0's
cost per word (18.7 and 16.4 ns), and is within 1% of `VERGC_FF=0` in
both modes.

**5. The fix: two bridge changes, no FFGen change.**
1. **4.14's remembered-table trigger** (`ff_bridge.c`, the barrier).  When
   FFGen's table grows past 4.14's threshold, request a minor collection
   (`caml_request_minor_gc`), as `caml_realloc_ref_table` does for
   `caml_ref_table`.
   - The threshold starts at minor heap words / 8 and is re-armed at each
     minor collection.
   - It doubles when the table reaches the threshold plus 4.14's reserve
     before the requested collection runs.
   - The experiment requested only once per run; the fix should follow
     4.14's rule exactly.
     (Superseded 2026-12-18: Fix B follows mode 0's behaviour, one request
     per run; see below.)
   - This is pacing glue.  Nothing verified depends on when a minor
     collection runs.
2. **Darken the remembered targets at a cycle's start** (`ff_bridge.c`).
   - Before `minor_rt`, keep the slot addresses of FFGen's table
     (`tn` entries, a copy).
   - At `ff_start` (`start_rt`/`full_rt`), add each slot's value that is a
     major block to the major roots, after the program's.  This is mode 0's
     root set.
   - The added roots meet the same check as `ff_major_roots`'s (a block of
     the major heap, `Gl.mr_ok`), which joins what the bridge trusts.
   - Darkening them only keeps them one cycle longer if they are garbage.
     Mode 0 does the same.
   - Cost: a copy of the table's entries at each minor collection (about
     3.6 K entries here), or only at the minor collection that precedes a
     start.

An FFGen alternative to 2: `startg` darkens all of `minor_run`'s roots
(`rv`'s length, not `k0`), and the runtime starts a cycle with `start_rt`
in place of the minor collection that precedes it, so that the table is
still full.  That changes an FFGen function and the runtime's call order
for no gain over the bridge change.

**Open points after these measurements:**
1. The two bridge changes above, then markbench and the 16 programs
   (ff0/ff1, stw/incremental, 3 interleaved runs) against the 5% rule.
   Change 1 alters the minor-collection schedule of every program that
   writes many young values into major blocks.
2. Unchanged: the record copy in `writegr`'s C text; mode 0's zeroing of
   the whole forwarding array.

**Fix B: mode 0's remembered-table request with `VERGC_FF=1` (2026-12-18).**
This is change 1 above, in `ff_bridge.c` only.  There is no F* change and
no change to mode 0.  Change 2 (Fix A) is not applied.

*Which rule it follows: mode 0's, not 4.14's.*
- **4.14's rule.**
  - `add_to_ref_table` calls `caml_realloc_ref_table` when
    `ptr >= limit`.
  - `realloc_generic_table` (`runtime/minor_gc.c`) then does one of three
    things:
    - with no table yet, it allocates one of size `minor_heap_wsz / 8`
      with `limit = threshold`;
    - when `limit == threshold`, it prints "ref_table threshold crossed",
      sets `limit = end` and calls `caml_request_minor_gc ()`;
    - otherwise it doubles the size, again with `limit = end`.
  - After every minor collection, `caml_empty_minor_heap` calls
    `clear_table` (`ptr = base; limit = threshold;`).  That is what
    re-arms the request.
- **This runtime.**
  - `caml_empty_minor_heap` is `verified_do_minor_gc ()`.  The stock body
    is under `#if 0`, so `clear_table` never runs.
  - After a minor collection, `alloc_gen.c` resets only `ptr`
    (`Caml_state->_ref_table->ptr = Caml_state->_ref_table->base;`,
    `:1599` and `:1946`).
  - After the first request, `limit` stays at `end`.  Every later fill
    takes the doubling branch, which makes no request.
- **So mode 0 requests once per run.**  The request comes the first time
  the table holds more than `minor_heap_wsz / 8` entries since a minor
  collection.  On markbench, `v=0x08` shows one "threshold crossed" and
  two "Growing ref_table".

*The change.*
- `vergc_ff_init` sets `ff_rt_threshold = Caml_state->_minor_heap_wsz / 8`
  (`alloc_gen.c` sets that field once, before the call).
- After `writegr`, `vergc_ff_write` checks
  `!ff_rt_crossed && *ff_c.tn > ff_rt_threshold`.
- The first time it holds, `ff_rt_cross` sets the flag and makes 4.14's
  calls:
  - `CAML_EV_COUNTER (EV_C_REQUEST_MINOR_REALLOC_REF_TABLE, 1)`;
  - the same `v=0x08` message;
  - `caml_request_minor_gc ()`.
- The flag is never reset.  FFGen's table keeps growing (`grow_rt`) until
  the program polls.  `minor_run` resets `tn`.
- With `v=0x08`, ff0 and ff1 print "threshold crossed" once each on
  markbench, livegraph and fft, and never on stress.
- markbench's major collections now match: 16 (stw) and 25
  (incremental) in both modes.
- This is pacing glue.  Nothing verified depends on when a minor
  collection runs.

*Integration tests* (`tests/`, `make -i test` and `test-native`; stw and
incremental; ff1 with `VERGC_CHECK_NURSERY=1 VERGC_CHECK_HEAP=1`, then ff1,
then ff0):
- All 12 runs exit 0, with 0 FAIL.
- The only fatal error is the known bytecode `no_scan` finaliser refusal,
  with ff1 and ff1-check in both modes.
- The logs are identical to those before the change, leaving out timer
  lines.

*Benchmarks* (native, interleaved, all outputs match stock; AC power,
load 2.8–3.5):

| GC s, median (ratio to ff0) | ff0-stw | ff1-stw | ff0-inc | ff1-inc |
|---|---|---|---|---|
| markbench (5 runs) | 19.16 | 21.48 (1.121) | 20.59 | 19.96 (0.969) |
| livegraph (3) | 1.36 | 1.15 (0.85) | 3.70 | 3.30 (0.89) |
| fft (3) | 3.10 | 2.90 (0.94) | 3.43 | 3.58 (1.044) |
| stress (3) | 0.28 | 0.23 (0.82) | 0.29 | 0.21 (0.72) |

- **markbench, stw: 12% slower than ff0, so it fails the 5% rule.**
  - This matches the experiment ("ff1 + (b) request", 1.125).
  - Before Fix B, the extra short cycle hid part of cause (a).  With the
    schedules now equal, (a) shows fully: ff1 starts each cycle from
    about 57 roots against mode 0's thousands, and marks the list cells
    in a costlier order.
- **markbench, incremental: within the rule** (0.969; 1.055 before Fix B
  in the experiment round).
- **livegraph and stress: within the rule.**
- **fft, incremental: 1.044, within the rule.**  Earlier rounds measured
  1.00 and 0.92, so the spread is run-to-run noise.
- **stress wall time: ff1 0.88–0.92 s against 0.72 s.**  This is outside
  GC time and was there before Fix B (0.83 against 0.70 in an earlier
  round).
- The runs were slower overall than in the hx campaign (markbench ff0-stw
  19.16 s against 15.37 s), so compare ratios within a row.

**Open points after Fix B:**
1. **Fix A (cause (a), darkening the remembered targets at a cycle's
   start) is not applied.**
   - It would pass `start_rt` values as roots that are not roots of the
     program: the targets of slots the last minor collection rewrote.
   - The model's roots would then differ from the program's, and some
     garbage would survive a cycle.
   - Mode 0 does the same today, but with `VERGC_FF=1` the run is meant
     to be a run of the top model on the program's own roots.
   - Without it, markbench stw stays about 12% over ff0 and fails the 5%
     rule.  A fix inside the rule would have to give marking mode 0's
     order without adding roots.
2. **Mode 0 and 4.14 differ.**
   - 4.14 re-arms the request after every minor collection
     (`clear_table`).
   - Mode 0, and now ff1, request once per run, because this runtime's
     minor collection resets only `ptr`.
   - Restoring 4.14's rule would mean `limit = threshold` in `alloc_gen.c`
     after each minor collection, and the same re-arm in the bridge.
   - That changes both modes' minor schedules, so it needs a decision and
     a benchmark round of its own.
   - FFGen's table also grows by `grow_rt`'s doubling, not by 4.14's
     size-plus-reserve steps.  Only the table's memory differs; the
     schedule does not.
3. Unchanged: the record copy in `writegr`'s C text; mode 0's zeroing of
   the whole forwarding array.

**`VERGC_FF` default and CI (2026-12-18).**

*The default stays `VERGC_FF=0`.*
- It is set in one place, `ff_read_mode_once` in
  `verified_gc/ff_bridge.c`: unset, empty or `0` gives mode 0, `1` gives
  `VERGC_FF=1`, and anything else gives mode 0 with a warning.
- No Makefile, script or workflow sets it.
- Why 0:
  - `VERGC_FF=1` refuses finalisers, weak references and ephemerons when
    they are created (FFGen's model has none).  OCaml's testsuite and many
    programs use them.
  - markbench stw is still 15% over mode 0 (the final round above, cause
    (a), Fix A not applied).
  - The writes cost more run time (fft, stress).

*What CI covers.*
- `testsuite.yml` (unchanged) runs with the default, `VERGC_FF=0`, in
  stw and incremental: the integration tests (`make test`, `make
  test-native`), the known gaps, then OCaml's testsuite against
  `ci/expected-failures*.txt`.
- `ff1-integration.yml` (new) runs the same integration tests with
  `VERGC_FF=1`, in stw and incremental, through
  `ci/run-ff1-integration.sh`.
  - Each target runs under `make -i`, so a refused test does not stop the
    rest.
  - `ci/check_ff1_integration.py` then requires that the only failures
    are those in `ci/expected-failures-ff1.txt`, each with its refusal
    message, and that each of those still happens.
  - The list has one entry: `test | no_scan | Fatal error: verified gen
    GC: finalisers are not supported with VERGC_FF=1`.  It is `no_scan`'s
    part 4, a `Gc.finalise`; its parts 1–3 and its stock run still run.
  - The native tests have no refusals.
- Not in CI with `VERGC_FF=1`:
  - OCaml's testsuite;
  - `VERGC_CHECK_HEAP=1` and `VERGC_CHECK_NURSERY=1`, which are run
    locally at each checkpoint;
  - the benchmarks.

### 18.32 Pages: room check per class, and the sweep slice's charge (Fix 5, 2027-01-01)

All in the bridge (`alloc_gen.c`); no F* module and no extracted code
changed.  Only pages mode changes: default and `VERGC_FF=1` run as before.

**1. Pages: the room check.**  §18.24's check asked for 178 whole free
pages before a minor collection and ignored free slots.  livegraph (stw)
kept 130 pages free and 4.7 M words of free slots, and ran a whole
collection at every second minor collection.  The check now counts, for
each size class, the nursery's blocks against the class's free slots, and
keeps whole pages only for the next collection's own minor collection.  The
argument is in the comment above `pages_room_init`; in short:

- NEED, the pages this minor collection can take: for each class, the
  nursery's blocks less the free slots, in pages of that class; for blocks
  over 128 words, their words / 3840.
- RESERVE, the same for the worst nursery of full size with no free slot:
  words / 3681 + 32 (103 pages for the default nursery).
- (R): the free pages are at least RESERVE between events.  A minor
  collection runs only if NEED + RESERVE pages are free; otherwise a
  collection runs, whose own minor collection fits in RESERVE.

What §18.23's withdrawn version got wrong, and how this one differs:

| withdrawn version | now |
|---|---|
| free slots counted for all classes together | each class against its own slots |
| room for one nursery, none for the collection's own minor collection | NEED + RESERVE |
| no check right after a collection | no check only right after a *whole* collection, for one minor collection, if nothing was allocated directly since: another would free next to nothing |

Three more cases are covered that §18.24's check missed:
- mid-sweep, a page not yet swept keeps its old count of free slots, but
  the allocator cannot use them (the sweep's start empties the lists): only
  pages swept in the current epoch count;
- a direct major allocation takes pages between two checks:
  `pages_room_for_alloc` keeps (R) there;
- the minor collection that starts a cycle from a direct allocation or
  `Gc.major_slice` was not checked: `pages_start_full`, at the top of
  `begin_cycle_now`.

The limit: if a whole collection leaves fewer free pages than RESERVE and
the next nursery's NEED, nothing can be promised for an arbitrary nursery.
The heap does not grow and blocks do not move.

*Keeping pages.*  (R) alone was not enough.  A sweep gives back slots, and
few whole pages.  Waiting for (R) to be at risk let each class open new
pages while its garbage waited for a collection, and the free pages drained
for good: livegraph stw went only from 7.3 to 6.9 s, and livemap (25 M
words, incremental, 2000-word slices), which the old check completes, failed
a promotion.  So when pages are tight (fewer than WORST of two nurseries,
174), a collection also runs if this nursery would open a page, or one step
earlier, if a class could not hold two nurseries like this one in its free
slots and could after the last whole collection.

`VERGC_CHECK_HEAP=1` checks at every minor collection that it took at most
NEED pages.

Near the smallest heap the new check fails no more often than the old one:
in a random stress test (1 M live words, heaps of 3.7, 4.0 and 4.3 M words,
300 seeds, stw and incremental, 1800 runs each) 47.8% of the runs pass, and
47.0% with the old check; the difference is +0.8 points (95% interval -0.2
to +1.7).

*Pages, stw: keeping a quarter for later (2027-01-02).*  A third reason to
collect, stw only.  A whole collection runs if this nursery would open a page
and the free pages are fewer than RESERVE + (F - RESERVE) / 4, where F is the
free pages just after the last whole collection (`pages_keep`, `PAGES_KEEP`).

Why.  A free page serves every class; once opened it serves one, until all
its blocks are dead.  On livegraph (16.8 M words) the 5-word class (arrays)
took most of the 1032 free pages between collections 6 and 7.  The live
2-word blocks (boxed floats) kept growing after that and had no pages left, so
collections 8 and 9 ran for that class alone (NEED 0, 130 pages free), with
411 and 519 thousand 5-word slots free.  The default mode has no classes and
ran 8 collections, two of them for room, against 9 and three.  Collecting
while pages are left reuses the first class's garbage and keeps pages for the
next class.  The rule only adds collections, so the argument for NEED and
RESERVE is unchanged.

The fraction, measured with one binary (pages, stw; words marked in
millions):

| | off | 1/4 | 1/3 | 1/2 |
|---|---|---|---|---|
| livegraph, 16.8 M: collections, wall | 9, 2.87 s | 8, 2.66 s | 8, 2.65 s | 8, 2.63 s |
| livegraph, 15.5 M: collections | 14 | 12 | 10 | 9 |
| livegraph, 14.7 M: collections | 25 | 25 | 21 | 13 |
| binarytrees 16, 67.1 M: marked, wall | 1386, 10.40 s | 1387, 10.48 s | 1384, 10.52 s | 1520, 10.74 s |
| binarytrees 14, 16.8 M: marked | 238 | 237 | 235 | 283 |
| binarytrees 14, 14.0 M: marked | 235 | 281 | 272 | 249 |
| livemap, 19.0 M: collections | 66 | 66 | 61 | 49 |
| count_change, 20.0 M: collections, wall | 11, 0.92 s | 11, 0.92 s | 12, 1.03 s | 12, 1.02 s |

A third and a half help the tight livegraph and livemap heaps more, but each
adds a collection to count_change, 11 to 12% of its time, and a half costs
binarytrees 3%.  A quarter is the largest fraction measured that slows no
benchmark program by more than 3%.

The limit.  The rule spreads the pages out over time; it cannot take a page
back from a class.  It can also collect when it was not needed: count_change
with 19.0 M words (it fails at 18.0 M) runs 12 collections instead of 11 and
marks 42% more, and binarytrees 14 with 14.0 M words marks 20% more.  And when
few pages are free after a whole collection, a quarter of them is little: at
14.2 and 14.7 M words livegraph ran as many collections as without the rule (29
and 25), and at 13.63 and 13.76 M words it ended with "promotion failed",
where it had finished without it.  The next rule is for that case.
Incremental mode uses neither rule.

*Pages, stw: pages for three nurseries (2027-01-02).*  A fourth reason to
collect, stw only.  A whole collection also runs if the free pages are fewer
than RESERVE + 3 NEED (`PAGES_AHEAD`) and some class is short of slots that was
not short just after the last whole collection.

Why the quarter alone failed.  livegraph's 5-word class never gave a page back
in these runs, so a run finishes only if the most pages that class ever holds
leave enough for the 2-word class, which grows last.  Traced at 13.63 M words:

| | off | 1/4 | 1/3 |
|---|---|---|---|
| collection 6: minor, free pages before > after | 70, 301 > 264 | 67, 412 > 375 | 64, 522 > 486 |
| started by | pacing | the quarter rule | the third rule |
| collection 7: minor, free pages before | 83, 164 | 84, 160 | 80, 222 |
| 5-word pages at the end | 1659 | 1670 | 1644 |
| result | finishes, 1 page free | fails at collection 32: 1 free, 3 needed | finishes, 17 free |

The quarter rule started collection 6 three minor collections earlier.  That
left 375 free pages, so its limit became 103 + (375 - 103) / 4 = 171, less than
the 174 pages (WORST of two nurseries) at which the older check acts: the rule
did nothing for collection 7.  The 5-word class then used up its free slots and
took 64 more pages before collection 7 and 26 during it.  It ended with 11
pages more than without the rule, and the run without it had 1 to spare.  At
13.76 M words the same happens (1696 pages against 1659).  A third kept a
higher limit and collected in time.

Why 3, and why only for a newly short class.  Collections (pages, stw):

| | off | 1/4 | 1/4 + 2 NEED, any class | 1/4 + 2 NEED | 1/4 + 3 NEED |
|---|---|---|---|---|---|
| livegraph, 13.24 M | fails | fails | 37 | 37 | 37 |
| livegraph, 13.63 M | 36 | fails | 35 | 35 | 33 |
| livegraph, 14.68 M | 25 | 25 | 26 | 26 | 15 |
| livegraph, 16.8 M | 9 | 8 | 8 | 8 | 8 |
| livemap, 17.04 M | fails | fails | fails | fails | 101 |
| count_change, 18.87 M | 12 | 13 | 16 | 13 | 13 |
| binarytrees 14, 9.44 M | 66 | 73 | fails | 74 | 74 |

Without the condition on the class the rule costs count_change three more
collections and makes binarytrees fail where it had finished.  A fixed limit of
3 to 5 nurseries was also tried: it fixes the smallest heap but brings back
livegraph's ninth collection at 16.8 M.  The rule only adds collections, so the
argument for NEED and RESERVE is unchanged.

The smallest heap that works, in M words (steps of 0.13 M; binarytrees 0.03 M):

| | off | 1/4 | 1/4 + 3 NEED |
|---|---|---|---|
| livegraph | 13.63 | 13.89 | 13.24 |
| livemap | 17.30 | 17.30 | 17.04 |
| count_change | 18.35 | 18.35 | 18.35 |
| binarytrees 14 | 9.40 (fails again at 9.47) | 9.40 | 9.40 |

Wall time, median of 12 interleaved runs, seconds, off > 1/4 > 1/4 + 3 NEED:

| | pages, stw | pages, inc. | default, stw (not changed) |
|---|---|---|---|
| livegraph | 2.815 > 2.581 > 2.591 | 5.111 > 5.113 > 5.114 | 2.605 > 2.606 > 2.605 |
| count_change | 0.900 > 0.897 > 0.908 | 0.928 > 0.937 > 0.930 | 0.980 > 0.979 > 0.985 |

At the benchmark heap sizes the new rule does not act: the collector counters of
all 8 programs, stw and incremental, are the same as with the quarter alone.
In the default mode and with `VERGC_FF=1` they are the same as before both
rules.  The integration tests and `VERGC_CHECK_HEAP=1` runs listed below pass on
this build too.  The stress test, stw only (900 runs), passes 412 runs, 45.8%,
against 398, 44.2%, before both rules: +1.6 points (95% interval +0.2 to +2.9);
26 runs now pass that failed, and 12 now fail that passed.  So near the
smallest heap single runs can still go either way.

Tests, on the build with the quarter rule alone: the integration tests (three
modes, stw and incremental, bytecode and native; pages also with
`VERGC_CHECK_HEAP=1`),
`VERGC_CHECK_HEAP=1` on livegraph, livemap and binarytrees in every mode, and
slices of 200, 2000 and 20000 words all pass.  The stress test (300 seeds, 3
heaps, stw and incremental) passes 860 of 1800 runs, 47.8% [45.5, 50.1], and
every seed ends as on the build before; but the rule seldom acts there (the
number of collections differs in 2 of the 398 stw runs that pass), so it says
little about the rule.  In the default mode and with `VERGC_FF=1` the collector
counters are the same on both builds for all 8 programs.

Wall time, median of 6 interleaved runs, seconds, build before > with the rule
(livemap `VERGC_FF=1` stw: 8 runs of that pair alone):

| | default, stw | FF, stw | pages, stw | default, inc. | FF, inc. | pages, inc. |
|---|---|---|---|---|---|---|
| livegraph | 2.886 > 2.889 | 2.936 > 2.925 | 3.094 > 2.857 | 5.647 > 5.611 | 5.341 > 5.318 | 5.780 > 5.797 |
| count_change | 0.978 > 0.979 | 0.883 > 0.888 | 0.895 > 0.899 | 0.943 > 0.939 | 0.885 > 0.872 | 0.924 > 0.919 |
| quicksort | 2.820 > 2.825 | 2.772 > 2.763 | 2.750 > 2.775 | 2.834 > 2.834 | 2.866 > 2.871 | 2.860 > 2.868 |
| wmicro | 1.070 > 1.030 | 1.006 > 1.003 | 1.012 > 1.008 | 1.077 > 1.046 | 1.048 > 1.051 | 1.043 > 1.046 |
| nbodies | 1.093 > 1.092 | 1.091 > 1.091 | 1.093 > 1.090 | 1.094 > 1.089 | 1.097 > 1.094 | 1.093 > 1.092 |
| fasta | 0.444 > 0.446 | 0.444 > 0.442 | 0.441 > 0.441 | 0.444 > 0.446 | 0.443 > 0.445 | 0.444 > 0.441 |
| livemap | 16.36 > 16.47 | 17.81 > 17.78 | 4.494 > 4.531 | 21.15 > 21.06 | 21.02 > 19.72 | 4.822 > 4.928 |
| binarytrees | 13.82 > 13.86 | 13.10 > 13.16 | 12.15 > 12.37 | 12.78 > 12.69 | 12.13 > 12.12 | 11.16 > 11.19 |

livegraph pages stw is 7.7% faster, and 1% faster than the default (it was 7%
slower).  No pages program is more than 3% slower; the largest rise is 2.2%,
livemap incremental, which does not use the rule.  livemap's rows are noisy
(runs up to 33% apart); its instruction counts are equal.

**2. Pages, incremental: a sweep slice is charged for the pages its cursor
passes.**  Before, a run of many pages counted as one step.

**Found, not fixed here: incremental pacing after a big first allocation
(every mode).**  `paced_slice` sizes a slice on the model of 4.14's heap
before the model has grown to hold the words in use; it grows only when
marking ends.  (stw's `stw_slice` grows it first.)  So a big first
allocation is paced on 4.14's initial heap size: P comes out too large, the
part over 0.3 goes to the backlog, and the backlog runs cycles back to back,
about 20 of them on livegraph.

Calling `model_heap_fit(occupancy_now())` before P is computed was tried and
measured (incremental, seconds):

| program | default | `VERGC_FF=1` |
|---|---|---|
| livegraph | 5.61 to 3.55 (-37%) | 5.36 to 3.56 (-34%) |
| binarytrees | 12.85 to 12.27 (-5%) | 12.17 to 11.67 (-4%) |
| count_change | 0.93 to 0.94 (+2%) | level |
| livemap | 19.8 to 21.8 (+10%) | 19.7 to 21.6 (+9%) |

It was left out because of livemap: 22 cycles instead of 25, less marking
and sweeping, but minor collections 9% longer (56.3 to 61.2 ms), likely from
longer free-list searches (not counted).  In pages mode it also raised
livegraph's smallest incremental heap by about 6% (at most 13.4 M to 14.2 M
words).

PR #68 (at 89f276cf) replaces `paced_slice` with 4.14's own pacing code, but
by reading it has the same cause: that code takes the heap size from
`vergc_pacing_heap_wsz`, which returns the same model, and in incremental
mode the model still grows only when marking ends.  Not measured there.
