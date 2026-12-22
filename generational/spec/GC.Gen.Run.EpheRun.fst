/// ---------------------------------------------------------------------------
/// GC.Gen.Run.EpheRun - runs with ephemerons with data (stop-the-world)
/// ---------------------------------------------------------------------------
///
/// The runs of `GC.Gen.Run.WeakRun` (weak arrays) extended to ephemerons
/// with data, stop-the-world (what the bridge runs under
/// `VERGC_MAJOR=stw`): the program, and minor collections, run only at
/// `Idle`; a full collection is a minor collection, the start of a cycle,
/// mark slices, the clean, and sweep slices.  An ephemeron event is
///
///   * a base event, or a weak-array event (`W`), as in `WeakRun`, the
///     program's ones at `Idle` -- `SetData x v` / `GetData x` /
///     `UnsetData x` / `BlitData src dst` (`Ephemeron.K*.set_data` etc.)
///     are `WeakSet`/`WeakGet` on field 1;
///   * `EMinor roots es drs`, a minor collection with the ephemerons: the
///     collection, the pass over the remembered key slots
///     (`WeakMinor.minor_fix`), then **the release of the data**
///     (`GC.Gen.Ephe.Defs.release_slots`) whose key a slot held and the
///     collection dropped -- `drs` the drop flags (`drop_flag`, read before
///     the pass, as `young_key_drops` computes them), `es` the data slots of
///     the remembered slots' ephemerons (`data_of`);
///   * `EpheMark fuel budget`, a mark slice with the ephemeron marking
///     (`GC.Gen.Impl.Ephe.ephe_mark_slice`: mark moves, then, when the mark
///     stack is empty, a pass darkening the data of every live ephemeron
///     whose keys are all live, `GC.Gen.Ephe.Defs.darken_go`); when it ends
///     marking the clean becomes due, and the data of every listed live
///     ephemeron names a white block only if a key does (`datas_guarded`,
///     kept in `einv` while the clean is due), so the clean may release the
///     data -- set it to `none` -- on a dead key alone, as 4.14 does.
///
/// **What is kept and what is dropped of the run invariant.**  The run
/// invariant (`GC.Gen.Run.Invariant.Defs.run_invariant`) is the collector's
/// shape (`phase_shape`) and the snapshot accounting (`snapshot_accounting`)
/// against the history of the cycle (what the roots reached at its start,
/// `H.snapshot`).  Darkening an ephemeron's data breaks the accounting: the
/// data is reached only through the ephemeron, a no-scan block, so it is in
/// no snapshot, and the first clause (`MPC.within_snapshot`: every dark
/// block is in the snapshot or allocated during the cycle) fails, and with
/// it the later ones (mid-sweep, `sweep_in_snapshot`; idle, every allocated
/// block kept).  `einv` keeps:
///
///   * at every state, the collector's shape, `PD.phase_shape` (every
///     non-free block's fields name non-free blocks at the phase's notion
///     of free, the free list, the mark and sweep invariants, the
///     remembered set, the walk) -- **memory safety**;
///   * the invariant of the ephemerons (`ephe_ok`, data included) and the
///     remembered key and data slots, as in `WeakRun`;
///   * idle and mid-sweep, **the whole run invariant**, against the history
///     anchored at the current state (`anchor`: no snapshot, every block in
///     use counted as allocated during the cycle; `anchor_inv`), so that the
///     existing preservation proofs of the program's events, minor
///     collections, starts, sweep slices and the clean apply unchanged.
///
/// It drops the accounting against the cycle's own start (the snapshot
/// clauses while marking, and their consequences after), which says that
/// whatever the cycle keeps was reachable from the roots at its start, or
/// allocated since.  That is completeness (what is unreachable at the start
/// is freed: `cycle_lossless`, `cycle_survives`, the simulation and
/// observational equivalence), not safety: what the sweep may free is fixed
/// by the colours (`free_incremental`), and `phase_shape` alone keeps every
/// block a non-free block points at non-free.  With ephemerons the blocks a
/// cycle keeps are those reachable through live ephemerons too, an
/// ephemeron-aware snapshot (the ideal model of the plan's E1/E6, not done).
///
/// **`einv_along`**: along an ephemeron run whose program stores only
/// values naming blocks in use (`estores_along`), `einv` holds at every
/// state.  `get_data_storable`: what `GetData` returns may be stored.
/// **The bridge's obligations** (`ephe_mark_slice`'s precondition:
/// `mark_pre`; the release's: `release_listed`) follow from `einv`.
/// **`project`**: a run with no ephemeron and no ephemeron event is a base
/// run (`GC.Gen.Run.Step.run`).

module GC.Gen.Run.EpheRun

open FStar.Seq
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.MinorHeap
open GC.Gen.Run.Step
open GC.Gen.Ephe.Defs
open GC.Gen.Ephe
open GC.Gen.Run.WeakRun

module U64 = FStar.UInt64
module L = FStar.List.Tot
module SPI = GC.Spec.SweepPhase.Intrinsic
module SPM = GC.Spec.SweepPhase.Mutator
module SPC = GC.Spec.SweepPhase.Completeness
module LL = GC.Spec.FusedSweep.Lossless
module Ph = GC.Spec.Phase
module MP = GC.Spec.MarkPhase
module MPC = GC.Spec.MarkPhase.Completeness
module S = GC.Spec.MarkPhase.Slice
module MM = GC.Spec.MarkPhase.Mutator
module Mark = GC.Spec.Mark
module SL = GC.Spec.SweepPhase.Slice
module FS = GC.Spec.FusedSweep
module GI = GC.Gen.Incremental
module GB = GC.Gen.Barrier
module GenInv = GC.Gen.HeapInvariant
module GMC = GC.Gen.MarkPhase.Completeness
module GMM = GC.Gen.MarkPhase.Minor
module RT = GC.Gen.RefTable
module H = GC.Gen.Run.History
module PD = GC.Gen.Run.Invariant.Defs
module WM = GC.Gen.Run.WeakMinor
module WD = GC.Gen.Run.WeakData
module EM = GC.Gen.Ephe.Mark
module W = GC.Spec.Walk
module Promote = GC.Gen.Promote

/// ---------------------------------------------------------------------------
/// The anchored history
/// ---------------------------------------------------------------------------

/// **The history anchored at `r`**: the cycle as if it started at `r`
/// with no roots (no snapshot), every block in use at the phase counted as
/// allocated during it.
let anchor (r: real_state) : GTot H.cycle_history =
  { H.start_memory = r.memory; H.start_roots = Seq.empty;
    H.allocated_during_cycle = (fun (x: obj_addr) -> in_use (GI.phase_free r.phase) r.memory.major x == true) }

let no_snapshot (r: real_state) (x: obj_addr)
  : Lemma (~(H.snapshot (anchor r) x))
  = GMC.reachable_at_start_eq r.memory.major Seq.empty;
    let none (v: U64.t) : Lemma (~(Seq.mem v (Seq.empty #U64.t))) = () in
    FStar.Classical.forall_intro none

/// What the anchored history keeps: the blocks in use.
let anchor_kept (r: real_state) (x: obj_addr)
  : Lemma (H.kept (anchor r) x <==> in_use (GI.phase_free r.phase) r.memory.major x)
  = no_snapshot r x

/// Away from marking, a block of the walk that is neither blue nor white
/// is in use at the phase.
let dark_in_use (ph: Ph.gc_phase) (g: heap) (x: obj_addr)
  : Lemma (requires ~(Ph.Marking? ph) /\ Seq.mem x (objects zero_addr g) /\ ~(is_blue x g) /\ ~(is_white x g))
          (ensures in_use (GI.phase_free ph) g x)
  = match ph with
    | Ph.Idle -> GI.phase_free_idle ()
    | Ph.Sweeping c -> GI.phase_free_sweeping c

/// The anchored account's notion of free is the phase's.
let outside_eq (r: real_state) (x: obj_addr)
  : Lemma (requires ~(Ph.Marking? r.phase) /\
                    (forall (y: obj_addr). in_use (GI.phase_free r.phase) r.memory.major y ==>
                       Seq.mem y (objects zero_addr r.memory.major) /\ ~(is_blue y r.memory.major)))
          (ensures in_use (MPC.outside_snapshot (H.kept (anchor r))) r.memory.major x ==
                   in_use (GI.phase_free r.phase) r.memory.major x)
  = let g = r.memory.major in
    MPC.in_use_outside_snapshot (H.kept (anchor r)) g x;
    anchor_kept r x;
    Mark.colors_exclusive x g;
    if Seq.mem x (objects zero_addr g) && not (is_blue x g) && not (is_white x g)
    then dark_in_use r.phase g x

/// The phase's facts the account needs.
let shape_facts (r: real_state)
  : Lemma (requires PD.phase_shape r)
          (ensures (let free = GI.phase_free r.phase in
                    let g = r.memory.major in
                    free_def_ok free /\
                    (forall (y: obj_addr). in_use free g y ==> Seq.mem y (objects zero_addr g) /\ ~(is_blue y g)) /\
                    well_formed_heap_with free g /\ no_infix_block g /\
                    GenInv.minor_major_fields_not_free free r.memory.nursery g))
  = let ph = r.phase in
    let free = GI.phase_free ph in
    GI.phase_shape_collection r.memory.nursery r.memory.major r.free_list ph r.scan_pos;
    GenInv.collection_shape_with_elim ph free r.memory.nursery r.memory.major r.free_list;
    GenInv.major_shape_with_elim ph free r.memory.major r.free_list

/// B1 for the anchored history.
#push-options "--z3rlimit 40"
let anchor_b1 (r: real_state)
  : Lemma (requires PD.phase_shape r /\ ~(Ph.Marking? r.phase))
          (ensures MPC.within_snapshot (H.kept (anchor r)) r.memory.major /\
                   GenInv.minor_major_fields_not_free (MPC.outside_snapshot (H.kept (anchor r)))
                     r.memory.nursery r.memory.major)
  = let g = r.memory.major in
    let ms = r.memory.nursery in
    let free = GI.phase_free r.phase in
    let k = H.kept (anchor r) in
    shape_facts r;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (outside_eq r));
    SPI.well_formed_heap_with_congr free (MPC.outside_snapshot k) g;
    let dark (x: obj_addr)
      : Lemma (requires Seq.mem x (objects zero_addr g) /\ (is_gray x g \/ is_black x g)) (ensures k x)
      = Mark.colors_exclusive x g; dark_in_use r.phase g x; anchor_kept r x
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires dark);
    let f (obj: U64.t) (j: nat)
      : Lemma (requires Seq.mem obj (minor_objects ms) /\ j < minor_scan_wosize ms obj /\
                        is_pointer_field (minor_read_field ms obj j))
              (ensures in_use (MPC.outside_snapshot k) g (resolve_object ((minor_read_field ms obj j) <: obj_addr) g) /\
                       infix_addr_wf g (objects zero_addr g) ((minor_read_field ms obj j) <: obj_addr))
      = GenInv.minor_major_fields_not_free_elim free ms g obj j
    in
    GenInv.minor_major_fields_not_free_intro (MPC.outside_snapshot k) ms g f
#pop-options

/// The phase's clause for the anchored history, mid-sweep: past the cursor,
/// a block in use is black.
#push-options "--z3rlimit 20"
let in_use_past_cursor (r: real_state) (c: U64.t) (x: obj_addr)
  : Lemma (requires PD.phase_shape r /\ r.phase == Ph.Sweeping c /\
                    in_use (SPI.free_incremental c) r.memory.major x /\ U64.v x > U64.v c)
          (ensures is_black x r.memory.major)
  = let g = r.memory.major in
    GI.phase_shape_sweeping r.memory.nursery g r.free_list c r.scan_pos;
    SPI.sweep_inv_incremental_elim g r.free_list c;
    SPI.obj_pos g x; SPI.colour_of g x;
    hd_address_spec x;
    SPI.front_unswept_elim g (U64.v c) (hd_address x);
    Mark.colors_exclusive x g
#pop-options

/// **Idle and mid-sweep, the collector's shape is the whole run invariant**
/// against the history anchored at the state.
#push-options "--z3rlimit 60"
let anchor_inv (r: real_state)
  : Lemma (requires PD.phase_shape r /\ ~(Ph.Marking? r.phase))
          (ensures PD.run_invariant r (anchor r))
  = let g = r.memory.major in
    let free = GI.phase_free r.phase in
    let h = anchor r in
    shape_facts r;
    anchor_b1 r;
    FStar.Classical.forall_intro (no_snapshot r);
    FStar.Classical.forall_intro (anchor_kept r);
    let rt (i: nat)
      : Lemma (i < Seq.length r.ref_table ==>
               (exists (x: obj_addr) (j: nat). H.kept h x /\ j < U64.v (wosize_of_object x g) /\
                         U64.v (Seq.index r.ref_table i) == U64.v x + j * 8))
      = ()
    in
    FStar.Classical.forall_intro rt;
    let b5 (p: nat)
      : Lemma (requires LL.blue_covered g p \/ SPC.new_covered h.H.allocated_during_cycle g p)
              (ensures H.reclaimable_at_start h p)
      = ()
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires b5);
    match r.phase with
    | Ph.Idle -> GI.phase_free_idle ()
    | Ph.Sweeping c ->
      GI.phase_free_sweeping c;
      FStar.Classical.forall_intro (FStar.Classical.move_requires (in_use_past_cursor r c))
#pop-options

/// ---------------------------------------------------------------------------
/// Events, steps, runs
/// ---------------------------------------------------------------------------

/// The data slots `es` of the ephemerons of the remembered key slots `sl`
/// (`ephe_ref_table`'s entries `{ephe, offset}`: the bridge's
/// `ephe_datas[i] = ephe + 8`).
let data_of (g: heap) (el: list obj_addr) (sl es: seq U64.t) : prop =
  Seq.length es == Seq.length sl /\
  (forall (j: nat). j < Seq.length sl ==>
     (exists (x: obj_addr) (i: nat). L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) /\
        U64.v (Seq.index sl j) == U64.v x + i * 8 /\ U64.v (Seq.index es j) == U64.v x + 8))

/// The drop flags of the remembered slots after the minor collection of
/// `r` with `roots`, before the pass (`young_key_drops`).
let drops_of (r: real_state) (roots: seq U64.t) (sl drs: seq U64.t) : prop =
  let res = minor_result r roots in
  let dl = WM.deltas_of r.memory.nursery r.memory.major sl in
  Seq.length drs == Seq.length sl /\
  (forall (j: nat). j < Seq.length sl ==>
     Seq.index drs j == drop_flag res.Promote.mc_fwd res.Promote.mc_major (Seq.index sl j) (Seq.index dl j))

noeq type eevent =
  | W : e: wevent -> eevent
  | EMinor : roots: seq U64.t -> es: seq U64.t -> drs: seq U64.t -> eevent
  | EpheMark : fuel: nat -> budget: nat -> eevent
  | SetData : x: obj_addr -> v: U64.t -> eevent
  | GetData : x: obj_addr -> eevent
  | UnsetData : x: obj_addr -> eevent
  | BlitData : src: obj_addr -> dst: obj_addr -> eevent

/// The state after a minor collection with the ephemerons: the collection,
/// the pass over the key slots, the release of the data.
let minor_release (none: U64.t) (w: wstate) (roots es drs: seq U64.t) : GTot wstate =
  let g2 = WM.minor_fix none w.rs roots w.eslots in
  { w with rs = WM.with_major (WM.minor_after w.rs roots)
                  (release_slots none g2 es drs 0 (Seq.length w.eslots));
           eslots = Seq.empty }

/// What a mark slice with the ephemeron marking leaves.
let mark_result (w: wstate) (g': heap) (sp': MP.scan_pos) (ph': Ph.gc_phase) : wstate =
  { w with rs = { w.rs with memory = { w.rs.memory with major = g' }; scan_pos = sp'; phase = ph' };
           clean_due = Ph.Sweeping? ph' }

let estep (none: U64.t) (w: wstate) (e: eevent) (w': wstate) : prop =
  match e with
  | W (Ev (Minor _)) -> False
  | W (Ev e') -> (is_program_event e' ==> at_program_point w) /\ wstep none w (Ev e') w'
  | W e' -> wstep none w e' w'
  | EMinor roots es drs ->
      at_program_point w /\ minor_step w.rs roots (WM.minor_after w.rs roots) /\
      data_of w.rs.memory.major w.el w.eslots es /\ drops_of w.rs roots w.eslots drs /\
      w' == minor_release none w roots es drs
  | EpheMark fuel budget ->
      ~w.clean_due /\ w.rs.phase == Ph.Marking /\ L.length w.el <= fuel /\
      EM.ephe_slice_post w.hd fuel w.el w.rs.memory.major w.rs.scan_pos budget
        w'.rs.memory.major w'.rs.scan_pos w'.rs.phase /\
      w' == mark_result w w'.rs.memory.major w'.rs.scan_pos w'.rs.phase
  | SetData x v -> wstep none w (WeakSet x 1 v) w'
  | GetData x -> wstep none w (WeakGet x 1) w'
  | UnsetData x -> wstep none w (WeakSet x 1 none) w'
  | BlitData src dst ->
      L.memP src w.el /\ 1 < U64.v (wosize_of_object src w.rs.memory.major) /\
      wstep none w (WeakSet dst 1 (field w.rs.memory.major src 1)) w'

noeq type erun (none: U64.t) : wstate -> list eevent -> wstate -> Type =
  | EDone : w: wstate -> erun none w [] w
  | EStep : #w0: wstate -> #es: list eevent -> #w1: wstate ->
            erun none w0 es w1 -> e: eevent -> w2: wstate ->
            squash (estep none w1 e w2) -> erun none w0 (L.append es [e]) w2

/// What the program owes: a base event's stores name blocks in use
/// (`stores_in_kept` against the anchored history).
let estores_ok (w: wstate) (e: eevent) : prop =
  match e with
  | W (Ev e') -> PD.stores_in_kept w.rs (anchor w.rs) e'
  | _ -> True

let rec estores_along (none: U64.t) (#w0: wstate) (#es: list eevent) (#w1: wstate) (rn: erun none w0 es w1)
  : GTot prop (decreases rn) =
  match rn with
  | EDone _ -> True
  | EStep #_ #_ #_ #w1' rn' e _ _ -> estores_along none rn' /\ estores_ok w1' e

/// ---------------------------------------------------------------------------
/// The invariant
/// ---------------------------------------------------------------------------

/// **The invariant of an ephemeron run**: `winv` with the collector's shape
/// for the run invariant, the nursery empty away from `Idle`.
let einv (none: U64.t) (w: wstate) : prop =
  let ms = w.rs.memory.nursery in
  let g = w.rs.memory.major in
  PD.phase_shape w.rs /\ none_ok none /\
  ephe_ok none (weak_free w) ms g w.hd w.el /\
  (w.clean_due ==> w.rs.phase == Ph.Sweeping zero_addr /\ datas_guarded g w.el) /\
  WM.slots_ok g w.el w.eslots /\ WM.young_covered g w.el w.eslots /\
  (~(Ph.Idle? w.rs.phase) ==> Seq.length w.eslots == 0 /\ Seq.length (minor_objects ms) == 0) /\
  (Seq.length (minor_objects ms) == 0 ==> Seq.length w.eslots == 0)

/// Idle and mid-sweep it is `winv` against the anchored history ...
let to_winv (none: U64.t) (w: wstate)
  : Lemma (requires einv none w /\ ~(Ph.Marking? w.rs.phase))
          (ensures winv none w (anchor w.rs))
  = anchor_inv w.rs

/// ... and `winv` against any history gives it back, with the nursery empty
/// away from `Idle`.
let of_winv (none: U64.t) (w: wstate) (h: H.cycle_history)
  : Lemma (requires winv none w h /\ (~(Ph.Idle? w.rs.phase) ==> Seq.length (minor_objects w.rs.memory.nursery) == 0))
          (ensures einv none w)
  = shape_of w.rs h

/// A program event keeps the phase.
let program_phase (r: real_state) (e: event) (r': real_state)
  : Lemma (requires is_program_event e /\ step r e r') (ensures r'.phase == r.phase)
  = match e with
    | Alloc InNursery _ _ _ _ -> ()
    | Alloc InMajor _ _ _ _ -> ()
    | Write (Major _) _ _ -> ()
    | Write (Nursery _) _ _ -> ()
    | _ -> ()

/// A listed ephemeron has a data field, inside the heap.
let listed_size (none: U64.t) (free: free_def) (ms: minor_state) (g: heap) (hd: U64.t) (el: list obj_addr) (x: obj_addr)
  : Lemma (requires free_def_ok free /\ ephe_ok none free ms g hd el /\ L.memP x el)
          (ensures 2 <= U64.v (wosize_of_object x g) /\ U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size)
  = segment_mem free g hd el 0UL

let weak_free_ok (w: wstate) : Lemma (free_def_ok (weak_free w))
  = free_stw_ok ();
    match w.rs.phase with
    | Ph.Idle -> GI.phase_free_idle ()
    | Ph.Marking -> GI.phase_free_marking ()
    | Ph.Sweeping c -> GI.phase_free_sweeping c; SPI.free_incremental_ok c

/// ---------------------------------------------------------------------------
/// Idle and mid-sweep: through `winv`
/// ---------------------------------------------------------------------------

/// **A base or weak-array event away from marking.**
#push-options "--z3rlimit 60 --fuel 0 --ifuel 1"
let wevent_keeps (none: U64.t) (w: wstate) (e: wevent) (w': wstate)
  : Lemma (requires einv none w /\ ~(Ph.Marking? w.rs.phase) /\ estores_ok w (W e) /\ estep none w (W e) w')
          (ensures einv none w')
  = let h = anchor w.rs in
    to_winv none w;
    wstep_keeps_winv none w h e w';
    let h' = wupdate_history none h w e w' in
    (match e with
     | Ev (StartCycle _) -> minor_reset_objects_empty w.rs.memory.nursery
     | Ev e' -> if is_program_event e' then program_phase w.rs e' w'.rs
     | _ -> ());
    of_winv none w' h'
#pop-options

/// The `none` word may be stored.
let none_storable (none: U64.t) (r: real_state)
  : Lemma (requires none_ok none /\ r.phase == Ph.Idle) (ensures storable_value r none)
  = ()

/// One release of a data slot is an unset of the data (`WeakSet x 1 none`).
#push-options "--z3rlimit 80 --fuel 1 --ifuel 0"
let rec release_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (es drs: seq U64.t) (i n: nat)
  : Lemma (requires winv none w h /\ at_program_point w /\ n <= Seq.length es /\ n <= Seq.length drs /\
                    (forall (j: nat). i <= j /\ j < n ==> WD.data_slot w.el (Seq.index es j)))
          (ensures winv none ({ w with rs = WM.with_major w.rs (release_slots none w.rs.memory.major es drs i n) }) h)
          (decreases (n - i))
  = let g = w.rs.memory.major in
    if i >= n then with_major_same w.rs
    else begin
      let e = Seq.index es i in
      let dr = Seq.index drs i in
      let g1 = release_one none g e dr in
      assert (release_slots none g es drs i n == release_slots none g1 es drs (i + 1) n);
      if dr = 0UL || U64.v e >= heap_size || U64.v e % 8 <> 0 then
        release_keeps_winv none w h es drs (i + 1) n
      else begin
        assert (WD.data_slot w.el e);
        let x : obj_addr = FStar.IndefiniteDescription.indefinite_description_ghost obj_addr
                             (fun (x: obj_addr) -> L.memP x w.el /\ U64.v e == U64.v x + 8) in
        weak_free_ok w;
        listed_size none (weak_free w) w.rs.memory.nursery g w.hd w.el x;
        none_storable none w.rs;
        assert (set_field g x 1 none == g1);
        let w1 = { w with rs = WM.with_major w.rs (set_field g x 1 none);
                          eslots = if GB.is_young none then Seq.snoc w.eslots (major_slot x 1) else w.eslots } in
        set_keeps_winv none w h x 1 none w1;
        assert (w1 == { w with rs = WM.with_major w.rs g1 });
        release_keeps_winv none w1 h es drs (i + 1) n
      end
    end
#pop-options

/// The release's slots are data slots of listed ephemerons (**the
/// bridge's obligation**, `WD.release_ok`'s).
let release_listed (g: heap) (el: list obj_addr) (sl es: seq U64.t)
  : Lemma (requires data_of g el sl es)
          (ensures forall (j: nat). j < Seq.length es ==> WD.data_slot el (Seq.index es j))
  = ()

/// **A minor collection with the ephemerons**: the collection and the pass
/// (`minor_keeps_winv`), then the release.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let eminor_keeps (none: U64.t) (w: wstate) (roots es drs: seq U64.t) (w': wstate)
  : Lemma (requires einv none w /\ estep none w (EMinor roots es drs) w')
          (ensures einv none w')
  = let h = anchor w.rs in
    to_winv none w;
    let wm = { w with rs = WM.with_major (WM.minor_after w.rs roots) (WM.minor_fix none w.rs roots w.eslots);
                      eslots = Seq.empty } in
    minor_keeps_winv none w h roots wm;
    let h' = wupdate_history none h w (Ev (Minor roots)) wm in
    release_listed w.rs.memory.major w.el w.eslots es;
    release_keeps_winv none wm h' es drs 0 (Seq.length w.eslots);
    assert (w' == { wm with rs = WM.with_major wm.rs (release_slots none wm.rs.memory.major es drs 0 (Seq.length w.eslots)) });
    of_winv none w' h'
#pop-options

/// **The data events** are stores and reads of field 1.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 1"
let data_keeps (none: U64.t) (w: wstate) (e: eevent) (w': wstate)
  : Lemma (requires einv none w /\ (SetData? e \/ GetData? e \/ UnsetData? e \/ BlitData? e) /\ estep none w e w')
          (ensures einv none w')
  = let h = anchor w.rs in
    let set (x: obj_addr) (v: U64.t)
      : Lemma (requires wstep none w (WeakSet x 1 v) w') (ensures einv none w')
      = to_winv none w; set_keeps_winv none w h x 1 v w'; of_winv none w' h
    in
    match e with
    | SetData x v -> set x v
    | UnsetData x -> set x none
    | BlitData _ dst -> set dst (field w.rs.memory.major (BlitData?.src e) 1)
    | GetData x -> to_winv none w; get_keeps_winv none w h x 1 w'; of_winv none w' h
#pop-options

/// **`GetData` returns a storable value** (the data, or `none`).
let get_data_storable (none: U64.t) (w: wstate) (x: obj_addr)
  : Lemma (requires einv none w /\ at_program_point w /\ L.memP x w.el)
          (ensures storable_value w.rs (field w.rs.memory.major x 1))
  = weak_free_ok w;
    listed_size none (weak_free w) w.rs.memory.nursery w.rs.memory.major w.hd w.el x;
    to_winv none w;
    weak_get_storable none w (anchor w.rs) x 1

/// `UnsetData` and `BlitData` owe nothing: what they store may be stored.
let unset_blit_storable (none: U64.t) (w: wstate) (src: obj_addr)
  : Lemma (requires einv none w /\ at_program_point w /\ L.memP src w.el)
          (ensures storable_value w.rs none /\ storable_value w.rs (field w.rs.memory.major src 1))
  = none_storable none w.rs; get_data_storable none w src

/// ---------------------------------------------------------------------------
/// Marking: the collector's shape alone
/// ---------------------------------------------------------------------------

/// `g'` has the blocks of `g`, each with its size, tag and body, and blue
/// exactly where `g` is.
let recoloured (g g': heap) : prop =
  objects zero_addr g' == objects zero_addr g /\
  (forall (x: obj_addr). Seq.mem x (objects zero_addr g) ==>
     SPI.same_block g g' (hd_address x) /\ (is_blue x g' <==> is_blue x g))

let recoloured_trans (g1 g2 g3: heap)
  : Lemma (requires recoloured g1 g2 /\ recoloured g2 g3) (ensures recoloured g1 g3)
  = ()

let recoloured_field (g g': heap) (x: obj_addr) (j: nat)
  : Lemma (requires recoloured g g' /\ Seq.mem x (objects zero_addr g) /\
                    j < U64.v (wosize_of_object x g) /\ U64.v x + j * 8 + 8 <= heap_size)
          (ensures read_word g' (U64.uint_to_t (U64.v x + j * 8)) == read_word g (U64.uint_to_t (U64.v x + j * 8)))
  = wosize_of_object_spec x g;
    hd_address_spec x;
    assert (SPI.same_block g g' (hd_address x));
    let a : hp_addr = U64.uint_to_t (U64.v x + j * 8) in
    assert (U64.v (hd_address x) < U64.v a /\ U64.v a < W.bnext g (hd_address x))

let recoloured_block (g g': heap) (x: obj_addr)
  : Lemma (requires recoloured g g' /\ Seq.mem x (objects zero_addr g))
          (ensures wosize_of_object x g' == wosize_of_object x g /\
                   scannable g' x == scannable g x /\
                   (forall (j: nat). j < U64.v (wosize_of_object x g) /\ U64.v x + j * 8 + 8 <= heap_size ==>
                      read_word g' (U64.uint_to_t (U64.v x + j * 8)) == read_word g (U64.uint_to_t (U64.v x + j * 8))))
  = wosize_of_object_spec x g; wosize_of_object_spec x g';
    tag_of_object_spec x g; tag_of_object_spec x g';
    is_no_scan_spec x g; is_no_scan_spec x g';
    assert (SPI.same_block g g' (hd_address x));
    introduce forall (j: nat). j < U64.v (wosize_of_object x g) /\ U64.v x + j * 8 + 8 <= heap_size ==>
                        read_word g' (U64.uint_to_t (U64.v x + j * 8)) == read_word g (U64.uint_to_t (U64.v x + j * 8))
    with introduce _ ==> _ with recoloured_field g g' x j

let recoloured_blocks (g g': heap)
  : Lemma (requires recoloured g g')
          (ensures forall (x: obj_addr). Seq.mem x (objects zero_addr g) ==>
                     wosize_of_object x g' == wosize_of_object x g /\
                     scannable g' x == scannable g x /\
                     (forall (j: nat). j < U64.v (wosize_of_object x g) /\ U64.v x + j * 8 + 8 <= heap_size ==>
                        read_word g' (U64.uint_to_t (U64.v x + j * 8)) == read_word g (U64.uint_to_t (U64.v x + j * 8))))
  = FStar.Classical.forall_intro (FStar.Classical.move_requires (recoloured_block g g'))

/// With no remembered slot, the remembered set moves to a recoloured heap,
/// at any notion of free no weaker than blue.
#push-options "--z3rlimit 40"
let covers_none (free': free_def) (g g': heap) (sl: seq U64.t)
  : Lemma (requires recoloured g g' /\ Seq.length sl == 0 /\
                    RT.ref_table_covers_with free_stw g sl 0 /\
                    (forall (x: obj_addr). in_use free' g' x ==> in_use free_stw g' x))
          (ensures RT.ref_table_covers_with free' g' sl 0 /\ RT.ref_table_sound_with free' g' sl 0)
  = recoloured_blocks g g'
#pop-options

/// A darkening recolours.
let darken_recoloured (g: heap) (w: U64.t)
  : Lemma (recoloured g (MM.darken g w))
  = if EM.darkens g w then begin
      let t = resolve_object (w <: obj_addr) g in
      Mark.colors_exclusive t g;
      MPC.grey_keeps_blocks g t
    end

/// **A pass recolours, and keeps the collector's state** while marking
/// (`GC.Gen.Barrier.darken_phase_shape`, the barrier's darkening).
#push-options "--z3rlimit 40 --fuel 1 --ifuel 0"
let rec darken_go_facts (ms: minor_state) (g: heap) (fp: U64.t) (sp: MP.scan_pos) (cur: U64.t) (fuel: nat)
  : Lemma (requires GI.phase_shape ms g fp Ph.Marking sp)
          (ensures recoloured g (fst (darken_go g cur fuel)) /\
                   GI.phase_shape ms (fst (darken_go g cur fuel)) fp Ph.Marking sp)
          (decreases fuel)
  = if fuel = 0 || not (is_obj cur) then ()
    else begin
      let x : obj_addr = cur in
      let nx = read_word g x in
      let w = field g x 1 in
      let g1 = if to_darken g x then MM.darken g w else g in
      darken_recoloured g w;
      GB.darken_phase_shape ms g fp sp w;
      darken_go_facts ms g1 fp sp nx (fuel - 1);
      recoloured_trans g g1 (fst (darken_go g1 nx (fuel - 1)))
    end
#pop-options

/// The heap is dense while marking and mid-sweep.
let dense_at (ms: minor_state) (g: heap) (fp: U64.t) (ph: Ph.gc_phase) (sp: MP.scan_pos)
  : Lemma (requires GI.phase_shape ms g fp ph sp /\ (ph == Ph.Marking \/ ph == Ph.Sweeping zero_addr))
          (ensures heap_objects_dense g /\ Seq.length (objects zero_addr g) > 0)
  = match ph with
    | Ph.Marking ->
      GI.phase_shape_marking ms g fp sp;
      GenInv.collection_shape_with_elim Ph.Marking free_stw ms g fp;
      GenInv.major_shape_with_elim Ph.Marking free_stw g fp
    | Ph.Sweeping c ->
      GI.phase_shape_sweeping ms g fp c sp;
      SPI.sweep_inv_incremental_elim g fp c

/// **A marking step**: from marking, recoloured, at the collector's state
/// marking or at the start of the sweep (the clean due), `ephe_ok` stop-the-world.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 1"
let marking_after (none: U64.t) (w w': wstate)
  : Lemma (requires einv none w /\ w.rs.phase == Ph.Marking /\ ~w.clean_due /\
                    recoloured w.rs.memory.major w'.rs.memory.major /\
                    GI.phase_shape w.rs.memory.nursery w'.rs.memory.major w.rs.free_list w'.rs.phase w'.rs.scan_pos /\
                    (w'.rs.phase == Ph.Marking \/ w'.rs.phase == Ph.Sweeping zero_addr) /\
                    no_infix_block w'.rs.memory.major /\
                    ephe_ok none free_stw w.rs.memory.nursery w'.rs.memory.major w.hd w.el /\
                    w'.rs.memory.nursery == w.rs.memory.nursery /\ w'.rs.free_list == w.rs.free_list /\
                    w'.rs.ref_table == w.rs.ref_table /\ w'.hd == w.hd /\ w'.el == w.el /\
                    w'.eslots == w.eslots /\ w'.clean_due == Ph.Sweeping? w'.rs.phase /\
                    (w'.clean_due ==> datas_guarded w'.rs.memory.major w.el))
          (ensures einv none w')
  = let ms = w.rs.memory.nursery in
    let g = w.rs.memory.major in
    let g' = w'.rs.memory.major in
    let ph' = w'.rs.phase in
    GI.phase_free_marking ();
    Seq.lemma_empty (minor_objects ms);
    assert (Seq.length w.rs.ref_table == 0);
    (match ph' with
     | Ph.Marking -> ()
     | Ph.Sweeping c -> GI.phase_free_sweeping c);
    covers_none (GI.phase_free ph') g g' w.rs.ref_table;
    dense_at ms g w.rs.free_list Ph.Marking w.rs.scan_pos;
    dense_at ms g' w.rs.free_list ph' w'.rs.scan_pos;
    recoloured_blocks g g';
    SPC.walk_end_same_blocks g g';
    assert (PD.phase_shape w'.rs);
    no_young_of_empty none free_stw ms g' w.hd w.el;
    covered_empty g' w.el;
    slots_empty g' w.el
#pop-options

/// The mark moves of a slice recolour (`MPC.mark_steps_keep_blocks`), and
/// keep `ephe_ok` stop-the-world.
let mark_steps_facts (none: U64.t) (w: wstate) (g1: heap) (sp1: MP.scan_pos)
  : Lemma (requires einv none w /\ w.rs.phase == Ph.Marking /\ ~w.clean_due /\
                    S.mark_steps w.rs.memory.major w.rs.scan_pos g1 sp1)
          (ensures recoloured w.rs.memory.major g1 /\ no_infix_block g1 /\
                   ephe_ok none free_stw w.rs.memory.nursery g1 w.hd w.el /\
                   GI.phase_shape w.rs.memory.nursery g1 w.rs.free_list Ph.Marking sp1)
  = let r = w.rs in
    shape_facts r;
    GI.phase_free_marking ();
    GI.mark_steps_shape r.memory.nursery r.memory.major g1 r.free_list r.scan_pos sp1;
    MPC.mark_steps_keep_blocks r.memory.major g1 r.scan_pos sp1;
    EM.mark_keeps_ephe_ok none r.memory.nursery r.memory.major g1 r.scan_pos sp1 w.hd w.el

/// **A mark slice** (no ephemeron marking: it may end marking only where
/// the ephemeron marking would darken nothing, `wstep`'s `datas_guarded`).
#push-options "--z3rlimit 60 --fuel 0 --ifuel 1"
let mark_slice_keeps (none: U64.t) (w: wstate) (b: nat) (w': wstate)
  : Lemma (requires einv none w /\ w.rs.phase == Ph.Marking /\ estep none w (W (Ev (Slice b))) w')
          (ensures einv none w')
  = let r = w.rs in
    let r' = w'.rs in
    assert (GI.mark_slice_post r.memory.major r.scan_pos r.free_list b
              r'.memory.major r'.scan_pos r'.free_list r'.phase);
    mark_steps_facts none w r'.memory.major r'.scan_pos;
    GI.mark_slice_shape r.memory.nursery r.memory.major r.scan_pos r.free_list b
      r'.memory.major r'.scan_pos r'.free_list r'.phase;
    marking_after none w w'
#pop-options

/// **A mark slice with the ephemeron marking.**
#push-options "--z3rlimit 80 --fuel 0 --ifuel 1"
let ephe_mark_keeps (none: U64.t) (w: wstate) (fuel budget: nat) (w': wstate)
  : Lemma (requires einv none w /\ estep none w (EpheMark fuel budget) w')
          (ensures einv none w')
  = let r = w.rs in
    let ms = r.memory.nursery in
    let g' = w'.rs.memory.major in
    let sp' = w'.rs.scan_pos in
    let ph' = w'.rs.phase in
    let aux (g1: heap) (sp1: MP.scan_pos)
      : Lemma (requires S.mark_steps r.memory.major r.scan_pos g1 sp1 /\ sp' == sp1 /\
                        (g' == g1 \/ (g' == fst (darken_go g1 w.hd fuel) /\ S.mark_weight g' < S.mark_weight g1)) /\
                        (ph' == Ph.Marking \/
                         (ph' == Ph.Sweeping zero_addr /\ g' == g1 /\ Mark.noGreyObjects g' /\ sp' == MP.scan_none /\
                          (forall (x: obj_addr). L.memP x w.el ==> not (to_darken g' x)))))
              (ensures einv none w')
      = mark_steps_facts none w g1 sp1;
        darken_go_facts ms g1 r.free_list sp1 w.hd fuel;
        EM.darken_go_ok none ms g1 w.hd w.el w.hd w.el fuel;
        recoloured_trans r.memory.major g1 (fst (darken_go g1 w.hd fuel));
        if Ph.Sweeping? ph' then begin
          GI.marking_done_shape ms g1 r.free_list sp1 sp';
          not_to_darken_guarded g' w.el
        end;
        marking_after none w w'
    in
    FStar.Classical.forall_intro_2 (fun g1 sp1 -> FStar.Classical.move_requires (aux g1) sp1)
#pop-options

/// ---------------------------------------------------------------------------
/// Along ephemeron runs
/// ---------------------------------------------------------------------------

/// **Every step keeps the invariant.**
#push-options "--z3rlimit 60 --fuel 0 --ifuel 2"
let estep_keeps (none: U64.t) (w: wstate) (e: eevent) (w': wstate)
  : Lemma (requires einv none w /\ estores_ok w e /\ estep none w e w')
          (ensures einv none w')
  = match e with
    | W (Ev (Slice b)) ->
      if Ph.Marking? w.rs.phase then mark_slice_keeps none w b w'
      else wevent_keeps none w (Ev (Slice b)) w'
    | W e' -> wevent_keeps none w e' w'
    | EMinor roots es drs -> eminor_keeps none w roots es drs w'
    | EpheMark fuel budget -> ephe_mark_keeps none w fuel budget w'
    | _ -> data_keeps none w e w'
#pop-options

/// **The safety theorem of ephemerons with data**: along an ephemeron run
/// whose program stores only values naming blocks in use, the collector's
/// shape, the invariant of the ephemerons (data included) and the
/// remembered slots hold at every state (and idle and mid-sweep, the whole
/// run invariant against the anchored history: `to_winv`).
#push-options "--z3rlimit 20 --fuel 1 --ifuel 1"
let erun_step (none: U64.t) (#w0: wstate) (#es: list eevent) (#w1: wstate)
              (rn: erun none w0 es w1) (e: eevent) (w2: wstate) (p: squash (estep none w1 e w2))
  : Lemma (estores_along none (EStep rn e w2 p) <==> estores_along none rn /\ estores_ok w1 e)
  = ()
#pop-options

#push-options "--z3rlimit 40 --fuel 0 --ifuel 1"
let rec einv_along (none: U64.t) (#w0: wstate) (#es: list eevent) (#w1: wstate) (rn: erun none w0 es w1)
  : Lemma (requires einv none w0 /\ estores_along none rn)
          (ensures einv none w1)
          (decreases rn)
  = match rn with
    | EDone _ -> ()
    | EStep #_ #_ #_ #w1' rn' e w2 p ->
      erun_step none rn' e w2 p;
      einv_along none rn';
      estep_keeps none w1' e w2
#pop-options

/// The initial state (`winv_initial`).
let einv_initial (none: U64.t)
  : Lemma (requires none_ok none)
          (ensures einv none (wstart (initial_state ())))
  = winv_initial none;
    of_winv none (wstart (initial_state ())) (H.initial_history ())

/// ---------------------------------------------------------------------------
/// The bridge's obligations
/// ---------------------------------------------------------------------------

/// Removing a value from a list without repeats.
let rec remove_one (v: U64.t) (l: list obj_addr) : list obj_addr =
  match l with
  | [] -> []
  | x :: t -> if x = v then t else x :: remove_one v t

let rec remove_one_facts (v: U64.t) (l: list obj_addr)
  : Lemma (requires L.noRepeats l)
          (ensures L.noRepeats (remove_one v l) /\
                   L.length (remove_one v l) + (if L.existsb (fun (y: obj_addr) -> y = v) l then 1 else 0) == L.length l /\
                   (forall (y: obj_addr). L.mem y (remove_one v l) <==> (L.mem y l /\ y <> v)))
  = match l with
    | [] -> ()
    | x :: t -> remove_one_facts v t

/// **A list without repeats of words below `n` has at most `n` of them.**
let rec distinct_bound (l: list obj_addr) (n: nat)
  : Lemma (requires n < pow2 64 /\ L.noRepeats l /\ (forall (y: obj_addr). L.mem y l ==> U64.v y < n))
          (ensures L.length l <= n)
          (decreases n)
  = if n = 0 then (match l with [] -> () | _ :: _ -> ())
    else begin
      let v = U64.uint_to_t (n - 1) in
      remove_one_facts v l;
      distinct_bound (remove_one v l) (n - 1)
    end

/// **What `ephe_mark_slice` asks of the state** (bridge obligation (a)):
/// the list is well formed stop-the-world, no block is infix, and it is
/// shorter than any fuel the bridge passes (`UINT64_MAX`).
let mark_pre (none: U64.t) (w: wstate)
  : Lemma (requires einv none w /\ w.rs.phase == Ph.Marking /\ ~w.clean_due)
          (ensures ephe_ok none free_stw w.rs.memory.nursery w.rs.memory.major w.hd w.el /\
                   no_infix_block w.rs.memory.major /\
                   L.length w.el <= heap_size /\ L.length w.el <= pow2 64 - 1 /\
                   GI.phase_shape w.rs.memory.nursery w.rs.memory.major w.rs.free_list Ph.Marking w.rs.scan_pos)
  = shape_facts w.rs;
    GI.phase_free_marking ();
    distinct_bound w.el heap_size

/// **What the release asks** (bridge obligation (b)): data slots `es` of
/// the remembered slots exist (`data_of`), and each is the data address of
/// a listed ephemeron (`release_listed`), so `WD.release_ok` applies.
let data_of_exists (g: heap) (el: list obj_addr) (sl: seq U64.t)
  : Lemma (requires WM.slots_ok g el sl)
          (ensures exists (es: seq U64.t). data_of g el sl es)
  = let p (j: nat{j < Seq.length sl}) (x: obj_addr) : prop =
      exists (i: nat). L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) /\
        U64.v (Seq.index sl j) == U64.v x + i * 8 in
    let pick (j: nat{j < Seq.length sl}) : GTot U64.t =
      assert (WM.key_slot_of g el (Seq.index sl j));
      let x = FStar.IndefiniteDescription.indefinite_description_ghost obj_addr (p j) in
      U64.uint_to_t (U64.v x + 8)
    in
    let es = Seq.init_ghost (Seq.length sl) pick in
    Seq.init_ghost_index (Seq.length sl) pick;
    assert (data_of g el sl es)

/// The data slot of a key slot is unique: two blocks of the walk whose
/// bodies hold the same word are the same block.
let same_slot (g: heap) (x y: obj_addr) (i j: nat)
  : Lemma (requires Seq.mem x (objects zero_addr g) /\ Seq.mem y (objects zero_addr g) /\
                    i < U64.v (wosize_of_object x g) /\ j < U64.v (wosize_of_object y g) /\
                    U64.v x + i * 8 == U64.v y + j * 8)
          (ensures x == y)
  = hd_address_spec x; hd_address_spec y;
    let p = U64.v x + i * 8 in
    assert (LL.in_extent g x p /\ LL.in_extent g y p);
    if x <> y then SPC.extents_disjoint g x y p

/// ... so `data_of` determines the data slots: the bridge's `ephe + 8`,
/// for the entry `{ephe, offset}` of a listed `ephe` with `ephe + offset`
/// the remembered slot, is the one `data_of` names.
let data_of_unique (none: U64.t) (free: free_def) (ms: minor_state) (g: heap) (hd: U64.t)
                   (el: list obj_addr) (sl es: seq U64.t) (j: nat) (y: obj_addr) (k: nat)
  : Lemma (requires free_def_ok free /\ ephe_ok none free ms g hd el /\ data_of g el sl es /\
                    j < Seq.length sl /\ L.memP y el /\ k < U64.v (wosize_of_object y g) /\
                    U64.v (Seq.index sl j) == U64.v y + k * 8)
          (ensures U64.v (Seq.index es j) == U64.v y + 8)
  = segment_mem free g hd el 0UL;
    let aux (x: obj_addr) (i: nat)
      : Lemma (requires L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) /\
                        U64.v (Seq.index sl j) == U64.v x + i * 8 /\ U64.v (Seq.index es j) == U64.v x + 8)
              (ensures U64.v (Seq.index es j) == U64.v y + 8)
      = eblock_of_ephe free g x; eblock_of_ephe free g y;
        same_slot g x y i k
    in
    FStar.Classical.forall_intro_2 (fun x i -> FStar.Classical.move_requires (aux x) i)

/// ---------------------------------------------------------------------------
/// Ephemeron-free runs are base runs
/// ---------------------------------------------------------------------------

/// No ephemeron event: base events, cleans, minor collections and mark
/// slices with the ephemeron marking (with no ephemeron they are a minor
/// collection and a mark slice).
let rec ephe_free_events (es: list eevent) : bool =
  match es with
  | [] -> true
  | W (Ev _) :: tl | W Clean :: tl | EMinor _ _ _ :: tl | EpheMark _ _ :: tl -> ephe_free_events tl
  | _ -> false

let base_of (e: eevent) : list event =
  match e with
  | W (Ev e') -> [e']
  | EMinor roots _ _ -> [Minor roots]
  | EpheMark _ _ -> [Slice 0]
  | _ -> []

let rec ebase_events (es: list eevent) : list event =
  match es with
  | [] -> []
  | e :: tl -> L.append (base_of e) (ebase_events tl)

let rec ephe_free_append (es1 es2: list eevent)
  : Lemma (ephe_free_events (L.append es1 es2) == (ephe_free_events es1 && ephe_free_events es2) /\
           ebase_events (L.append es1 es2) == L.append (ebase_events es1) (ebase_events es2))
  = match es1 with
    | [] -> ()
    | e :: tl -> ephe_free_append tl es2; L.append_assoc (base_of e) (ebase_events tl) (ebase_events es2)

/// With no ephemeron, the pass darkens nothing.
let darken_go_nil (g: heap) (fuel: nat)
  : Lemma (darken_go g 0UL fuel == (g, false))
  = ()

/// One ephemeron-free step is a base step, or none.
#push-options "--z3rlimit 60 --fuel 1 --ifuel 2"
let base_step (none: U64.t) (w: wstate) (e: eevent) (w': wstate)
  : Lemma (requires w.el == [] /\ w.hd == 0UL /\ Seq.length w.eslots == 0 /\
                    ephe_free_events [e] /\ estep none w e w')
          (ensures w'.el == [] /\ w'.hd == 0UL /\ Seq.length w'.eslots == 0 /\
                   (match base_of e with
                    | [] -> w'.rs == w.rs
                    | [e'] -> step w.rs e' w'.rs
                    | _ -> False))
  = match e with
    | W (Ev _) -> ()
    | W Clean ->
      clean_nil none w.rs.memory.major (pow2 64 - 1);
      with_major_same w.rs
    | EMinor roots es drs ->
      minor_fix_nil none w.rs roots w.eslots
    | EpheMark fuel budget ->
      darken_go_nil w.rs.memory.major fuel;
      let r = w.rs in
      let r' = w'.rs in
      let aux (g1: heap) (sp1: MP.scan_pos)
        : Lemma (requires S.mark_steps r.memory.major r.scan_pos g1 sp1 /\ r'.scan_pos == sp1 /\
                          (r'.memory.major == g1 \/
                           (r'.memory.major == fst (darken_go g1 w.hd fuel) /\
                            S.mark_weight r'.memory.major < S.mark_weight g1)) /\
                          (r'.phase == Ph.Marking \/
                           (r'.phase == Ph.Sweeping zero_addr /\ r'.memory.major == g1 /\
                            Mark.noGreyObjects r'.memory.major /\ r'.scan_pos == MP.scan_none)))
                (ensures step r (Slice 0) r')
        = darken_go_nil g1 fuel
      in
      FStar.Classical.forall_intro_2 (fun g1 sp1 -> FStar.Classical.move_requires (aux g1) sp1)
#pop-options

/// **An ephemeron run with no ephemeron and no ephemeron event is a base
/// run** (`GC.Gen.Run.Step.run`) over the same real states, of its base
/// events: `run_invariant_along`, the simulation, observational equivalence
/// and the end-to-end theorems apply to it unchanged.
#push-options "--z3rlimit 60 --fuel 1 --ifuel 1"
let rec project (none: U64.t) (#w0: wstate) (#es: list eevent) (#w1: wstate) (rn: erun none w0 es w1)
  : Pure (run w0.rs (ebase_events es) w1.rs)
         (requires w0.el == [] /\ w0.hd == 0UL /\ Seq.length w0.eslots == 0 /\ ephe_free_events es)
         (ensures fun _ -> w1.el == [] /\ w1.hd == 0UL /\ Seq.length w1.eslots == 0)
         (decreases rn)
  = match rn with
    | EDone _ -> Done w0.rs
    | EStep #_ #_ #es' #w1' rn' e w2 _ ->
      ephe_free_append es' [e];
      let p : run w0.rs (ebase_events es') w1'.rs = project none rn' in
      base_step none w1' e w2;
      assert_norm (ebase_events [e] == L.append (base_of e) []);
      L.append_l_nil (base_of e);
      match base_of e with
      | [] ->
        L.append_l_nil (ebase_events es');
        coerce_eq #(run w0.rs (ebase_events es') w1'.rs) #(run w0.rs (ebase_events es) w2.rs) () p
      | [e'] ->
        let q : run w0.rs (L.append (ebase_events es') [e']) w2.rs = Step p e' w2.rs () in
        coerce_eq #(run w0.rs (L.append (ebase_events es') [e']) w2.rs) #(run w0.rs (ebase_events es) w2.rs) () q
#pop-options
