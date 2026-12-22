/// ---------------------------------------------------------------------------
/// GC.Gen.Run.WeakRun - runs with weak arrays
/// ---------------------------------------------------------------------------
///
/// The runs of `GC.Gen.Run.Step` (`run`, over `event`) are unchanged; this
/// module adds, beside them, runs of a program that also uses weak arrays
/// (`wrun`, over `wevent`): the real state (`real_state`) together with the
/// ephemeron list head (`caml_ephe_list_head`), the ghost list of ephemerons,
/// the remembered key slots (`Caml_state->ephe_ref_table`) and whether
/// marking has ended without the clean having run.  A weak event is
///
///   * a base event (`Ev e`), on the real state -- a minor collection is
///     followed by the pass over the remembered key slots
///     (`GC.Gen.Run.WeakMinor.minor_fix`); a slice that ends marking makes
///     the clean due, and nothing but the clean may follow it.  It may end
///     marking only where the data of no listed live ephemeron names a white
///     block with all its keys live (`datas_guarded`: the ephemeron marking
///     would darken nothing; for a weak array, whose data is `none`, always),
///     since the clean releases the data on a dead key alone;
///   * `WeakCreate` (`Weak.create`: a major block of `Abstract_tag`, its link
///     the old head, its keys `none`, made the new head), `WeakSet` (a raw
///     store into a key, the slot remembered if the value is young),
///     `WeakGet` (a read), at the stop-the-world program's points (`Idle`);
///   * `Clean` (`GC.Gen.Ephe.Defs.clean`), when due.
///
/// While there is a weak array, the program runs only at `Idle` (weak arrays
/// are stop-the-world: weak.c refuses `Weak.create` under
/// `VERGC_MAJOR=incremental`); with none, a base event is allowed whenever
/// the base run allows it.
///
/// **`wrun_invariant_along`**: along a weak run, the run invariant
/// (`GC.Gen.Run.Invariant.run_invariant`, with the history of the base
/// events) and the invariant of weak arrays (`GC.Gen.Ephe.ephe_ok`, at the
/// phase's notion of free; at `free_stw` while the clean is due) hold, with
/// every key in the nursery remembered.  `weak_get_storable`: what
/// `Weak.get` returns may be stored by the program (it is kept, and
/// storable).
///
/// **Weak-free runs** (`project`): a weak run with no weak array and no
/// weak event is a base run over the same real states (its clean steps
/// change nothing), so `run`, the simulation, observational equivalence and
/// the end-to-end theorems apply to it as they stand.

module GC.Gen.Run.WeakRun

open FStar.Seq
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.MinorHeap
open GC.Gen.Run.Step
open GC.Gen.Ephe.Defs
open GC.Gen.Ephe

module U64 = FStar.UInt64
module L = FStar.List.Tot
module SPI = GC.Spec.SweepPhase.Intrinsic
module SPM = GC.Spec.SweepPhase.Mutator
module Ph = GC.Spec.Phase
module MP = GC.Spec.MarkPhase
module MPC = GC.Spec.MarkPhase.Completeness
module SL = GC.Spec.SweepPhase.Slice
module FS = GC.Spec.FusedSweep
module GI = GC.Gen.Incremental
module GB = GC.Gen.Barrier
module GBase = GC.Gen.Base
module GenInv = GC.Gen.HeapInvariant
module GMS = GC.Gen.MarkPhase.Safety
module I = GC.Model.Ideal
module H = GC.Gen.Run.History
module PD = GC.Gen.Run.Invariant.Defs
module PI = GC.Gen.Run.Invariant
module PW = GC.Gen.Run.Invariant.Write
module AL = GC.Gen.Run.Invariant.Allocator
module SS = GC.Gen.Run.Simulation.Steps
module RW = GC.Gen.Run.Weak
module WM = GC.Gen.Run.WeakMinor
module WC = GC.Gen.Run.WeakClean
module W = GC.Spec.Walk
module Promote = GC.Gen.Promote

/// ---------------------------------------------------------------------------
/// States, events, steps
/// ---------------------------------------------------------------------------

noeq type wstate = {
  rs: real_state;            // the real state
  hd: U64.t;                 // caml_ephe_list_head
  el: list obj_addr;         // the ephemerons, from the head (ghost)
  eslots: seq U64.t;         // Caml_state->ephe_ref_table: remembered key slots
  clean_due: bool;           // marking has ended; the clean has not run
}

noeq type wevent =
  | Ev : e: event -> wevent
  | WeakCreate : size: nat -> a: obj_addr -> wevent
  | WeakSet : x: obj_addr -> i: nat -> v: U64.t -> wevent
  | WeakGet : x: obj_addr -> i: nat -> wevent
  | Clean : wevent

/// What counts as free for the keys: the phase's notion, but at the end of
/// marking (before the clean) the stop-the-world one.
let weak_free (w: wstate) : free_def =
  if w.clean_due then free_stw else GI.phase_free w.rs.phase

/// Store `v` into field `i` of `x`.
let set_field (g: heap) (x: obj_addr) (i: nat) (v: U64.t) : GTot heap =
  let p = U64.v x + i * 8 in
  if p + 8 <= heap_size && p % 8 = 0 then write_word g (U64.uint_to_t p) v else g

/// A new ephemeron's fields: the old head, then `none`.
let ephe_init (none hd: U64.t) (size: nat) : seq U64.t =
  if size = 0 then Seq.empty else Seq.cons hd (Seq.create (size - 1) none)

let abstract_tag_t : I.tag_t = abstract_tag

/// A base event's conditions in a weak run.
let ev_ok (w: wstate) (e: event) : prop =
  ~w.clean_due /\
  (is_program_event e /\ Cons? w.el ==> w.rs.phase == Ph.Idle) /\
  (match e with Write (Major x) _ _ -> ~(L.memP x w.el) | _ -> True)

/// The program's points, stop-the-world.
let at_program_point (w: wstate) : prop = w.rs.phase == Ph.Idle /\ ~w.clean_due

let wstep (none: U64.t) (w: wstate) (e: wevent) (w': wstate) : prop =
  match e with
  | Ev (Minor roots) ->
      ev_ok w (Minor roots) /\ minor_step w.rs roots (WM.minor_after w.rs roots) /\
      w' == { w with rs = WM.with_major (WM.minor_after w.rs roots) (WM.minor_fix none w.rs roots w.eslots);
                     eslots = Seq.empty }
  | Ev (Slice b) ->
      ev_ok w (Slice b) /\ step w.rs (Slice b) w'.rs /\
      (Ph.Marking? w.rs.phase /\ Ph.Sweeping? w'.rs.phase ==> datas_guarded w'.rs.memory.major w.el) /\
      w' == { w with rs = w'.rs; clean_due = (Ph.Marking? w.rs.phase && Ph.Sweeping? w'.rs.phase) }
  | Ev e ->
      ev_ok w e /\ step w.rs e w'.rs /\ w' == { w with rs = w'.rs }
  | WeakCreate size a ->
      at_program_point w /\ size >= 2 /\ ~(is_allocated w.rs.memory (Major a)) /\
      step w.rs (Alloc InMajor abstract_tag_t size (ephe_init none w.hd size) (Major a)) w'.rs /\
      is_allocated w'.rs.memory (Major a) /\
      w' == { w with rs = w'.rs; hd = a; el = a :: w.el }
  | WeakSet x i v ->
      at_program_point w /\ L.memP x w.el /\ 1 <= i /\ i < U64.v (wosize_of_object x w.rs.memory.major) /\
      storable_value w.rs v /\
      w' == { w with rs = WM.with_major w.rs (set_field w.rs.memory.major x i v);
                     eslots = if GB.is_young v then Seq.snoc w.eslots (major_slot x i) else w.eslots }
  | WeakGet x i ->
      at_program_point w /\ L.memP x w.el /\ 1 <= i /\ i < U64.v (wosize_of_object x w.rs.memory.major) /\
      w' == w
  | Clean ->
      w.clean_due /\
      (let (g', hd') = clean none w.rs.memory.major w.hd (pow2 64 - 1) in
       w' == { w with rs = WM.with_major w.rs g'; hd = hd'; el = kept_of w.rs.memory.major w.el;
                      clean_due = false })

noeq type wrun (none: U64.t) : wstate -> list wevent -> wstate -> Type =
  | WDone : w: wstate -> wrun none w [] w
  | WStep : #w0: wstate -> #es: list wevent -> #w1: wstate ->
            wrun none w0 es w1 -> e: wevent -> w2: wstate ->
            squash (wstep none w1 e w2) -> wrun none w0 (L.append es [e]) w2

/// The history: a base event's, Weak.create's allocation's; the others keep it.
let wupdate_history (none: U64.t) (h: H.cycle_history) (w: wstate) (e: wevent) (w': wstate) : GTot H.cycle_history =
  match e with
  | Ev (Minor roots) -> H.update_history h w.rs (Minor roots) (WM.minor_after w.rs roots)
  | Ev e -> H.update_history h w.rs e w'.rs
  | WeakCreate size a -> H.update_history h w.rs (Alloc InMajor abstract_tag_t size (ephe_init none w.hd size) (Major a)) w'.rs
  | _ -> h

let rec whistory_along (none: U64.t) (h0: H.cycle_history) (#w0: wstate) (#es: list wevent) (#w1: wstate)
                       (rn: wrun none w0 es w1)
  : GTot H.cycle_history (decreases rn) =
  match rn with
  | WDone _ -> h0
  | WStep #_ #_ #_ #w1' rn' e w2 _ -> wupdate_history none (whistory_along none h0 rn') w1' e w2

/// What the program owes: a base event's stores are kept (`stores_in_kept`).
let wstores_in_kept (w: wstate) (h: H.cycle_history) (e: wevent) : prop =
  match e with
  | Ev e -> PD.stores_in_kept w.rs h e
  | _ -> True

let rec wstores_along (none: U64.t) (h0: H.cycle_history) (#w0: wstate) (#es: list wevent) (#w1: wstate)
                      (rn: wrun none w0 es w1)
  : GTot prop (decreases rn) =
  match rn with
  | WDone _ -> True
  | WStep #_ #_ #_ #w1' rn' e _ _ -> wstores_along none h0 rn' /\ wstores_in_kept w1' (whistory_along none h0 rn') e

/// ---------------------------------------------------------------------------
/// The invariant
/// ---------------------------------------------------------------------------

/// **The invariant of a weak run.**
let winv (none: U64.t) (w: wstate) (h: H.cycle_history) : prop =
  let ms = w.rs.memory.nursery in
  let g = w.rs.memory.major in
  PD.run_invariant w.rs h /\ none_ok none /\
  ephe_ok none (weak_free w) ms g w.hd w.el /\
  (w.clean_due ==> w.rs.phase == Ph.Sweeping zero_addr /\ datas_guarded g w.el) /\
  WM.slots_ok g w.el w.eslots /\ WM.young_covered g w.el w.eslots /\
  (~(Ph.Idle? w.rs.phase) ==> Seq.length w.eslots == 0) /\
  (Seq.length (minor_objects ms) == 0 ==> Seq.length w.eslots == 0)

/// ---------------------------------------------------------------------------
/// Generic transports
/// ---------------------------------------------------------------------------

/// With no ephemeron, `ephe_ok` says only that the head is 0.
let ephe_ok_nil (none: U64.t) (free: free_def) (ms: minor_state) (g: heap) (hd: U64.t)
  : Lemma (ephe_ok none free ms g hd [] <==> none_ok none /\ hd == 0UL)
  = ()

/// The listed ephemerons keep their sizes and fields: so do the slots and
/// the coverage.
let slots_transport (g g': heap) (el: list obj_addr) (sl: seq U64.t)
  : Lemma (requires WM.slots_ok g el sl /\ WM.young_covered g el sl /\
                    (forall (x: obj_addr). L.memP x el ==>
                       wosize_of_object x g' == wosize_of_object x g /\
                       (forall (j: nat). j < U64.v (wosize_of_object x g) ==> field g' x j == field g x j)))
          (ensures WM.slots_ok g' el sl /\ WM.young_covered g' el sl)
  = WM.slots_transport g g' el sl

/// The fields of the listed ephemerons, across a change that keeps the
/// blocks in use.
let listed_fields_kept (free free': free_def) (g g': heap) (hd: U64.t) (el: list obj_addr) (none: U64.t)
                       (ms: minor_state)
  : Lemma (requires free_def_ok free /\ blocks_kept free free' g g' /\ ephe_ok none free ms g hd el)
          (ensures forall (x: obj_addr). L.memP x el ==>
                     wosize_of_object x g' == wosize_of_object x g /\
                     (forall (j: nat). j < U64.v (wosize_of_object x g) ==> field g' x j == field g x j))
  = segment_mem free g hd el 0UL;
    let one (x: obj_addr) : Lemma (requires L.memP x el)
                                  (ensures wosize_of_object x g' == wosize_of_object x g /\
                                           (forall (j: nat). j < U64.v (wosize_of_object x g) ==> field g' x j == field g x j))
      = eblock_of_ephe free g x;
        block_fields_kept free free' g g' x 0;
        let f (j: nat) : Lemma (j < U64.v (wosize_of_object x g) ==> field g' x j == field g x j)
          = if j < U64.v (wosize_of_object x g) then block_fields_kept free free' g g' x j in
        FStar.Classical.forall_intro f
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires one)

/// **Recolouring** (root darkening, mark moves) keeps `ephe_ok`
/// stop-the-world, and the listed fields.
let recolour_keeps (none: U64.t) (ms: minor_state) (g g': heap) (hd: U64.t) (el: list obj_addr)
  : Lemma (requires objects zero_addr g' == objects zero_addr g /\
                    (forall (x: obj_addr). Seq.mem x (objects zero_addr g) ==>
                       SPI.same_block g g' (hd_address x) /\ (is_blue x g' <==> is_blue x g)) /\
                    no_infix_block g /\ ephe_ok none free_stw ms g hd el)
          (ensures no_infix_block g' /\ ephe_ok none free_stw ms g' hd el /\
                   blocks_kept free_stw free_stw g g')
  = free_stw_ok ();
    GC.Gen.Ephe.Mark.recoloured_no_infix g g';
    ephe_transport none free_stw free_stw ms g g' hd el

/// ---------------------------------------------------------------------------
/// The program's events (`ephe_ok` across allocation and other writes)
/// ---------------------------------------------------------------------------

/// A direct major allocation is a frame (`AL.frame`).
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let alloc_frame_of (r r': real_state) (tag: I.tag_t) (size: nat) (init: seq U64.t)
  : Lemma (requires major_alloc_step r tag size init r')
          (ensures exists (a: obj_addr). AL.frame r.memory.major r'.memory.major a /\
                                    is_allocated r'.memory (Major a) /\ ~(is_allocated r.memory (Major a)) /\
                                    tag_of_object a r'.memory.major == tag /\
                                    U64.v (wosize_of_object a r'.memory.major) == size /\
                                    (forall (i: nat). i < size ==> block_field r'.memory (Major a) i == Seq.index init i))
  = eliminate exists (a: obj_addr).
      was_free r.memory.major r'.memory.major a /\
      is_allocated r'.memory (Major a) /\
      tag_of_object a r'.memory.major == tag /\ U64.v (wosize_of_object a r'.memory.major) == size /\
      color_of_object a r'.memory.major == Ph.allocation_color r.phase (hd_address a) /\
      (forall (i: nat). i < size ==> block_field r'.memory (Major a) i == Seq.index init i) /\
      (forall (x: obj_addr). x <> a ==>
         (is_allocated r.memory (Major x) <==> is_allocated r'.memory (Major x)) /\
         (is_allocated r.memory (Major x) ==> same_block r.memory.major r'.memory.major x)) /\
      r'.ref_table == (if I.tag_scannable tag then Seq.append r.ref_table (young_slots a init)
                       else r.ref_table)
    with SS.was_free_not_allocated r r' a
#pop-options

/// **A major allocation keeps `ephe_ok`** and the listed fields.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let major_alloc_keeps (none: U64.t) (r r': real_state) (tag: I.tag_t) (size: nat) (init: seq U64.t)
                      (hd: U64.t) (el: list obj_addr)
  : Lemma (requires major_alloc_step r tag size init r' /\ PD.phase_shape r /\ PD.phase_shape r' /\
                    ephe_ok none (GI.phase_free r.phase) r.memory.nursery r.memory.major hd el)
          (ensures ephe_ok none (GI.phase_free r'.phase) r'.memory.nursery r'.memory.major hd el /\
                   blocks_kept (GI.phase_free r.phase) (GI.phase_free r.phase) r.memory.major r'.memory.major)
  = let free = GI.phase_free r.phase in
    let g = r.memory.major in
    let g' = r'.memory.major in
    WM.minor_pre r; WM.minor_pre r';
    alloc_frame_of r r' tag size init;
    eliminate exists (a: obj_addr). AL.frame g g' a /\
                                    is_allocated r'.memory (Major a) /\ ~(is_allocated r.memory (Major a)) /\
                                    tag_of_object a g' == tag /\ U64.v (wosize_of_object a g') == size /\
                                    (forall (i: nat). i < size ==> block_field r'.memory (Major a) i == Seq.index init i)
    with FStar.Classical.forall_intro (AL.frame_in_use free g g' a);
    ephe_transport none free free r.memory.nursery g g' hd el
#pop-options

/// A body write into a block that is not a closure keeps the closures'
/// blocks and every header.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let heads_kept_write (free: free_def) (g: heap) (x: obj_addr) (i: nat) (v: U64.t)
  : Lemma (requires body_write_pre g x i)
          (ensures SPI.heads_kept free g (write_word g (field_addr g x i) v) /\
                   SPI.same_heads g (write_word g (field_addr g x i) v))
  = let a = field_addr g x i in
    let g' = write_word g a v in
    body_write g 0UL x i v;
    SPI.same_heads_facts g g';
    let aux (y: obj_addr)
      : Lemma (in_use free g y ==>
                 read_word g' (hd_address y) == read_word g (hd_address y) /\
                 (is_closure y g ==> SPI.same_block g g' (hd_address y)))
      = if in_use free g y && is_closure y g && Seq.mem y (objects zero_addr g) then begin
          let q = hd_address y in
          let inner (b: hp_addr)
            : Lemma (U64.v q < U64.v b /\ U64.v b < W.bnext g q ==> read_word g' b == read_word g b)
            = if U64.v q < U64.v b && U64.v b < W.bnext g q then begin
                SPM.other_body g x y a;
                if b <> a then write_other g a b v
              end
          in
          FStar.Classical.forall_intro inner;
          same_header g g' y
        end
    in
    FStar.Classical.forall_intro aux
#pop-options

/// **A program write into a block that is not listed keeps `ephe_ok`** and
/// the listed fields.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let write_other_keeps (none: U64.t) (free: free_def) (ms: minor_state) (g: heap) (x: obj_addr) (i: nat) (v: U64.t)
                      (hd: U64.t) (el: list obj_addr)
  : Lemma (requires free_def_ok free /\ no_infix_block g /\ body_write_pre g x i /\ ~(L.memP x el) /\
                    ephe_ok none free ms g hd el)
          (ensures (let g' = write_word g (field_addr g x i) v in
                    ephe_ok none free ms g' hd el /\
                    (forall (y: obj_addr). L.memP y el ==>
                       wosize_of_object y g' == wosize_of_object y g /\
                       (forall (j: nat). j < U64.v (wosize_of_object y g) ==> field g' y j == field g y j))))
  = let a = field_addr g x i in
    let g' = write_word g a v in
    heads_kept_write free g x i v;
    body_write g 0UL x i v;
    SPI.same_heads_facts g g';
    SPM.same_heads_part4 g g';
    segment_mem free g hd el 0UL;
    let lf (y: obj_addr) : Lemma (requires L.memP y el)
                                 (ensures is_ephe free g' y /\ wosize_of_object y g' == wosize_of_object y g /\
                                          (forall (j: nat). j < U64.v (wosize_of_object y g) ==> field g' y j == field g y j))
      = eblock_of_ephe free g y; same_heads_obj g g' y in
    FStar.Classical.forall_intro (FStar.Classical.move_requires lf);
    segment_frame free free g g' hd el 0UL;
    let keys (y: obj_addr) : Lemma (requires L.memP y el) (ensures keys_ok free ms g' y)
      = lf y;
        let k (j: nat) : Lemma (1 <= j /\ j < U64.v (wosize_of_object y g') ==> key_ok free ms g' (field g' y j))
          = if 1 <= j && j < U64.v (wosize_of_object y g') then
              SPI.storable_transfer g g' free free (field g y j)
        in
        FStar.Classical.forall_intro k
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires keys)
#pop-options

/// **The nursery's changes keep `ephe_ok`**: a key in the nursery still
/// names a nursery object (`PW.resolve_kept`).
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let nursery_keeps (none: U64.t) (free: free_def) (ms ms': minor_state) (g: heap) (hd: U64.t) (el: list obj_addr)
  : Lemma (requires GenInv.minor_heap_shape ms /\ GenInv.minor_heap_shape ms' /\
                    (forall (y: U64.t). Seq.mem y (minor_objects ms) ==> Seq.mem y (minor_objects ms')) /\
                    (forall (y: U64.t) (j: nat). Seq.mem y (minor_objects ms) /\ minor_tag ms y == 247 /\
                       j < minor_wosize ms y ==> minor_read_field ms' y j == minor_read_field ms y j) /\
                    ephe_ok none free ms g hd el)
          (ensures ephe_ok none free ms' g hd el)
  = let keys (y: obj_addr) : Lemma (requires L.memP y el) (ensures keys_ok free ms' g y)
      = let k (j: nat) : Lemma (1 <= j /\ j < U64.v (wosize_of_object y g) ==> key_ok free ms' g (field g y j))
          = if 1 <= j && j < U64.v (wosize_of_object y g) && GB.is_young (field g y j) then
              PW.resolve_kept ms ms' (GBase.to_minor_offset (field g y j))
        in
        FStar.Classical.forall_intro k
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires keys)
#pop-options

/// ---------------------------------------------------------------------------
/// The collector's events
/// ---------------------------------------------------------------------------

/// **At the end of the sweep nothing is pending free**: the incremental
/// notion of free is the stop-the-world one.
let sweep_done_free (c: U64.t) (g: heap) (x: obj_addr)
  : Lemma (requires SPI.sweep_done c)
          (ensures in_use (SPI.free_incremental c) g x == in_use free_stw g x)
  = ()

/// The root darkening keeps `ephe_ok` and the listed fields.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let start_keeps_ephe (none: U64.t) (r r': real_state) (roots: seq U64.t) (hd: U64.t) (el: list obj_addr)
  : Lemma (requires PD.phase_shape r /\ start_step r roots r' /\
                    ephe_ok none (GI.phase_free r.phase) r.memory.nursery r.memory.major hd el)
          (ensures ephe_ok none (GI.phase_free r'.phase) r'.memory.nursery r'.memory.major hd el /\
                   blocks_kept free_stw free_stw r.memory.major r'.memory.major)
  = let g = r.memory.major in
    WM.minor_pre r;
    GI.phase_shape_idle r.memory.nursery g r.free_list r.scan_pos;
    GMS.start_keeps_blocks r.memory.nursery g r.free_list roots;
    recolour_keeps none r.memory.nursery g r'.memory.major hd el
#pop-options

/// **A slice keeps `ephe_ok`**: marking stop-the-world (also when it ends,
/// before the clean), a sweep slice at its cursor, and the last sweep slice
/// stop-the-world (`Idle`).  The listed fields stay.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let slice_keeps_ephe (none: U64.t) (r r': real_state) (budget: nat) (hd: U64.t) (el: list obj_addr)
  : Lemma (requires PD.phase_shape r /\ PD.phase_shape r' /\ slice_step r budget r' /\
                    ephe_ok none (GI.phase_free r.phase) r.memory.nursery r.memory.major hd el)
          (ensures (let ends_marking = Ph.Marking? r.phase && Ph.Sweeping? r'.phase in
                    let free' = if ends_marking then free_stw else GI.phase_free r'.phase in
                    ephe_ok none free' r'.memory.nursery r'.memory.major hd el /\
                    (ends_marking ==> r'.phase == Ph.Sweeping zero_addr) /\
                    (forall (x: obj_addr). L.memP x el ==>
                       wosize_of_object x r'.memory.major == wosize_of_object x r.memory.major /\
                       (forall (j: nat). j < U64.v (wosize_of_object x r.memory.major) ==>
                          field r'.memory.major x j == field r.memory.major x j))))
  = let g = r.memory.major in
    let g' = r'.memory.major in
    let ms = r.memory.nursery in
    let free = GI.phase_free r.phase in
    WM.minor_pre r; WM.minor_pre r';
    match r.phase with
    | Ph.Idle -> ()
    | Ph.Marking ->
      MPC.mark_steps_keep_blocks g g' r.scan_pos r'.scan_pos;
      recolour_keeps none ms g g' hd el;
      listed_fields_kept free_stw free_stw g g' hd el none ms
    | Ph.Sweeping c ->
      GI.phase_shape_sweeping ms g r.free_list c r.scan_pos;
      let (g1, fp1, st') = SL.sweep_slice g r.free_list (SPI.state_at g c) budget in
      SL.sweep_slice_phase g r.free_list c budget;
      assert (g1 == g');
      RW.sweep_keeps_ephe_ok none ms g r.free_list c budget g1 fp1 st' hd el;
      SPI.free_incremental_ok c;
      SPI.free_incremental_ok st'.FS.cursor;
      listed_fields_kept free (SPI.free_incremental st'.FS.cursor) g g' hd el none ms;
      if SPI.sweep_done st'.FS.cursor then begin
        free_stw_ok ();
        FStar.Classical.forall_intro (sweep_done_free st'.FS.cursor g');
        ephe_transport none (SPI.free_incremental st'.FS.cursor) free_stw ms g' g' hd el
      end
#pop-options

/// ---------------------------------------------------------------------------
/// The remembered slots
/// ---------------------------------------------------------------------------

/// No listed key is in the nursery.
let no_young (g: heap) (el: list obj_addr) : prop =
  forall (x: obj_addr) (i: nat). L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) ==> ~(GB.is_young (field g x i))

let covered_empty (g: heap) (el: list obj_addr)
  : Lemma (WM.young_covered g el Seq.empty <==> no_young g el)
  = ()

let slots_empty (g: heap) (el: list obj_addr)
  : Lemma (WM.slots_ok g el Seq.empty)
  = ()

/// With no ephemeron, nothing is remembered.
let slots_nil (g: heap) (sl: seq U64.t)
  : Lemma (requires WM.slots_ok g [] sl) (ensures Seq.length sl == 0)
  = if Seq.length sl > 0 then assert (WM.key_slot_of g [] (Seq.index sl 0))

/// With the nursery empty, `ephe_ok` leaves no young key.
let no_young_of_empty (none: U64.t) (free: free_def) (ms: minor_state) (g: heap) (hd: U64.t) (el: list obj_addr)
  : Lemma (requires ephe_ok none free ms g hd el /\ Seq.length (minor_objects ms) == 0)
          (ensures no_young g el)
  = let aux (x: obj_addr) (i: nat)
      : Lemma (L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) ==> ~(GB.is_young (field g x i)))
      = if L.memP x el && 1 <= i && i < U64.v (wosize_of_object x g) && GB.is_young (field g x i) then
          Seq.mem_index (resolve_minor ms (GBase.to_minor_offset (field g x i))) (minor_objects ms)
    in
    FStar.Classical.forall_intro_2 aux

let mem_nonempty (#a: eqtype) (s: seq a) (x: a)
  : Lemma (requires Seq.mem x s) (ensures Seq.length s > 0)
  = Seq.mem_index x s

/// ---------------------------------------------------------------------------
/// The collector's events keep the invariant
/// ---------------------------------------------------------------------------

let shape_of (r: real_state) (h: H.cycle_history)
  : Lemma (requires PD.run_invariant r h) (ensures PD.phase_shape r)
  = reveal_opaque (`%PD.run_invariant) PD.run_invariant

let listed_in_use (free: free_def) (g: heap) (el: list obj_addr)
  : Lemma (requires forall (x: obj_addr). L.memP x el ==> eblock g x /\ is_ephe free g x)
          (ensures forall (x: obj_addr). L.memP x el ==> eblock g x /\ in_use free g x)
  = ()

/// The minor collection and the pass, on the real state.
#push-options "--z3rlimit 100 --fuel 0 --ifuel 0"
let minor_core (none: U64.t) (r: real_state) (h: H.cycle_history) (roots: seq U64.t)
               (hd: U64.t) (el: list obj_addr) (sl: seq U64.t)
  : Lemma (requires PD.run_invariant r h /\ step r (Minor roots) (WM.minor_after r roots) /\
                    ephe_ok none (GI.phase_free r.phase) r.memory.nursery r.memory.major hd el /\
                    WM.slots_ok r.memory.major el sl /\ WM.young_covered r.memory.major el sl)
          (ensures (let r1 = WM.minor_after r roots in
                    let r2 = WM.with_major r1 (WM.minor_fix none r roots sl) in
                    PD.run_invariant r2 (H.update_history h r (Minor roots) r1) /\
                    r2.phase == r.phase /\
                    Seq.length (minor_objects r2.memory.nursery) == 0 /\
                    ephe_ok none (GI.phase_free r.phase) r2.memory.nursery r2.memory.major hd el /\
                    WM.slots_ok r2.memory.major el Seq.empty /\ WM.young_covered r2.memory.major el Seq.empty))
  = let r1 = WM.minor_after r roots in
    let h' = H.update_history h r (Minor roots) r1 in
    PI.minor_keeps_run_invariant r h roots r1;
    shape_of r h; shape_of r1 h';
    WM.minor_fix_ok none r roots hd el sl;
    WM.minor_result_is r roots;
    let res = minor_result r roots in
    let g2 = WM.minor_fix none r roots sl in
    listed_in_use (GI.phase_free r.phase) res.Promote.mc_major el;
    WM.fix_keeps_run_invariant none res.Promote.mc_fwd r1 h' el sl
      (WM.deltas_of r.memory.nursery r.memory.major sl);
    minor_reset_objects_empty r.memory.nursery;
    no_young_of_empty none (GI.phase_free r.phase) res.Promote.mc_minor g2 hd el;
    covered_empty g2 el;
    slots_empty g2 el
#pop-options

/// **A minor collection, then the pass over the remembered key slots.**
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let minor_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (roots: seq U64.t) (w': wstate)
  : Lemma (requires winv none w h /\ wstep none w (Ev (Minor roots)) w')
          (ensures winv none w' (wupdate_history none h w (Ev (Minor roots)) w'))
  = minor_core none w.rs h roots w.hd w.el w.eslots
#pop-options

/// **The start of a cycle.**
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let start_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (roots: seq U64.t) (w': wstate)
  : Lemma (requires winv none w h /\ wstep none w (Ev (StartCycle roots)) w')
          (ensures winv none w' (wupdate_history none h w (Ev (StartCycle roots)) w'))
  = let r = w.rs in
    let r' = w'.rs in
    PI.start_keeps_run_invariant r h roots r';
    shape_of r h;
    start_keeps_ephe none r r' roots w.hd w.el;
    minor_reset_objects_empty r.memory.nursery;
    free_stw_ok ();
    WM.minor_pre r;
    listed_fields_kept free_stw free_stw r.memory.major r'.memory.major w.hd w.el none r.memory.nursery;
    slots_transport r.memory.major r'.memory.major w.el w.eslots
#pop-options

/// **A slice**: at its end of marking the clean becomes due.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let slice_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (b: nat) (w': wstate)
  : Lemma (requires winv none w h /\ wstep none w (Ev (Slice b)) w')
          (ensures winv none w' (wupdate_history none h w (Ev (Slice b)) w'))
  = let r = w.rs in
    let r' = w'.rs in
    let h' = H.update_history h r (Slice b) r' in
    PI.slice_keeps_run_invariant r h b r';
    shape_of r h; shape_of r' h';
    slice_keeps_ephe none r r' b w.hd w.el;
    slots_transport r.memory.major r'.memory.major w.el w.eslots
#pop-options

/// A field of a listed ephemeron after the clean: as it was, so not a
/// nursery pointer, or `none`.
let clean_field_not_young (none: U64.t) (g g': heap) (el: list obj_addr) (x: obj_addr) (i: nat)
  : Lemma (requires none_ok none /\ no_young g el /\ L.memP x el /\ 1 <= i /\
                    i < U64.v (wosize_of_object x g) /\
                    (forall (y: obj_addr) (j: nat). L.memP y el /\ 2 <= j /\ j < U64.v (wosize_of_object y g) ==>
                       field g' y j == field g y j \/
                       (dead_target g (field g y j) /\ field g' y j == none /\ ~(is_white y g))) /\
                    (forall (y: obj_addr). L.memP y el ==>
                       field g' y 1 == field g y 1 \/
                       (data_rel g y /\ field g' y 1 == none /\ ~(is_white y g))))
          (ensures ~(GB.is_young (field g' x i)))
  = if i = 1 then () else assert (2 <= i)

/// **The clean**, the sweep's notion of free after it.
#push-options "--z3rlimit 100 --fuel 0 --ifuel 0"
let clean_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (w': wstate)
  : Lemma (requires winv none w h /\ wstep none w Clean w')
          (ensures winv none w' (wupdate_history none h w Clean w'))
  = let r = w.rs in
    let g = r.memory.major in
    shape_of r h;
    WM.minor_pre r;
    list_fits w.el;
    WC.clean_keeps_run_invariant none r h w.hd w.el (pow2 64 - 1);
    clean_ok none r.memory.nursery g w.hd w.el (pow2 64 - 1);
    let (g', hd') = clean none g w.hd (pow2 64 - 1) in
    let l' = kept_of g w.el in
    covered_empty g w.el;
    SPI.same_heads_facts g g';
    let ny (x: obj_addr) (i: nat)
      : Lemma (requires L.memP x l' /\ 1 <= i /\ i < U64.v (wosize_of_object x g'))
              (ensures ~(GB.is_young (field g' x i)))
      = free_stw_ok ();
        kept_of_mem g w.el x;
        segment_mem free_stw g w.hd w.el 0UL;
        eblock_of_ephe free_stw g x;
        same_heads_obj g g' x;
        clean_field_not_young none g g' w.el x i
    in
    let ny2 (x: obj_addr) (i: nat)
      : Lemma (L.memP x l' /\ 1 <= i /\ i < U64.v (wosize_of_object x g') ==> ~(GB.is_young (field g' x i)))
      = FStar.Classical.move_requires (ny x) i
    in
    FStar.Classical.forall_intro_2 ny2;
    covered_empty g' l';
    slots_empty g' l'
#pop-options

/// ---------------------------------------------------------------------------
/// The program's events keep the invariant
/// ---------------------------------------------------------------------------

/// A block that is not scanned is not a closure.
let no_scan_not_closure (g: heap) (x: obj_addr)
  : Lemma (requires ~(scannable g x)) (ensures ~(is_closure x g))
  = is_closure_spec x g; closure_tag_val (); is_no_scan_spec x g; no_scan_tag_val ()

/// A major write, at `Idle`, into a block that is not listed.
#push-options "--z3rlimit 100 --fuel 0 --ifuel 0"
let major_write_core (none: U64.t) (r r': real_state) (x: obj_addr) (i: nat) (v: U64.t)
                     (hd: U64.t) (el: list obj_addr)
  : Lemma (requires PD.phase_shape r /\ r.phase == Ph.Idle /\ major_write_step r x i v r' /\ ~(L.memP x el) /\
                    ephe_ok none free_stw r.memory.nursery r.memory.major hd el)
          (ensures r'.phase == r.phase /\ r'.memory.nursery == r.memory.nursery /\
                   ephe_ok none free_stw r'.memory.nursery r'.memory.major hd el /\
                   (forall (y: obj_addr). L.memP y el ==>
                      wosize_of_object y r'.memory.major == wosize_of_object y r.memory.major /\
                      (forall (j: nat). j < U64.v (wosize_of_object y r.memory.major) ==>
                         field r'.memory.major y j == field r.memory.major y j)))
  = let g = r.memory.major in
    WM.minor_pre r;
    free_stw_ok ();
    eliminate exists (a: hp_addr). U64.v a == U64.v x + 8 * i /\
      (if scannable g x then
         GB.modify_ok r.phase r.memory.nursery g r.scan_pos x a v /\
         (is_young v ==> storable_value r v) /\
         r' == { r with memory = { r.memory with major = GB.modify_heap r.phase g a v };
                        ref_table = if GB.modify_records g a v then Seq.snoc r.ref_table (a <: U64.t)
                                    else r.ref_table }
       else
         in_use (GI.phase_free r.phase) g x /\ SPM.in_body g x a /\
         r' == { r with memory = { r.memory with major = write_word g a v } })
    with begin
      if not (scannable g x) then no_scan_not_closure g x;
      assert (in_use free_stw g x /\ ~(is_closure x g) /\ SPM.in_body g x a);
      assert (r'.memory.major == write_word g a v);
      WM.block_fits g x;
      assert (body_write_pre g x i);
      assert (field_addr g x i == a);
      write_other_keeps none free_stw r.memory.nursery g x i v hd el
    end
#pop-options

/// The weak part of the invariant, on a state whose run invariant holds.
let wpart (none: U64.t) (w: wstate) : prop =
  let ms = w.rs.memory.nursery in
  let g = w.rs.memory.major in
  none_ok none /\
  ephe_ok none (weak_free w) ms g w.hd w.el /\
  (w.clean_due ==> w.rs.phase == Ph.Sweeping zero_addr /\ datas_guarded g w.el) /\
  WM.slots_ok g w.el w.eslots /\ WM.young_covered g w.el w.eslots /\
  (~(Ph.Idle? w.rs.phase) ==> Seq.length w.eslots == 0) /\
  (Seq.length (minor_objects ms) == 0 ==> Seq.length w.eslots == 0)

let winv_split (none: U64.t) (w: wstate) (h: H.cycle_history)
  : Lemma (winv none w h <==> PD.run_invariant w.rs h /\ wpart none w)
  = ()

/// With no ephemeron, a program event keeps the weak part (it is about the
/// head only).
#push-options "--z3rlimit 40 --fuel 1 --ifuel 0"
let program_nil (none: U64.t) (w w': wstate)
  : Lemma (requires wpart none w /\ w.el == [] /\ ~w.clean_due /\ w' == { w with rs = w'.rs } /\
                    w'.rs.phase == w.rs.phase)
          (ensures wpart none w')
  = slots_nil w.rs.memory.major w.eslots
#pop-options

/// At `Idle`, with the nursery and the listed fields as the event leaves
/// them, the weak part carries over.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let program_idle (none: U64.t) (w w': wstate)
  : Lemma (requires wpart none w /\ ~w.clean_due /\ w' == { w with rs = w'.rs } /\
                    w.rs.phase == Ph.Idle /\ w'.rs.phase == Ph.Idle /\
                    ephe_ok none free_stw w'.rs.memory.nursery w'.rs.memory.major w.hd w.el /\
                    (Seq.length (minor_objects w'.rs.memory.nursery) == 0 ==>
                       Seq.length (minor_objects w.rs.memory.nursery) == 0) /\
                    (forall (y: obj_addr). L.memP y w.el ==>
                       wosize_of_object y w'.rs.memory.major == wosize_of_object y w.rs.memory.major /\
                       (forall (j: nat). j < U64.v (wosize_of_object y w.rs.memory.major) ==>
                          field w'.rs.memory.major y j == field w.rs.memory.major y j)))
          (ensures wpart none w')
  = slots_transport w.rs.memory.major w'.rs.memory.major w.el w.eslots
#pop-options

/// The nursery's events, at `Idle`.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let nursery_alloc_core (none: U64.t) (r r': real_state) (tag: I.tag_t) (size: nat) (init: seq U64.t)
                       (hd: U64.t) (el: list obj_addr)
  : Lemma (requires PD.phase_shape r /\ nursery_alloc_step r tag size init r' /\
                    ephe_ok none free_stw r.memory.nursery r.memory.major hd el)
          (ensures r'.phase == r.phase /\ r'.memory.major == r.memory.major /\
                   Seq.length (minor_objects r'.memory.nursery) > 0 /\
                   ephe_ok none free_stw r'.memory.nursery r'.memory.major hd el)
  = WM.minor_pre r;
    let res = minor_alloc_spec r.memory.nursery size (U64.v tag) in
    mem_nonempty (minor_objects r'.memory.nursery) res.obj_addr;
    nursery_keeps none free_stw r.memory.nursery r'.memory.nursery r.memory.major hd el

let nursery_write_core (none: U64.t) (r r': real_state) (o: U64.t) (i: nat) (v: U64.t)
                       (hd: U64.t) (el: list obj_addr)
  : Lemma (requires PD.phase_shape r /\ nursery_write_step r o i v r' /\
                    ephe_ok none free_stw r.memory.nursery r.memory.major hd el)
          (ensures r'.phase == r.phase /\ r'.memory.major == r.memory.major /\
                   minor_objects r'.memory.nursery == minor_objects r.memory.nursery /\
                   ephe_ok none free_stw r'.memory.nursery r'.memory.major hd el)
  = WM.minor_pre r;
    nursery_keeps none free_stw r.memory.nursery r'.memory.nursery r.memory.major hd el
#pop-options

/// **A program event keeps the invariant**: with no ephemeron, trivially;
/// with some, at `Idle` -- allocation (nursery or major), writes to the
/// nursery and to blocks that are not listed, reads.
#push-options "--z3rlimit 100 --fuel 0 --ifuel 1"
let program_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (e: event) (w': wstate)
  : Lemma (requires winv none w h /\ is_program_event e /\ PD.stores_in_kept w.rs h e /\
                    ev_ok w e /\ step w.rs e w'.rs /\ w' == { w with rs = w'.rs })
          (ensures winv none w' (H.update_history h w.rs e w'.rs))
  = let r = w.rs in
    let r' = w'.rs in
    PI.step_keeps_run_invariant r h e r';
    shape_of r h;
    shape_of r' (H.update_history h r e r');
    free_stw_ok ();
    match e with
    | Alloc InNursery tag size init _ ->
      if Nil? w.el then program_nil none w w'
      else begin
        nursery_alloc_core none r r' tag size init w.hd w.el;
        program_idle none w w'
      end
    | Alloc InMajor _ _ _ (Nursery _) -> ()
    | Alloc InMajor tag size init (Major x) ->
      major_alloc_at_step r tag size init x r';
      if Nil? w.el then program_nil none w w'
      else begin
        major_alloc_keeps none r r' tag size init w.hd w.el;
        WM.minor_pre r;
        listed_fields_kept free_stw free_stw r.memory.major r'.memory.major w.hd w.el none r.memory.nursery;
        program_idle none w w'
      end
    | Write (Major x) i v ->
      let g = r.memory.major in
      assert (exists (a: hp_addr). U64.v a == U64.v x + 8 * i /\ r'.phase == r.phase);
      if Nil? w.el then program_nil none w w'
      else begin
        major_write_core none r r' x i v w.hd w.el;
        program_idle none w w'
      end
    | Write (Nursery o) i v ->
      if Nil? w.el then program_nil none w w'
      else begin
        nursery_write_core none r r' o i v w.hd w.el;
        program_idle none w w'
      end
    | Read _ _ _ -> ()
    | SetRoots _ -> ()
#pop-options

/// ---------------------------------------------------------------------------
/// The weak events keep the invariant
/// ---------------------------------------------------------------------------

let ephe_init_index (none hd: U64.t) (size: nat) (j: nat)
  : Lemma (requires j < size)
          (ensures Seq.length (ephe_init none hd size) == size /\
                   Seq.index (ephe_init none hd size) j == (if j = 0 then hd else none))
  = ()

let abstract_not_scannable (_: unit) : Lemma (~(I.tag_scannable abstract_tag_t))
  = no_scan_tag_val ()

/// The new ephemeron's block.
#push-options "--z3rlimit 100 --fuel 0 --ifuel 0"
let created_block (none: U64.t) (r r': real_state) (size: nat) (hd: U64.t) (a: obj_addr)
  : Lemma (requires major_alloc_step r abstract_tag_t size (ephe_init none hd size) r' /\ size >= 2 /\
                    ~(is_allocated r.memory (Major a)) /\ is_allocated r'.memory (Major a) /\
                    PD.phase_shape r' /\ none_ok none)
          (ensures is_ephe free_stw r'.memory.major a /\ field r'.memory.major a 0 == hd /\
                   (forall (j: nat). 1 <= j /\ j < U64.v (wosize_of_object a r'.memory.major) ==>
                      field r'.memory.major a j == none))
  = let init = ephe_init none hd size in
    let g' = r'.memory.major in
    WM.minor_pre r';
    free_stw_ok ();
    eliminate exists (a0: obj_addr).
      was_free r.memory.major g' a0 /\
      is_allocated r'.memory (Major a0) /\
      tag_of_object a0 g' == abstract_tag_t /\ U64.v (wosize_of_object a0 g') == size /\
      color_of_object a0 g' == Ph.allocation_color r.phase (hd_address a0) /\
      (forall (i: nat). i < size ==> block_field r'.memory (Major a0) i == Seq.index init i) /\
      (forall (x: obj_addr). x <> a0 ==>
         (is_allocated r.memory (Major x) <==> is_allocated r'.memory (Major x)) /\
         (is_allocated r.memory (Major x) ==> same_block r.memory.major g' x)) /\
      r'.ref_table == (if I.tag_scannable abstract_tag_t then Seq.append r.ref_table (young_slots a0 init)
                       else r.ref_table)
    with begin
      assert (a == a0);
      WM.block_fits g' a;
      let f (j: nat) : Lemma (j < size ==> field g' a j == Seq.index init j)
        = if j < size then ephe_init_index none hd size j in
      FStar.Classical.forall_intro f;
      ephe_init_index none hd size 0;
      let k (j: nat) : Lemma (1 <= j /\ j < size ==> field g' a j == none)
        = if 1 <= j && j < size then ephe_init_index none hd size j in
      FStar.Classical.forall_intro k
    end
#pop-options

/// **`Weak.create`.**
#push-options "--z3rlimit 120 --fuel 1 --ifuel 0"
let create_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (size: nat) (a: obj_addr) (w': wstate)
  : Lemma (requires winv none w h /\ wstep none w (WeakCreate size a) w')
          (ensures winv none w' (wupdate_history none h w (WeakCreate size a) w'))
  = let r = w.rs in
    let r' = w'.rs in
    let e = Alloc InMajor abstract_tag_t size (ephe_init none w.hd size) (Major a) in
    abstract_not_scannable ();
    major_alloc_at_step r abstract_tag_t size (ephe_init none w.hd size) a r';
    PI.alloc_keeps_run_invariant r h InMajor abstract_tag_t size (ephe_init none w.hd size) (Major a) r';
    shape_of r h;
    shape_of r' (H.update_history h r e r');
    free_stw_ok ();
    WM.minor_pre r;
    major_alloc_keeps none r r' abstract_tag_t size (ephe_init none w.hd size) w.hd w.el;
    listed_fields_kept free_stw free_stw r.memory.major r'.memory.major w.hd w.el none r.memory.nursery;
    slots_transport r.memory.major r'.memory.major w.el w.eslots;
    created_block none r r' size w.hd a;
    let g' = r'.memory.major in
    // `a` is new: not listed
    segment_mem free_stw r.memory.major w.hd w.el 0UL;
    assert (~(L.memP a w.el));
    // its keys are `none`
    let ka (j: nat) : Lemma (1 <= j /\ j < U64.v (wosize_of_object a g') ==> key_ok free_stw r'.memory.nursery g' (field g' a j))
      = () in
    FStar.Classical.forall_intro ka;
    assert (keys_ok free_stw r'.memory.nursery g' a);
    assert (chain free_stw g' a (a :: w.el));
    assert (ephe_ok none free_stw r'.memory.nursery g' a (a :: w.el));
    assert (WM.young_covered g' (a :: w.el) w.eslots);
    assert (WM.slots_ok g' (a :: w.el) w.eslots)
#pop-options

/// A field after a store: the stored value at its address, else as before.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
let field_after_store (g: heap) (a: hp_addr) (v: U64.t) (y: obj_addr) (j: nat)
  : Lemma (let g' = write_word g a v in
           let p = U64.v y + j * 8 in
           field g' y j == (if p + 8 <= heap_size && p = U64.v a then v else field g y j))
  = let p = U64.v y + j * 8 in
    if p + 8 <= heap_size then begin
      let b : U64.t = U64.uint_to_t p in
      if p = U64.v a then read_write_same g a v
      else if p % 8 = 0 then read_write_different g a b v
      else ()
    end
#pop-options

/// The remembered slots after a key store.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let slots_after_set (g g': heap) (el: list obj_addr) (sl: seq U64.t) (x: obj_addr) (i: nat) (v: U64.t)
  : Lemma (requires WM.slots_ok g el sl /\ WM.young_covered g el sl /\
                    L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) /\
                    U64.v x + i * 8 + 8 <= heap_size /\
                    g' == write_word g (U64.uint_to_t (U64.v x + i * 8)) v /\
                    (forall (y: obj_addr). L.memP y el ==> wosize_of_object y g' == wosize_of_object y g))
          (ensures (let sl' = if GB.is_young v then Seq.snoc sl (major_slot x i) else sl in
                    WM.slots_ok g' el sl' /\ WM.young_covered g' el sl'))
  = let a : hp_addr = U64.uint_to_t (U64.v x + i * 8) in
    let sl' = if GB.is_young v then Seq.snoc sl (major_slot x i) else sl in
    let pre (j: nat) : Lemma (j < Seq.length sl ==> j < Seq.length sl' /\ Seq.index sl' j == Seq.index sl j)
      = () in
    FStar.Classical.forall_intro pre;
    let sk (j: nat) : Lemma (j < Seq.length sl' ==> WM.key_slot_of g' el (Seq.index sl' j))
      = if j < Seq.length sl then assert (WM.key_slot_of g el (Seq.index sl j))
        else if j < Seq.length sl' then assert (U64.v (Seq.index sl' j) == U64.v x + i * 8)
    in
    FStar.Classical.forall_intro sk;
    let cov (y: obj_addr) (k: nat)
      : Lemma (L.memP y el /\ 1 <= k /\ k < U64.v (wosize_of_object y g') /\ GB.is_young (field g' y k) ==>
               (exists (j: nat). j < Seq.length sl' /\ U64.v (Seq.index sl' j) == U64.v y + k * 8))
      = field_after_store g a v y k;
        if L.memP y el && 1 <= k && k < U64.v (wosize_of_object y g') && GB.is_young (field g' y k) then begin
          let p = U64.v y + k * 8 in
          if p + 8 <= heap_size && p = U64.v a then
            assert (U64.v (Seq.index sl' (Seq.length sl)) == U64.v y + k * 8)
          else ()
        end
    in
    FStar.Classical.forall_intro_2 cov
#pop-options

/// **`Weak.set`**: a raw store into a key.
#push-options "--z3rlimit 120 --fuel 0 --ifuel 0"
let set_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (x: obj_addr) (i: nat) (v: U64.t) (w': wstate)
  : Lemma (requires winv none w h /\ wstep none w (WeakSet x i v) w')
          (ensures winv none w' (wupdate_history none h w (WeakSet x i v) w'))
  = let r = w.rs in
    let g = r.memory.major in
    let ms = r.memory.nursery in
    shape_of r h;
    WM.minor_pre r;
    free_stw_ok ();
    segment_mem free_stw g w.hd w.el 0UL;
    eblock_of_ephe free_stw g x;
    RW.set_key_ok none free_stw ms g w.hd w.el x i v;
    field_in_body g x i;
    FStar.Math.Lemmas.lemma_mod_plus (U64.v x) i 8;
    let a : hp_addr = U64.uint_to_t (U64.v x + i * 8) in
    let g' = write_word g a v in
    assert (set_field g x i v == g');
    field_in_body g x i;
    is_no_scan_spec x g; no_scan_tag_val ();
    PW.store_keeps r h x a v (WM.with_major r g');
    eblock_not_closure g x;
    heads_kept_write free_stw g x i v;
    let ws (y: obj_addr) : Lemma (L.memP y w.el ==> wosize_of_object y g' == wosize_of_object y g)
      = if L.memP y w.el then (eblock_of_ephe free_stw g y; same_heads_obj g g' y) in
    FStar.Classical.forall_intro ws;
    slots_after_set g g' w.el w.eslots x i v;
    if GB.is_young v then mem_nonempty (minor_objects ms) (resolve_minor ms (GBase.to_minor_offset v))
#pop-options

/// **`Weak.get`** changes nothing; what it returns may be stored by the
/// program.
let get_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (x: obj_addr) (i: nat) (w': wstate)
  : Lemma (requires winv none w h /\ wstep none w (WeakGet x i) w')
          (ensures winv none w' (wupdate_history none h w (WeakGet x i) w'))
  = ()

#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let weak_get_storable (none: U64.t) (w: wstate) (h: H.cycle_history) (x: obj_addr) (i: nat)
  : Lemma (requires winv none w h /\ at_program_point w /\ L.memP x w.el /\
                    1 <= i /\ i < U64.v (wosize_of_object x w.rs.memory.major))
          (ensures storable_value w.rs (field w.rs.memory.major x i))
  = ()
#pop-options

/// ---------------------------------------------------------------------------
/// Along weak runs
/// ---------------------------------------------------------------------------

/// **Every weak step keeps the invariant.**
#push-options "--z3rlimit 60 --fuel 0 --ifuel 1"
let wstep_keeps_winv (none: U64.t) (w: wstate) (h: H.cycle_history) (e: wevent) (w': wstate)
  : Lemma (requires winv none w h /\ wstores_in_kept w h e /\ wstep none w e w')
          (ensures winv none w' (wupdate_history none h w e w'))
  = match e with
    | Ev (Minor roots) -> minor_keeps_winv none w h roots w'
    | Ev (StartCycle roots) -> start_keeps_winv none w h roots w'
    | Ev (Slice b) -> slice_keeps_winv none w h b w'
    | Ev e' -> program_keeps_winv none w h e' w'
    | WeakCreate size a -> create_keeps_winv none w h size a w'
    | WeakSet x i v -> set_keeps_winv none w h x i v w'
    | WeakGet x i -> get_keeps_winv none w h x i w'
    | Clean -> clean_keeps_winv none w h w'
#pop-options

/// One step of a weak run, unfolded: its history and its program
/// obligation (kept in a small context, so the induction below need not
/// unfold the run's definitions next to `winv`'s).
#push-options "--z3rlimit 20 --fuel 1 --ifuel 1"
let wrun_step (none: U64.t) (h0: H.cycle_history) (#w0: wstate) (#es: list wevent) (#w1: wstate)
              (rn: wrun none w0 es w1) (e: wevent) (w2: wstate) (p: squash (wstep none w1 e w2))
  : Lemma (whistory_along none h0 (WStep rn e w2 p) ==
             wupdate_history none (whistory_along none h0 rn) w1 e w2 /\
           (wstores_along none h0 (WStep rn e w2 p) <==>
             wstores_along none h0 rn /\ wstores_in_kept w1 (whistory_along none h0 rn) e))
  = ()
#pop-options

/// **The safety theorem of weak arrays**: along a weak run whose program
/// stores only kept values, the run invariant and the invariant of weak
/// arrays hold at every state.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 1"
let rec winv_along (none: U64.t) (h0: H.cycle_history) (#w0: wstate) (#es: list wevent) (#w1: wstate)
                   (rn: wrun none w0 es w1)
  : Lemma (requires winv none w0 h0 /\ wstores_along none h0 rn)
          (ensures winv none w1 (whistory_along none h0 rn))
          (decreases rn)
  = match rn with
    | WDone _ -> assert_norm (whistory_along none h0 (WDone #none w0) == h0)
    | WStep #_ #_ #_ #w1' rn' e w2 p ->
      wrun_step none h0 rn' e w2 p;
      winv_along none h0 rn';
      wstep_keeps_winv none w1' (whistory_along none h0 rn') e w2
#pop-options

/// The start: no weak array yet.
let wstart (r: real_state) : wstate =
  { rs = r; hd = 0UL; el = []; eslots = Seq.empty; clean_due = false }

let winv_start (none: U64.t) (r: real_state) (h: H.cycle_history)
  : Lemma (requires PD.run_invariant r h /\ none_ok none)
          (ensures winv none (wstart r) h)
  = shape_of r h

/// The initial state (`PI.initial_run_invariant`).
let winv_initial (none: U64.t)
  : Lemma (requires none_ok none)
          (ensures winv none (wstart (initial_state ())) (H.initial_history ()))
  = PI.initial_run_invariant (); winv_start none (initial_state ()) (H.initial_history ())

/// ---------------------------------------------------------------------------
/// Weak-free runs are base runs
/// ---------------------------------------------------------------------------

/// No weak event (clean steps allowed: with no weak array they change nothing).
let rec weak_free_events (es: list wevent) : bool =
  match es with
  | [] -> true
  | Ev _ :: tl -> weak_free_events tl
  | Clean :: tl -> weak_free_events tl
  | _ -> false

let rec base_events (es: list wevent) : list event =
  match es with
  | [] -> []
  | Ev e :: tl -> e :: base_events tl
  | _ :: tl -> base_events tl

let rec weak_free_append (es1 es2: list wevent)
  : Lemma (weak_free_events (L.append es1 es2) == (weak_free_events es1 && weak_free_events es2) /\
           base_events (L.append es1 es2) == L.append (base_events es1) (base_events es2))
  = match es1 with [] -> () | _ :: tl -> weak_free_append tl es2

/// The clean with no ephemeron.
let clean_nil (none: U64.t) (g: heap) (fuel: nat)
  : Lemma (clean none g 0UL fuel == (g, 0UL))
  = clean_go_stop none g 0UL 0UL 0UL fuel

let with_major_same (r: real_state) : Lemma (WM.with_major r r.memory.major == r) = ()

let minor_fix_nil (none: U64.t) (r: real_state) (roots: seq U64.t) (sl: seq U64.t)
  : Lemma (requires Seq.length sl == 0)
          (ensures WM.with_major (WM.minor_after r roots) (WM.minor_fix none r roots sl) == WM.minor_after r roots)
  = ()

/// **A weak run with no weak array and no weak event is a base run**
/// (`GC.Gen.Run.Step.run`) over the same real states, of its base events:
/// `run_invariant_along`, the simulation, observational equivalence and the
/// end-to-end theorems apply to it unchanged.
#push-options "--z3rlimit 60 --fuel 1 --ifuel 1"
let rec project (none: U64.t) (#w0: wstate) (#es: list wevent) (#w1: wstate) (rn: wrun none w0 es w1)
  : Pure (run w0.rs (base_events es) w1.rs)
         (requires w0.el == [] /\ w0.hd == 0UL /\ Seq.length w0.eslots == 0 /\ weak_free_events es)
         (ensures fun _ -> w1.el == [] /\ w1.hd == 0UL /\ Seq.length w1.eslots == 0)
         (decreases rn)
  = match rn with
    | WDone _ -> Done w0.rs
    | WStep #_ #_ #es' #w1' rn' e w2 _ ->
      weak_free_append es' [e];
      let p : run w0.rs (base_events es') w1'.rs = project none rn' in
      match e with
      | Ev e' ->
        (match e' with
         | Minor roots -> minor_fix_nil none w1'.rs roots w1'.eslots
         | _ -> ());
        assert (step w1'.rs e' w2.rs);
        assert_norm (base_events [Ev e'] == [e']);
        let q : run w0.rs (L.append (base_events es') [e']) w2.rs = Step p e' w2.rs () in
        assert (base_events es == L.append (base_events es') [e']);
        coerce_eq #(run w0.rs (L.append (base_events es') [e']) w2.rs) #(run w0.rs (base_events es) w2.rs) () q
      | Clean ->
        clean_nil none w1'.rs.memory.major (pow2 64 - 1);
        with_major_same w1'.rs;
        assert_norm (base_events [Clean] == []);
        L.append_l_nil (base_events es');
        assert (base_events es == base_events es');
        assert (w2.rs == w1'.rs);
        coerce_eq #(run w0.rs (base_events es') w1'.rs) #(run w0.rs (base_events es) w2.rs) () p
#pop-options
