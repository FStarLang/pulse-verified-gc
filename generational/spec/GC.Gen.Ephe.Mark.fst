/// ---------------------------------------------------------------------------
/// GC.Gen.Ephe.Mark - the ephemeron marking
/// ---------------------------------------------------------------------------
///
/// At the end of marking, OCaml 4.14 (`mark_ephe_aux`) darkens the data of
/// every live ephemeron none of whose keys names a white block, drains the
/// mark stack, and repeats until a pass darkens nothing.  A pass is
/// `GC.Gen.Ephe.Defs.darken_go`; this module proves, of a well-formed list
/// (`ephe_ok`, stop-the-world: nothing listed is free):
///
///   * **it keeps the invariant** of weak arrays (`ephe_ok`, `darken_go_ok`)
///     and darkens only (every block kept, with its size, tag and fields);
///   * **termination**: a pass that darkens something takes the mark weight
///     (`GC.Spec.MarkPhase.Slice.mark_weight`: two per white block, one per
///     grey) down, and the moves of a mark slice never take it up
///     (`mark_steps_weight`), so the passes and slices between them end;
///   * **the fixpoint**: a pass over the whole list that darkens nothing
///     leaves the heap as it was, and then no listed ephemeron is
///     `to_darken` -- a live one whose keys name no white block has data
///     naming no white block (`darken_go_none`).

module GC.Gen.Ephe.Mark

open FStar.Seq
open FStar.List.Tot
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.MinorHeap
open GC.Gen.Ephe.Defs
open GC.Gen.Ephe

module U64 = FStar.UInt64
module L = FStar.List.Tot
module SPI = GC.Spec.SweepPhase.Intrinsic
module MM = GC.Spec.MarkPhase.Mutator
module MP = GC.Spec.MarkPhase
module MPC = GC.Spec.MarkPhase.Completeness
module S = GC.Spec.MarkPhase.Slice
module Mark = GC.Spec.Mark
module Ph = GC.Spec.Phase

/// Same blocks, recoloured: no infix block either.
let recoloured_no_infix (g g': heap)
  : Lemma (requires no_infix_block g /\ objects zero_addr g' == objects zero_addr g /\
                    (forall (x: obj_addr). Seq.mem x (objects zero_addr g) ==> SPI.same_block g g' (hd_address x)))
          (ensures no_infix_block g')
  = let k (x: obj_addr) : Lemma (Seq.mem x (objects zero_addr g') ==> ~(is_infix x g'))
      = if Seq.mem x (objects zero_addr g') then begin
          is_infix_spec x g; is_infix_spec x g'; tag_of_object_spec x g; tag_of_object_spec x g'
        end in
    FStar.Classical.forall_intro k

/// **Marking keeps `ephe_ok`** (stop-the-world: nothing listed nor named is
/// blue, and marking frees nothing).
let mark_keeps_ephe_ok (none: U64.t) (ms: minor_state) (g g': heap) (sp sp': MP.scan_pos)
                       (hd: U64.t) (l: list obj_addr)
  : Lemma (requires well_formed_heap g /\ GC.Spec.MarkPhase.Slice.mark_steps g sp g' sp' /\
                    no_infix_block g /\ ephe_ok none free_stw ms g hd l)
          (ensures no_infix_block g' /\ ephe_ok none free_stw ms g' hd l)
  = MPC.mark_steps_keep_blocks g g' sp sp';
    free_stw_ok ();
    recoloured_no_infix g g';
    ephe_transport none free_stw free_stw ms g g' hd l

/// ---------------------------------------------------------------------------
/// One darkening
/// ---------------------------------------------------------------------------

/// What `MM.darken` darkens: a pointer naming a white block of the walk.
let darkens (g: heap) (w: U64.t) : GTot bool =
  is_pointer w &&
  Seq.mem (resolve_object (w <: obj_addr) g) (objects zero_addr g) &&
  is_white (resolve_object (w <: obj_addr) g) g

/// **A darkening keeps every block**, with its size, tag and fields, and
/// which are free; it takes the weight down by one, or changes nothing.
#push-options "--z3rlimit 40"
let darken_blocks (g: heap) (w: U64.t)
  : Lemma (ensures (let g1 = MM.darken g w in
                    objects zero_addr g1 == objects zero_addr g /\
                    blocks_kept free_stw free_stw g g1 /\
                    (forall (x: obj_addr). Seq.mem x (objects zero_addr g) ==> SPI.same_block g g1 (hd_address x)) /\
                    (darkens g w ==> S.mark_weight g1 + 1 == S.mark_weight g) /\
                    (~(darkens g w) ==> g1 == g)))
  = if darkens g w then begin
      let t = resolve_object (w <: obj_addr) g in
      Mark.colors_exclusive t g;
      MPC.grey_keeps_blocks g t;
      S.weight_grey g t
    end
#pop-options

/// **A darkening keeps `ephe_ok`** (stop-the-world).
let darken_keeps_ephe_ok (none: U64.t) (ms: minor_state) (g: heap) (hd: U64.t) (l: list obj_addr) (w: U64.t)
  : Lemma (requires no_infix_block g /\ ephe_ok none free_stw ms g hd l)
          (ensures no_infix_block (MM.darken g w) /\ ephe_ok none free_stw ms (MM.darken g w) hd l)
  = darken_blocks g w;
    free_stw_ok ();
    recoloured_no_infix g (MM.darken g w);
    ephe_transport none free_stw free_stw ms g (MM.darken g w) hd l

/// The data of a listed ephemeron `to_darken` is one `MM.darken` darkens.
let to_darken_darkens (none: U64.t) (ms: minor_state) (g: heap) (hd: U64.t) (l: list obj_addr) (x: obj_addr)
  : Lemma (requires ephe_ok none free_stw ms g hd l /\ L.memP x l /\ to_darken g x)
          (ensures darkens g (field g x 1) /\
                   (is_pointer (field g x 1) ==>
                      Seq.mem (resolve_object (field g x 1 <: obj_addr) g) (objects zero_addr g)))
  = free_stw_ok ();
    segment_mem free_stw g hd l 0UL;
    assert (keys_ok free_stw ms g x);
    assert (key_ok free_stw ms g (field g x 1))

/// ---------------------------------------------------------------------------
/// A pass
/// ---------------------------------------------------------------------------

/// A step along a chain: the first block is the current one, and the rest
/// is the chain from its link.
let segment_step (free: free_def) (g: heap) (cur: U64.t) (k: list obj_addr)
  : Lemma (requires segment free g cur k 0UL /\ is_obj cur)
          (ensures Cons? k /\ L.hd k == cur /\ L.memP (cur <: obj_addr) k /\ is_ephe free g (L.hd k) /\
                   (forall (y: obj_addr). L.memP y (L.tl k) ==> L.memP y k) /\
                   L.length (L.tl k) + 1 == L.length k /\
                   read_word g (L.hd k) == field g (L.hd k) 0 /\
                   segment free g (field g (L.hd k) 0) (L.tl k) 0UL)
  = match k with
    | [] -> ()
    | x :: _ -> assert (U64.v (U64.uint_to_t (U64.v x + 0 * 8)) == U64.v x)

/// **A pass keeps `ephe_ok`**, and either darkens something, taking the
/// weight down, or changes nothing, and then nothing on the chain from
/// `cur` is `to_darken`.
#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
let rec darken_go_ok (none: U64.t) (ms: minor_state) (g: heap) (hd: U64.t) (l: list obj_addr)
                     (cur: U64.t) (k: list obj_addr) (fuel: nat)
  : Lemma (requires no_infix_block g /\ ephe_ok none free_stw ms g hd l /\
                    segment free_stw g cur k 0UL /\ (forall (y: obj_addr). L.memP y k ==> L.memP y l) /\
                    L.length k <= fuel)
          (ensures (let (g', c) = darken_go g cur fuel in
                    no_infix_block g' /\ ephe_ok none free_stw ms g' hd l /\
                    S.mark_weight g' <= S.mark_weight g /\
                    (c ==> S.mark_weight g' < S.mark_weight g) /\
                    (not c ==> g' == g /\ (forall (y: obj_addr). L.memP y k ==> not (to_darken g y)))))
          (decreases k)
  = if fuel = 0 || not (is_obj cur) then begin
      match k with [] -> () | x :: _ -> ()
    end else begin
      segment_step free_stw g cur k;
      let x : obj_addr = cur in
      let tl = L.tl k in
      let nx = read_word g x in
      let d = to_darken g x in
      let w = field g x 1 in
      let g1 = if d then MM.darken g w else g in
      darken_blocks g w;
      darken_keeps_ephe_ok none ms g hd l w;
      if d then to_darken_darkens none ms g hd l x;
      free_stw_ok ();
      segment_transport free_stw free_stw g g1 nx tl 0UL;
      darken_go_ok none ms g1 hd l nx tl (fuel - 1)
    end
#pop-options

/// **The fixpoint**: a pass over the whole list that darkens nothing.
let darken_go_none (none: U64.t) (ms: minor_state) (g: heap) (hd: U64.t) (l: list obj_addr) (fuel: nat)
  : Lemma (requires no_infix_block g /\ ephe_ok none free_stw ms g hd l /\ L.length l <= fuel /\
                    snd (darken_go g hd fuel) == false)
          (ensures fst (darken_go g hd fuel) == g /\
                   (forall (x: obj_addr). L.memP x l ==>
                      ~(is_white x g) /\ ~(any_dead g x 2 (U64.v (wosize_of_object x g))) ==>
                      ~(dead_target g (field g x 1))))
  = darken_go_ok none ms g hd l hd l fuel

/// ---------------------------------------------------------------------------
/// Termination
/// ---------------------------------------------------------------------------

/// A mark move never takes the weight up.
#push-options "--z3rlimit 40"
let mark_move_weight (g: heap) (sp: MP.scan_pos) (g': heap) (sp': MP.scan_pos)
  : Lemma (requires well_formed_heap g /\ S.mark_move g sp g' sp')
          (ensures S.mark_weight g' <= S.mark_weight g)
  = if FStar.IndefiniteDescription.strong_excluded_middle (S.grey_move g sp g' sp') then
      eliminate exists (x: obj_addr).
        x == sp.MP.cur /\ S.scan_target g x /\ 1 <= sp.MP.fld /\ sp.MP.fld <= U64.v (wosize_of_object x g) /\
        g' == S.scan_field g x (U64.uint_to_t sp.MP.fld) /\ sp' == { sp with MP.fld = sp.MP.fld + 1 }
      with S.scan_field_weight g x (U64.uint_to_t sp.MP.fld)
    else if FStar.IndefiniteDescription.strong_excluded_middle (S.black_move g sp g' sp') then
      eliminate exists (x: obj_addr).
        Seq.mem x (objects zero_addr g) /\ is_gray x g /\ MP.all_scanned g sp x /\
        g' == makeBlack x g /\ sp' == MP.blackened_pos sp x
      with S.weight_black g x
    else ()
#pop-options

/// **The moves of mark slices never take the weight up**: with the passes,
/// which take it down whenever they darken, the ephemeron marking ends.
let mark_steps_weight (g g': heap) (sp sp': MP.scan_pos)
  : Lemma (requires well_formed_heap g /\ S.mark_steps g sp g' sp')
          (ensures S.mark_weight g' <= S.mark_weight g)
  = let p (h: heap) (q: MP.scan_pos) : prop = well_formed_heap h /\ S.mark_weight h <= S.mark_weight g in
    let step (h: heap) (q: MP.scan_pos) (h': heap) (q': MP.scan_pos)
      : Lemma (requires p h q /\ S.mark_move h q h' q') (ensures p h' q')
      = mark_move_weight h q h' q';
        S.mark_move_darker h h' q q'
    in
    S.mark_steps_ind p step g sp g' sp'

/// ---------------------------------------------------------------------------
/// A mark slice with the ephemeron marking
/// ---------------------------------------------------------------------------

/// **What a mark slice with the ephemeron marking does**
/// (`GC.Gen.Impl.Ephe.ephe_mark_slice`), from `(g, sp)`: mark moves to some
/// `(g1, sp1)` (`GI.mark_slice_post`'s), then, if they emptied the mark
/// stack, a pass (`darken_go`, which leaves the scan position); marking
/// goes on if the pass darkened something, taking the mark weight down, and
/// otherwise the sweep starts with nothing grey and no listed ephemeron
/// `to_darken`.  With an unbounded budget, a slice that leaves marking on
/// takes the weight down: the slices end.
let ephe_slice_post (hd: U64.t) (fuel: nat) (l: list obj_addr) (g: heap) (sp: MP.scan_pos)
    (budget: nat) (g': heap) (sp': MP.scan_pos) (ph': Ph.gc_phase) : prop =
  (exists (g1: heap) (sp1: MP.scan_pos).
    S.mark_steps g sp g1 sp1 /\ sp' == sp1 /\
    (g' == g1 \/ (g' == fst (darken_go g1 hd fuel) /\ S.mark_weight g' < S.mark_weight g1)) /\
    (ph' == Ph.Marking \/
     (ph' == Ph.Sweeping zero_addr /\ g' == g1 /\ Mark.noGreyObjects g' /\ sp' == MP.scan_none /\
      (forall (x: obj_addr). L.memP x l ==> not (to_darken g' x))))) /\
  (GC.Gen.Incremental.unbounded budget /\ ph' == Ph.Marking ==> S.mark_weight g' < S.mark_weight g)
