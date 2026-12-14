/// ---------------------------------------------------------------------------
/// GC.Gen.Run.Weak - weak arrays across the stop-the-world collection
/// ---------------------------------------------------------------------------
///
/// `GC.Gen.Ephe` states the invariant of weak arrays (`ephe_ok`) and proves
/// what the clean leaves (`clean_ok`).  This module carries `ephe_ok` across
/// the other moves of a stop-the-world major collection -- marking, the
/// sweep slices -- and across the program's `Weak.set` (`set_key_ok`).
/// `GC.Gen.Run.WeakRun` strings them, with the minor collection's side
/// (`GC.Gen.Run.WeakMinor`) and the clean's (`GC.Gen.Run.WeakClean`), into
/// runs with weak events.
///
/// The weak events are kept out of `GC.Gen.Run.Step` (its `event` and `run`
/// are unchanged): the end-to-end theorems over runs (`GC.Model.Ideal`,
/// simulation, observational equivalence) do not mention weak arrays.

module GC.Gen.Run.Weak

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
module SPM = GC.Spec.SweepPhase.Mutator
module MP = GC.Spec.MarkPhase
module MPC = GC.Spec.MarkPhase.Completeness
module SL = GC.Spec.SweepPhase.Slice

/// ---------------------------------------------------------------------------
/// The collector's moves
/// ---------------------------------------------------------------------------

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

/// **A sweep slice keeps `ephe_ok`**, from the cursor `c` to the cursor
/// `c'` it leaves (`free_incremental` there).
let sweep_keeps_ephe_ok (none: U64.t) (ms: minor_state) (g: heap) (fp c: U64.t) (budget: nat)
                        (g': heap) (fp': U64.t) (st': GC.Spec.FusedSweep.sweep_state)
                        (hd: U64.t) (l: list obj_addr)
  : Lemma (requires SPI.sweep_inv_incremental g fp c /\ no_infix_block g /\ no_infix_block g' /\
                    (g', fp', st') == SL.sweep_slice g fp (SPI.state_at g c) budget /\
                    ephe_ok none (SPI.free_incremental c) ms g hd l)
          (ensures ephe_ok none (SPI.free_incremental st'.GC.Spec.FusedSweep.cursor) ms g' hd l)
  = SL.sweep_slice_phase g fp c budget;
    SPI.free_incremental_ok c;
    ephe_transport none (SPI.free_incremental c) (SPI.free_incremental st'.GC.Spec.FusedSweep.cursor) ms g g' hd l

let other_field_of_write (g: heap) (x: obj_addr) (i j: nat) (v: U64.t)
  : Lemma (requires U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size /\
                    i < U64.v (wosize_of_object x g) /\ j < U64.v (wosize_of_object x g) /\ j <> i)
          (ensures (field_in_body g x i;
                    field (write_word g (U64.uint_to_t (U64.v x + i * 8)) v) x j == field g x j))
  = field_in_body g x i;
    field_in_body g x j;
    let a : hp_addr = U64.uint_to_t (U64.v x + i * 8) in
    let b : hp_addr = U64.uint_to_t (U64.v x + j * 8) in
    (if j < i then FStar.Math.Lemmas.lemma_mult_lt_right 8 j i
     else FStar.Math.Lemmas.lemma_mult_lt_right 8 i j);
    write_other g a b v

/// **Setting a key** (`Weak.set`, a raw store into a no-scan block) of a
/// listed ephemeron, with a value that may be a key, keeps `ephe_ok`.
#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
let set_key_ok (none: U64.t) (free: free_def) (ms: minor_state) (g: heap) (hd: U64.t) (l: list obj_addr)
               (x: obj_addr) (i: nat) (v: U64.t)
  : Lemma (requires free_def_ok free /\ no_infix_block g /\ ephe_ok none free ms g hd l /\ L.memP x l /\
                    1 <= i /\ i < U64.v (wosize_of_object x g) /\ key_ok free ms g v)
          (ensures U64.v x + i * 8 + 8 <= heap_size /\
                   ephe_ok none free ms (write_word g (U64.uint_to_t (U64.v x + i * 8)) v) hd l)
  = segment_mem free g hd l 0UL;
    eblock_of_ephe free g x;
    field_in_body g x i;
    let a : hp_addr = U64.uint_to_t (U64.v x + i * 8) in
    let g' = write_word g a v in
    FStar.Math.Lemmas.lemma_mult_le_right 8 (i + 1) (U64.v (wosize_of_object x g));
    FStar.Math.Lemmas.distributivity_add_left i 1 8;
    assert (U64.v a + 8 <= U64.v x + U64.v (wosize_of_object x g) * 8);
    eblock_not_closure g x;
    body_write g 0UL x i v;
    SPM.same_heads_part4 g g';
    SPM.same_heads_refl g;
    let fr (b: hp_addr) : Lemma (~(U64.v a <= U64.v b /\ U64.v b < U64.v a + 8) ==> read_word g' b == read_word g b)
      = if b <> a then write_other g a b v in
    FStar.Classical.forall_intro fr;
    assert_norm (forall (y: obj_addr). L.memP y [x] <==> y == x);
    assert (outside g [x] g');
    heads_kept_outside free g g' [x];
    let same_field (y: obj_addr) (j: nat)
      : Lemma (requires L.memP y l /\ j < U64.v (wosize_of_object y g) /\ (y <> x \/ j <> i))
              (ensures field g' y j == field g y j)
      = eblock_of_ephe free g y;
        if y = x then other_field_of_write g x i j v
        else field_frame g g g' x y j (U64.v a) (U64.v a + 8)
    in
    let ph (y: obj_addr) : Lemma (requires L.memP y l) (ensures field g' y 0 == field g y 0 /\ is_ephe free g' y)
      = eblock_of_ephe free g y; same_heads_obj g g' y; same_field y 0;
        SPI.same_heads_facts g g'
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires ph);
    segment_frame free free g g' hd l 0UL;
    let keys (y: obj_addr) : Lemma (requires L.memP y l) (ensures keys_ok free ms g' y)
      = same_heads_obj g g' y;
        SPI.same_heads_facts g g';
        let k (j: nat) : Lemma (1 <= j /\ j < U64.v (wosize_of_object y g') ==> key_ok free ms g' (field g' y j))
          = if 1 <= j && j < U64.v (wosize_of_object y g') then begin
              if y = x && j = i then begin
                read_write_same g a v;
                SPI.storable_transfer g g' free free v
              end else begin
                same_field y j;
                SPI.storable_transfer g g' free free (field g y j)
              end
            end
        in
        FStar.Classical.forall_intro k
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires keys)
#pop-options

/// ---------------------------------------------------------------------------
/// Marking, then the clean
/// ---------------------------------------------------------------------------

/// **The marking of a stop-the-world collection, then the clean** with the
/// fuel the bridge passes (`UINT64_MAX`): the kept list is chained and its
/// keys are `key_ok` at the start of the sweep, every key erased named a
/// block marking left white, and the data erased named one or belonged to
/// an ephemeron one of whose keys did (`clean_ok`).
let mark_then_clean (none: U64.t) (ms: minor_state) (g gm: heap) (sp sp': MP.scan_pos)
                    (hd: U64.t) (l: list obj_addr)
  : Lemma (requires well_formed_heap g /\ GC.Spec.MarkPhase.Slice.mark_steps g sp gm sp' /\
                    no_infix_block g /\ ephe_ok none free_stw ms g hd l)
          (ensures (let (g', hd') = clean none gm hd (pow2 64 - 1) in
                    ephe_ok none finc ms g' hd' (kept_of gm l) /\
                    SPI.same_heads gm g' /\ outside gm (kept_of gm l) g' /\
                    (forall (y: obj_addr) (i: nat). L.memP y l /\ 2 <= i /\ i < U64.v (wosize_of_object y gm) ==>
                       field g' y i == field gm y i \/
                       (dead_target gm (field gm y i) /\ field g' y i == none /\ ~(is_white y gm))) /\
                    (forall (y: obj_addr). L.memP y l ==>
                       field g' y 1 == field gm y 1 \/
                       (data_rel gm y /\ field g' y 1 == none /\ ~(is_white y gm)))))
  = mark_keeps_ephe_ok none ms g gm sp sp' hd l;
    list_fits l;
    clean_ok none ms gm hd l (pow2 64 - 1)
