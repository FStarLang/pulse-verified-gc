/// ---------------------------------------------------------------------------
/// GC.Gen.Run.WeakMinor - weak arrays across a minor collection
/// ---------------------------------------------------------------------------
///
/// A minor collection (`GC.Gen.Run.Step.minor_step`) followed by the pass
/// over the remembered key slots (`GC.Gen.Ephe.Defs.fix_slots`, with the
/// deltas read before the collection) keeps the invariant of weak arrays
/// (`minor_fix_ok`):
///
///   * the collection keeps every listed ephemeron -- allocated, with its
///     header, and with all its fields (it is no-scan: promotion does not
///     write into an old block, and the pointer update skips it);
///   * a key that is not a nursery pointer names, after it, the block it
///     named before;
///   * every key that is a nursery pointer is at a remembered slot
///     (`young_covered`, what weak.c's `ephe_ref_table` provides), so the
///     pass rewrites it: to the promoted copy of its block plus its offset
///     into it, a block that is not free (for an interior pointer, a
///     well-formed interior pointer into the promoted closure), or to `none`
///     if the collection did not promote the block.  No key is left in the
///     nursery.
///
/// `fix_keeps_run_invariant`: the pass is a sequence of raw stores into the
/// bodies of no-scan blocks, so it keeps the run invariant
/// (`GC.Gen.Run.Invariant.Write.store_keeps`).

module GC.Gen.Run.WeakMinor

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
module GI = GC.Gen.Incremental
module GB = GC.Gen.Barrier
module GBase = GC.Gen.Base
module GenInv = GC.Gen.HeapInvariant
module Promote = GC.Gen.Promote
module Cheney = GC.Gen.Cheney
module CV = GC.Gen.CheneyGeneric
module CS = GC.Gen.Cheney.Steps
module Frame = GC.Gen.CheneyPreservation.Frame
module Fwd = GC.Gen.CheneyPreservation.Forwarding
module Flds = GC.Gen.CheneyPreservation.Fields
module PUpd = GC.Gen.PromoteUpdate
module Edges = GC.Gen.MinorCollectForwarding.Edges
module PD = GC.Gen.Run.Invariant.Defs
module PW = GC.Gen.Run.Invariant.Write

/// ---------------------------------------------------------------------------
/// The remembered key slots
/// ---------------------------------------------------------------------------

/// `s` is the address of a key (a field from 1 on) of a listed ephemeron.
let key_slot_of (g: heap) (el: list obj_addr) (s: U64.t) : prop =
  exists (x: obj_addr) (i: nat). L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) /\
                            U64.v s == U64.v x + i * 8

/// Every remembered slot is a key of a listed ephemeron.
let slots_ok (g: heap) (el: list obj_addr) (sl: seq U64.t) : prop =
  forall (j: nat). j < Seq.length sl ==> key_slot_of g el (Seq.index sl j)

/// **Every key in the nursery is remembered** (`ephe_ref_table`).
let young_covered (g: heap) (el: list obj_addr) (sl: seq U64.t) : prop =
  forall (x: obj_addr) (i: nat).
    L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) /\ GB.is_young (field g x i) ==>
    (exists (j: nat). j < Seq.length sl /\ U64.v (Seq.index sl j) == U64.v x + i * 8)

/// The deltas the bridge reads before the collection (`young_key_deltas`).
let deltas_of (ms: minor_state) (g: heap) (sl: seq U64.t)
  : GTot (dl: seq U64.t{Seq.length dl == Seq.length sl}) =
  let c (k: nat{k < Seq.length sl}) : GTot U64.t = slot_delta ms g (Seq.index sl k) in
  Seq.lemma_init_ghost_len (Seq.length sl) c;
  Seq.init_ghost (Seq.length sl) c

/// The state a minor collection leaves (`minor_step`).
let minor_after (r: real_state) (roots: seq U64.t) : GTot real_state =
  let res = minor_result r roots in
  { memory = { nursery = res.Promote.mc_minor; major = res.Promote.mc_major };
    free_list = res.Promote.mc_fp; phase = r.phase; scan_pos = r.scan_pos;
    ref_table = Seq.empty }

/// **The minor collection with the weak keys**: the collection, then the
/// pass over the remembered key slots `sl` through its forwarding map.
let minor_fix (none: U64.t) (r: real_state) (roots: seq U64.t) (sl: seq U64.t) : GTot heap =
  let res = minor_result r roots in
  fix_slots none res.Promote.mc_fwd res.Promote.mc_major sl
    (deltas_of r.memory.nursery r.memory.major sl) 0 (Seq.length sl)

/// ---------------------------------------------------------------------------
/// The pass, word by word
/// ---------------------------------------------------------------------------

let fix_one_other (none: U64.t) (fwd: Promote.forwarding_map) (g: heap) (s d: U64.t) (b: hp_addr)
  : Lemma (requires U64.v s <> U64.v b)
          (ensures read_word (fix_one none fwd g s d) b == read_word g b)
  = if U64.v s >= heap_size || U64.v s % 8 <> 0 then ()
    else begin
      let a : hp_addr = s in
      let v = read_word g a in
      if GB.is_young v then write_other g a b (fixed_key none fwd v d)
    end

let slot_at (sl: seq U64.t) (i n: nat) (b: hp_addr) : prop =
  exists (j: nat). i <= j /\ j < n /\ j < Seq.length sl /\ U64.v (Seq.index sl j) == U64.v b

/// **What the pass leaves at a word** `b`, every slot at which has the
/// delta `d`: a nursery pointer there becomes `fixed_key` if `b` is a slot
/// (and is left otherwise); any other word stays.
#push-options "--z3rlimit 40 --fuel 1 --ifuel 0"
let rec fix_slots_at (none: U64.t) (fwd: Promote.forwarding_map) (g: heap) (sl dl: seq U64.t)
                     (i n: nat) (b: hp_addr) (d: U64.t)
  : Lemma (requires n <= Seq.length sl /\ n <= Seq.length dl /\
                    (forall (j: nat). i <= j /\ j < n /\ U64.v (Seq.index sl j) == U64.v b ==> Seq.index dl j == d) /\
                    (GB.is_young (read_word g b) ==> ~(GB.is_young (fixed_key none fwd (read_word g b) d))))
          (ensures (let r = read_word (fix_slots none fwd g sl dl i n) b in
                    let v = read_word g b in
                    (~(GB.is_young v) ==> r == v) /\
                    (GB.is_young v /\ slot_at sl i n b ==> r == fixed_key none fwd v d) /\
                    (GB.is_young v /\ ~(slot_at sl i n b) ==> r == v)))
          (decreases (n - i))
  = if i >= n then ()
    else begin
      let s = Seq.index sl i in
      let dd = Seq.index dl i in
      let g1 = fix_one none fwd g s dd in
      let v = read_word g b in
      if U64.v s = U64.v b then begin
        assert (s == b);
        if GB.is_young v then begin
          read_write_same g b (fixed_key none fwd v d);
          assert (read_word g1 b == fixed_key none fwd v d)
        end;
        fix_slots_at none fwd g1 sl dl (i + 1) n b d
      end else begin
        fix_one_other none fwd g s dd b;
        fix_slots_at none fwd g1 sl dl (i + 1) n b d;
        let later (j: nat) : Lemma (requires i <= j /\ j < n /\ j < Seq.length sl /\ U64.v (Seq.index sl j) == U64.v b)
                                   (ensures i + 1 <= j) = () in
        FStar.Classical.forall_intro (FStar.Classical.move_requires later)
      end
    end
#pop-options

/// The pass keeps every header: it writes only keys of listed ephemerons.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let fix_one_heads (none: U64.t) (fwd: Promote.forwarding_map) (g0 g: heap) (el: list obj_addr) (s dd: U64.t)
  : Lemma (requires SPI.same_heads g0 g /\ (forall (x: obj_addr). L.memP x el ==> eblock g0 x) /\
                    key_slot_of g0 el s)
          (ensures SPI.same_heads g0 (fix_one none fwd g s dd))
  = if U64.v s >= heap_size || U64.v s % 8 <> 0 then ()
    else begin
      let a : hp_addr = s in
      let v = read_word g a in
      if GB.is_young v then
        eliminate exists (x: obj_addr) (k: nat). L.memP x el /\ 1 <= k /\ k < U64.v (wosize_of_object x g0) /\
                                              U64.v s == U64.v x + k * 8
        with begin
          same_heads_obj g0 g x;
          eblock_not_closure g0 x;
          assert (field_addr g x k == a);
          body_write g 0UL x k (fixed_key none fwd v dd);
          SPM.same_heads_trans g0 g (write_word g a (fixed_key none fwd v dd))
        end
    end
#pop-options

#push-options "--z3rlimit 40 --fuel 1 --ifuel 0"
let rec fix_slots_heads (none: U64.t) (fwd: Promote.forwarding_map) (g0 g: heap) (el: list obj_addr)
                        (sl dl: seq U64.t) (i n: nat)
  : Lemma (requires SPI.same_heads g0 g /\ (forall (x: obj_addr). L.memP x el ==> eblock g0 x) /\
                    slots_ok g0 el sl /\ n <= Seq.length sl /\ n <= Seq.length dl)
          (ensures SPI.same_heads g0 (fix_slots none fwd g sl dl i n))
          (decreases (n - i))
  = if i >= n then ()
    else begin
      let s = Seq.index sl i in
      let dd = Seq.index dl i in
      fix_one_heads none fwd g0 g el s dd;
      fix_slots_heads none fwd g0 (fix_one none fwd g s dd) el sl dl (i + 1) n
    end
#pop-options

/// ---------------------------------------------------------------------------
/// The collection
/// ---------------------------------------------------------------------------

/// What the run invariant gives the collection.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
let minor_pre (r: real_state)
  : Lemma (requires PD.phase_shape r)
          (ensures (let free = GI.phase_free r.phase in
                    let ms = r.memory.nursery in
                    let g = r.memory.major in
                    free_def_ok free /\ Promote.allocations_not_free r.phase free /\
                    CV.promote_pre ms g r.free_list /\ well_formed_heap_with free g /\
                    GenInv.minor_heap_shape ms /\ minor_wf ms /\ minor_infix_wf ms /\
                    blocks_fit g /\ no_infix_block g))
  = let free = GI.phase_free r.phase in
    let ms = r.memory.nursery in
    let g = r.memory.major in
    GI.phase_shape_collection ms g r.free_list r.phase r.scan_pos;
    GenInv.collection_shape_with_elim r.phase free ms g r.free_list;
    GenInv.major_shape_with_elim r.phase free g r.free_list;
    GenInv.minor_heap_shape_elim ms
#pop-options

/// The promotion and the pointer update of a collection.
let prom_of (r: real_state) (roots: seq U64.t) : GTot Promote.promote_all_result =
  Cheney.cheney_promote r.phase r.memory.nursery r.memory.major r.free_list (collector_roots r roots)

let minor_result_is (r: real_state) (roots: seq U64.t)
  : Lemma (let p = prom_of r roots in
           let free = GI.phase_free r.phase in
           (minor_result r roots).Promote.mc_major ==
             Promote.update_walk p.Promote.major_final (in_use free p.Promote.major_final) p.Promote.fwd_map /\
           (minor_result r roots).Promote.mc_fwd == p.Promote.fwd_map /\
           (minor_result r roots).Promote.mc_minor == minor_reset r.memory.nursery)
  = ()

/// **An allocated block stays**, not free, with its header, and, if it is
/// no-scan, with its fields.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let old_block_kept (r: real_state) (roots: seq U64.t) (x: obj_addr)
  : Lemma (requires PD.phase_shape r /\ in_use (GI.phase_free r.phase) r.memory.major x)
          (ensures (let free = GI.phase_free r.phase in
                    let g = r.memory.major in
                    let g' = (minor_result r roots).Promote.mc_major in
                    in_use free g' x /\ Seq.mem x (objects zero_addr g') /\
                    read_word g' (hd_address x) == read_word g (hd_address x) /\
                    (is_no_scan x g ==>
                       (forall (j: nat). j < U64.v (wosize_of_object x g) ==> field g' x j == field g x j))))
  = let free = GI.phase_free r.phase in
    let ms = r.memory.nursery in
    let g = r.memory.major in
    let fp = r.free_list in
    let rs = collector_roots r roots in
    let p = prom_of r roots in
    let pm = p.Promote.major_final in
    let fwd = p.Promote.fwd_map in
    let upd = in_use free pm in
    minor_pre r;
    minor_result_is r roots;
    free_def_ok_elim free;
    CV.cheney_promote_keeps_in_use r.phase free ms g fp rs x;
    Frame.cheney_promote_frame_old_header r.phase ms g fp rs x;
    CS.cheney_promote_preserves_wfh_part1 r.phase ms g fp rs;
    CV.update_walk_keeps_in_use free pm upd fwd x;
    PUpd.update_walk_preserves_objects pm upd fwd;
    PUpd.update_walk_preserves_header pm upd fwd x;
    if is_no_scan x g then begin
      same_header g pm x;
      is_no_scan_spec x g; is_no_scan_spec x pm;
      let fj (j: nat)
        : Lemma (requires j < U64.v (wosize_of_object x g))
                (ensures field (Promote.update_walk pm upd fwd) x j == field g x j)
        = if U64.v x + j * 8 + 8 <= heap_size then begin
            FStar.Math.Lemmas.lemma_mod_plus (U64.v x) j 8;
            Frame.cheney_promote_frame_old_fields r.phase ms g fp rs x j;
            PUpd.update_walk_preserves_skipped_field pm upd fwd x j
          end
      in
      FStar.Classical.forall_intro (FStar.Classical.move_requires fj)
    end
#pop-options

/// **A stored word names, after the collection, the block it named**.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let storable_minor (r: real_state) (roots: seq U64.t) (v: U64.t)
  : Lemma (requires PD.phase_shape r /\ SPI.storable (GI.phase_free r.phase) r.memory.major v)
          (ensures SPI.storable (GI.phase_free r.phase) (minor_result r roots).Promote.mc_major v)
  = if is_pointer v then begin
      let free = GI.phase_free r.phase in
      let ms = r.memory.nursery in
      let g = r.memory.major in
      let g' = (minor_result r roots).Promote.mc_major in
      let t = resolve_object (v <: obj_addr) g in
      minor_pre r;
      free_def_ok_elim free;
      assert (in_use free g t);
      Edges.cheney_collect_frame_target_header r.phase ms g r.free_list free (collector_roots r roots) v;
      old_block_kept r roots t;
      same_header g g' (v <: obj_addr);
      same_header g g' t;
      is_infix_spec v g; is_infix_spec v g';
      (if is_infix v g then begin
         infix_addr_wf_elim g (objects zero_addr g) v;
         infix_addr_wf_resolve g (objects zero_addr g) v;
         parent_closure_addr_nat_spec v g;
         resolve_infix_spec v g;
         assert (U64.uint_to_t (U64.v v - U64.v (wosize_of_object (v <: obj_addr) g) * 8) == t)
       end);
      infix_addr_wf_transfer g g' (objects zero_addr g) (objects zero_addr g') v
    end
#pop-options

/// A promoted address is a major one, not a nursery pointer.
let above_minor (w: U64.t)
  : Lemma (requires U64.v w > U64.v zero_addr /\ U64.v w % 8 == 0) (ensures ~(GB.is_young w))
  = GBase.zero_addr_above_minor ();
    GBase.to_minor_offset_stable_above_minor w

/// Where a young key's block lies, and its delta.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
let young_blk (ms: minor_state) (v: U64.t)
  : Lemma (requires minor_infix_wf ms /\ GB.is_young v /\
                    Seq.mem (resolve_minor ms (GBase.to_minor_offset v)) (minor_objects ms))
          (ensures (let off = GBase.to_minor_offset v in
                    let d = key_delta ms v in
                    let blk = resolve_minor ms off in
                    U64.v d <= U64.v off /\
                    U64.uint_to_t ((U64.v off - U64.v d) % pow2 64) == blk /\
                    Promote.is_minor_pointer blk /\
                    (is_infix_in_minor ms off <==> U64.v d <> 0) /\
                    (is_infix_in_minor ms off ==>
                       blk == infix_parent ms off /\ U64.v d == U64.v off - U64.v blk /\
                       U64.v off - U64.v blk < minor_wosize ms blk * 8)))
  = let off = GBase.to_minor_offset v in
    key_delta_resolves ms v;
    FStar.Math.Lemmas.small_mod (U64.v off - U64.v (key_delta ms v)) (pow2 64);
    if is_infix_in_minor ms off then begin
      infix_parent_value ms off;
      infix_parent_in_minor_objects ms off
    end else resolve_minor_non_infix ms off
#pop-options

let add_zero (f d: U64.t) : Lemma (requires U64.v d == 0) (ensures U64.add_mod f d == f)
  = FStar.Math.Lemmas.small_mod (U64.v f) (pow2 64);
    U64.v_inj (U64.add_mod f d) f

/// A block whose tag is not the infix tag is not infix.
let not_infix_of_tag (x: obj_addr) (g: heap) (t: nat)
  : Lemma (requires U64.v (tag_of_object x g) == t /\ t <> 249) (ensures ~(is_infix x g))
  = is_infix_spec x g; infix_tag_val ()

/// A block fits in the heap.
let block_fits (g: heap) (x: obj_addr)
  : Lemma (requires blocks_fit g /\ Seq.mem x (objects zero_addr g))
          (ensures U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size)
  = hd_address_spec x

/// The pointer update keeps an interior pointer into a non-free closure,
/// and what it names.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let interior_after_update (free: free_def) (pm: heap) (fwd: Promote.forwarding_map) (f: obj_addr) (t: obj_addr)
  : Lemma (requires free_def_ok free /\ blocks_fit pm /\ Fwd.derived_ok pm f (U64.v t) /\ in_use free pm f)
          (ensures (let g' = Promote.update_walk pm (in_use free pm) fwd in
                    SPI.storable free g' t))
  = let upd = in_use free pm in
    let g' = Promote.update_walk pm upd fwd in
    assert (is_infix t pm /\ infix_addr_wf pm (objects zero_addr pm) t /\ resolve_object t pm == f);
    infix_addr_wf_elim pm (objects zero_addr pm) t;
    CV.update_walk_frame_target_header pm upd fwd t;
    PUpd.update_walk_preserves_objects pm upd fwd;
    PUpd.update_walk_preserves_header pm upd fwd f;
    CV.update_walk_keeps_in_use free pm upd fwd f;
    resolve_object_locality t pm g';
    is_infix_spec t pm; is_infix_spec t g';
    same_header pm g' t;
    same_header pm g' f;
    parent_closure_addr_nat_spec t pm;
    resolve_infix_spec t pm;
    assert (U64.uint_to_t (U64.v t - U64.v (wosize_of_object t pm) * 8) == f);
    infix_addr_wf_transfer pm g' (objects zero_addr pm) (objects zero_addr g') t
#pop-options

/// ... and a non-free block that is not interior.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
let block_after_update (free: free_def) (pm: heap) (fwd: Promote.forwarding_map) (f: obj_addr)
  : Lemma (requires free_def_ok free /\ blocks_fit pm /\ in_use free pm f /\ ~(is_infix f pm))
          (ensures (let g' = Promote.update_walk pm (in_use free pm) fwd in
                    SPI.storable free g' f))
  = let upd = in_use free pm in
    let g' = Promote.update_walk pm upd fwd in
    free_def_ok_elim free;
    CV.update_walk_keeps_in_use free pm upd fwd f;
    PUpd.update_walk_preserves_header pm upd fwd f;
    is_infix_spec f pm; is_infix_spec f g';
    same_header pm g' f;
    resolve_non_infix f g';
    infix_addr_wf_non_infix g' (objects zero_addr g') f
#pop-options

/// **The promoted copy of a young key's block is not free**: what the pass
/// writes for a key whose block was promoted is a major address, storable
/// after the collection -- the promoted block, or, for an interior pointer, a
/// well-formed interior pointer into the promoted closure.
#push-options "--z3rlimit 120 --fuel 0 --ifuel 0"
let fixed_storable (none: U64.t) (r: real_state) (roots: seq U64.t) (v: U64.t)
  : Lemma (requires PD.phase_shape r /\ none_ok none /\ GB.is_young v /\
                    Seq.mem (resolve_minor r.memory.nursery (GBase.to_minor_offset v)) (minor_objects r.memory.nursery))
          (ensures (let ms = r.memory.nursery in
                    let res = minor_result r roots in
                    let fwd = res.Promote.mc_fwd in
                    let blk = resolve_minor ms (GBase.to_minor_offset v) in
                    let d = key_delta ms v in
                    let w = fixed_key none fwd v d in
                    w == (if fwd blk <> 0UL then U64.add_mod (fwd blk) d else none) /\
                    ~(GB.is_young w) /\
                    SPI.storable (GI.phase_free r.phase) res.Promote.mc_major w))
  = let free = GI.phase_free r.phase in
    let ms = r.memory.nursery in
    let g = r.memory.major in
    let fp = r.free_list in
    let rs = collector_roots r roots in
    let p = prom_of r roots in
    let pm = p.Promote.major_final in
    let fwd = p.Promote.fwd_map in
    let upd = in_use free pm in
    let g' = (minor_result r roots).Promote.mc_major in
    let off = GBase.to_minor_offset v in
    let blk = resolve_minor ms off in
    let d = key_delta ms v in
    minor_pre r;
    minor_result_is r roots;
    young_blk ms v;
    free_def_ok_elim free;
    let f = fwd blk in
    if f <> 0UL then begin
      CS.cheney_promote_fwd_above_zero_addr r.phase ms g fp rs;
      CS.cheney_promote_preserves_wfh_part1 r.phase ms g fp rs;
      Flds.cheney_promote_fwd_target_not_free r.phase free ms g fp rs blk;
      Flds.cheney_promote_fwd_target_tag r.phase ms g fp rs blk;
      minor_objects_not_infix ms blk;
      let fo : obj_addr = f in
      not_infix_of_tag fo pm (minor_tag ms blk);
      if U64.v d = 0 then begin
        add_zero f d;
        above_minor f;
        block_after_update free pm fwd fo
      end else begin
        // an interior pointer: into the promoted closure
        Flds.cheney_promote_fwd_target_no_scan_iff_minor_tag r.phase ms g fp rs blk;
        block_fits pm fo;
        assert (U64.v f + (U64.v off - U64.v blk) < heap_size);
        Fwd.cheney_promote_infix_derived r.phase ms g fp rs off;
        let s = U64.v f + U64.v d in
        assert (Fwd.derived_ok pm f s);
        let t : obj_addr = U64.uint_to_t s in
        FStar.Math.Lemmas.small_mod s (pow2 64);
        assert (U64.add_mod f d == t);
        above_minor t;
        interior_after_update free pm fwd fo t
      end
    end
#pop-options

/// ---------------------------------------------------------------------------
/// The whole of it
/// ---------------------------------------------------------------------------

/// A listed ephemeron after the collection: the same block, not free.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
let listed_kept (none: U64.t) (r: real_state) (roots: seq U64.t) (x: obj_addr)
  : Lemma (requires PD.phase_shape r /\ is_ephe (GI.phase_free r.phase) r.memory.major x)
          (ensures (let free = GI.phase_free r.phase in
                    let g = r.memory.major in
                    let g' = (minor_result r roots).Promote.mc_major in
                    is_ephe free g' x /\ eblock g' x /\ eblock g x /\
                    wosize_of_object x g' == wosize_of_object x g /\
                    (forall (j: nat). j < U64.v (wosize_of_object x g) ==> field g' x j == field g x j)))
  = let free = GI.phase_free r.phase in
    let g = r.memory.major in
    let g' = (minor_result r roots).Promote.mc_major in
    minor_pre r;
    eblock_of_ephe free g x;
    is_no_scan_spec x g; no_scan_tag_val ();
    old_block_kept r roots x;
    same_header g g' x;
    free_def_ok_elim free
#pop-options

/// The slots are keys of the same ephemerons, of the same sizes.
let slots_transport (g g': heap) (el: list obj_addr) (sl: seq U64.t)
  : Lemma (requires slots_ok g el sl /\
                    (forall (x: obj_addr). L.memP x el ==> wosize_of_object x g' == wosize_of_object x g))
          (ensures slots_ok g' el sl)
  = let one (j: nat{j < Seq.length sl}) : Lemma (key_slot_of g' el (Seq.index sl j))
      = eliminate exists (x: obj_addr) (i: nat). L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) /\
                                             U64.v (Seq.index sl j) == U64.v x + i * 8
        with ()
    in
    let one' (j: nat) : Lemma (j < Seq.length sl ==> key_slot_of g' el (Seq.index sl j))
      = if j < Seq.length sl then one j in
    FStar.Classical.forall_intro one'

/// Every slot is in the body of a listed ephemeron.
let slots_in_bodies (g: heap) (el: list obj_addr) (sl: seq U64.t) (b: hp_addr)
  : Lemma (requires slots_ok g el sl /\ (forall (x: obj_addr). L.memP x el ==> ~(SPM.in_body g x b)))
          (ensures forall (j: nat). j < Seq.length sl ==> Seq.index sl j <> b)
  = let one (j: nat{j < Seq.length sl}) : Lemma (Seq.index sl j <> b)
      = eliminate exists (x: obj_addr) (i: nat). L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) /\
                                             U64.v (Seq.index sl j) == U64.v x + i * 8
        with FStar.Math.Lemmas.lemma_mult_lt_right 8 i (U64.v (wosize_of_object x g))
    in
    let one' (j: nat) : Lemma (j < Seq.length sl ==> Seq.index sl j <> b)
      = if j < Seq.length sl then one j in
    FStar.Classical.forall_intro one'

/// The pass touches only the bodies of listed ephemerons.
let fix_outside (none: U64.t) (fwd: Promote.forwarding_map) (g: heap) (el: list obj_addr) (sl dl: seq U64.t)
  : Lemma (requires slots_ok g el sl)
          (ensures outside g el (fix_slots none fwd g sl dl 0 (Seq.length sl)))
  = fix_slots_frame none fwd g sl dl 0 (Seq.length sl);
    FStar.Classical.forall_intro (FStar.Classical.move_requires (slots_in_bodies g el sl))

/// No slot is the link of a listed ephemeron.
let slot_not_link (g: heap) (el: list obj_addr) (sl: seq U64.t) (y: obj_addr)
  : Lemma (requires slots_ok g el sl /\ L.memP y el /\ (forall (x: obj_addr). L.memP x el ==> eblock g x))
          (ensures forall (j: nat). j < Seq.length sl ==> Seq.index sl j <> y)
  = let one (j: nat{j < Seq.length sl}) : Lemma (Seq.index sl j <> y)
      = eliminate exists (x: obj_addr) (i: nat). L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) /\
                                             U64.v (Seq.index sl j) == U64.v x + i * 8
        with begin
          if x <> y then begin
            field_in_body g y 0;
            bodies_disjoint g y x (y <: hp_addr);
            FStar.Math.Lemmas.lemma_mult_lt_right 8 i (U64.v (wosize_of_object x g))
          end
        end
    in
    let one' (j: nat) : Lemma (j < Seq.length sl ==> Seq.index sl j <> y)
      = if j < Seq.length sl then one j in
    FStar.Classical.forall_intro one'

/// The delta of a slot at `b`.
let delta_at (ms: minor_state) (g: heap) (sl: seq U64.t) (b: hp_addr) (j: nat)
  : Lemma (j < Seq.length sl /\ U64.v (Seq.index sl j) == U64.v b ==>
           j < Seq.length (deltas_of ms g sl) /\ Seq.index (deltas_of ms g sl) j == slot_delta ms g b)
  = if j < Seq.length sl && U64.v (Seq.index sl j) = U64.v b then begin
      let c (k: nat{k < Seq.length sl}) : GTot U64.t = slot_delta ms g (Seq.index sl k) in
      Seq.init_ghost_index_ (Seq.length sl) c j;
      assert (Seq.index sl j == b)
    end

/// **One key, across the collection and the pass.**
#push-options "--z3rlimit 100 --fuel 0 --ifuel 0"
let key_after (none: U64.t) (r: real_state) (roots: seq U64.t) (el: list obj_addr) (sl: seq U64.t)
              (x: obj_addr) (i: nat)
  : Lemma (requires PD.phase_shape r /\ none_ok none /\ L.memP x el /\
                    is_ephe (GI.phase_free r.phase) r.memory.major x /\
                    1 <= i /\ i < U64.v (wosize_of_object x r.memory.major) /\
                    key_ok (GI.phase_free r.phase) r.memory.nursery r.memory.major (field r.memory.major x i) /\
                    young_covered r.memory.major el sl)
          (ensures (let free = GI.phase_free r.phase in
                    let ms = r.memory.nursery in
                    let res = minor_result r roots in
                    let fwd = res.Promote.mc_fwd in
                    let v = field r.memory.major x i in
                    let w2 = field (minor_fix none r roots sl) x i in
                    (~(GB.is_young v) ==> w2 == v) /\
                    (GB.is_young v ==>
                       (let blk = resolve_minor ms (GBase.to_minor_offset v) in
                        w2 == (if fwd blk <> 0UL then U64.add_mod (fwd blk) (key_delta ms v) else none))) /\
                    ~(GB.is_young w2) /\
                    SPI.storable free res.Promote.mc_major w2))
  = let free = GI.phase_free r.phase in
    let ms = r.memory.nursery in
    let g = r.memory.major in
    let res = minor_result r roots in
    let fwd = res.Promote.mc_fwd in
    let g' = res.Promote.mc_major in
    let dl = deltas_of ms g sl in
    let n = Seq.length sl in
    listed_kept none r roots x;
    field_in_body g x i;
    let b : hp_addr = U64.uint_to_t (U64.v x + i * 8) in
    let v = field g x i in
    assert (read_word g b == v);
    assert (read_word g' b == v);
    let d = slot_delta ms g b in
    FStar.Classical.forall_intro (delta_at ms g sl b);
    if GB.is_young v then begin
      assert (d == key_delta ms v);
      minor_pre r;
      fixed_storable none r roots v;
      assert (slot_at sl 0 n b);
      fix_slots_at none fwd g' sl dl 0 n b d
    end else begin
      fix_slots_at none fwd g' sl dl 0 n b d;
      storable_minor r roots v
    end
#pop-options

/// **Weak arrays across a minor collection** (`minor_fix`): with every key
/// in the nursery remembered, the collection and the pass keep `ephe_ok`
/// (now with no key in the nursery: it is empty), keep every header, write
/// only into the bodies of listed ephemerons, and (**erasure soundness**) a
/// key is as it was unless it was a nursery pointer, which becomes the
/// forwarded address of its block (the closure, for an interior pointer)
/// plus its offset into it, or `none` exactly when the collection did not
/// promote that block.
#push-options "--z3rlimit 100 --fuel 0 --ifuel 0"
let minor_fix_ok (none: U64.t) (r: real_state) (roots: seq U64.t) (hd: U64.t) (el: list obj_addr)
                 (sl: seq U64.t)
  : Lemma (requires PD.phase_shape r /\ PD.phase_shape (minor_after r roots) /\
                    ephe_ok none (GI.phase_free r.phase) r.memory.nursery r.memory.major hd el /\
                    slots_ok r.memory.major el sl /\ young_covered r.memory.major el sl)
          (ensures (let free = GI.phase_free r.phase in
                    let ms = r.memory.nursery in
                    let g = r.memory.major in
                    let res = minor_result r roots in
                    let fwd = res.Promote.mc_fwd in
                    let g2 = minor_fix none r roots sl in
                    ephe_ok none free res.Promote.mc_minor g2 hd el /\
                    SPI.same_heads res.Promote.mc_major g2 /\ outside res.Promote.mc_major el g2 /\
                    slots_ok res.Promote.mc_major el sl /\
                    (forall (x: obj_addr). L.memP x el ==> eblock res.Promote.mc_major x /\ is_ephe free res.Promote.mc_major x) /\
                    (forall (x: obj_addr) (i: nat).
                       L.memP x el /\ 1 <= i /\ i < U64.v (wosize_of_object x g) ==>
                       (let v = field g x i in
                        (~(GB.is_young v) ==> field g2 x i == v) /\
                        (GB.is_young v ==>
                           (let blk = resolve_minor ms (GBase.to_minor_offset v) in
                            field g2 x i == (if fwd blk <> 0UL then U64.add_mod (fwd blk) (key_delta ms v) else none)))))))
  = let free = GI.phase_free r.phase in
    let ms = r.memory.nursery in
    let g = r.memory.major in
    let res = minor_result r roots in
    let fwd = res.Promote.mc_fwd in
    let g' = res.Promote.mc_major in
    let dl = deltas_of ms g sl in
    let g2 = minor_fix none r roots sl in
    minor_pre r;
    minor_pre (minor_after r roots);
    segment_mem free g hd el 0UL;
    let lk (x: obj_addr) : Lemma (requires L.memP x el)
                                 (ensures is_ephe free g' x /\ eblock g' x /\
                                          wosize_of_object x g' == wosize_of_object x g /\
                                          (forall (j: nat). j < U64.v (wosize_of_object x g) ==> field g' x j == field g x j))
      = listed_kept none r roots x in
    FStar.Classical.forall_intro (FStar.Classical.move_requires lk);
    slots_transport g g' el sl;
    SPM.same_heads_refl g';
    fix_slots_heads none fwd g' g' el sl dl 0 (Seq.length sl);
    fix_outside none fwd g' el sl dl;
    SPI.same_heads_facts g' g2;
    SPM.same_heads_part4 g' g2;
    heads_kept_outside free g' g2 el;
    // the list, from the head
    let ph (y: obj_addr) : Lemma (requires L.memP y el) (ensures field g2 y 0 == field g y 0 /\ is_ephe free g2 y)
      = lk y;
        same_heads_obj g' g2 y;
        field_in_body g' y 0;
        slot_not_link g' el sl y;
        fix_slots_frame none fwd g' sl dl 0 (Seq.length sl);
        assert (field g2 y 0 == field g' y 0)
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires ph);
    segment_frame free free g g2 hd el 0UL;
    // the keys
    let keys (y: obj_addr) : Lemma (requires L.memP y el) (ensures keys_ok free res.Promote.mc_minor g2 y)
      = lk y;
        same_heads_obj g' g2 y;
        let k (i: nat) : Lemma (1 <= i /\ i < U64.v (wosize_of_object y g2) ==>
                                key_ok free res.Promote.mc_minor g2 (field g2 y i))
          = if 1 <= i && i < U64.v (wosize_of_object y g2) then begin
              key_after none r roots el sl y i;
              SPI.storable_transfer g' g2 free free (field g2 y i)
            end
        in
        FStar.Classical.forall_intro k
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires keys);
    let sound (y: obj_addr) (i: nat)
      : Lemma (requires L.memP y el /\ 1 <= i /\ i < U64.v (wosize_of_object y g))
              (ensures (let v = field g y i in
                        (~(GB.is_young v) ==> field g2 y i == v) /\
                        (GB.is_young v ==>
                           (let blk = resolve_minor ms (GBase.to_minor_offset v) in
                            field g2 y i == (if fwd blk <> 0UL then U64.add_mod (fwd blk) (key_delta ms v) else none)))))
      = key_after none r roots el sl y i
    in
    FStar.Classical.forall_intro_2 (fun y -> FStar.Classical.move_requires (sound y))
#pop-options

/// ---------------------------------------------------------------------------
/// The pass keeps the run invariant
/// ---------------------------------------------------------------------------

let with_major (r: real_state) (g: heap) : real_state =
  { r with memory = { r.memory with major = g } }

/// One rewrite of a key: a raw store into the body of a no-scan block.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let fix_one_keeps (none: U64.t) (fwd: Promote.forwarding_map) (r: real_state) (h: GC.Gen.Run.History.cycle_history)
                  (g0: heap) (el: list obj_addr) (s d: U64.t)
  : Lemma (requires PD.run_invariant r h /\ SPI.same_heads g0 r.memory.major /\
                    (forall (x: obj_addr). L.memP x el ==> eblock g0 x /\ in_use (GI.phase_free r.phase) g0 x) /\
                    key_slot_of g0 el s)
          (ensures PD.run_invariant (with_major r (fix_one none fwd r.memory.major s d)) h)
  = let g = r.memory.major in
    if U64.v s >= heap_size || U64.v s % 8 <> 0 then ()
    else begin
      let a : hp_addr = s in
      let v = read_word g a in
      if GB.is_young v then
        eliminate exists (x: obj_addr) (k: nat). L.memP x el /\ 1 <= k /\ k < U64.v (wosize_of_object x g0) /\
                                              U64.v s == U64.v x + k * 8
        with begin
          let free = GI.phase_free r.phase in
          same_heads_obj g0 g x;
          SPI.same_heads_facts g0 g;
          GI.phase_shape_collection r.memory.nursery g r.free_list r.phase r.scan_pos;
          GenInv.collection_shape_with_elim r.phase free r.memory.nursery g r.free_list;
          GenInv.major_shape_with_elim r.phase free g r.free_list;
          assert (in_use free g x);
          is_no_scan_spec x g; no_scan_tag_val ();
          FStar.Math.Lemmas.lemma_mult_lt_right 8 k (U64.v (wosize_of_object x g0));
          assert (SPM.in_body g x a);
          PW.store_keeps r h x a (fixed_key none fwd v d) (with_major r (write_word g a (fixed_key none fwd v d)))
        end
    end
#pop-options

#push-options "--z3rlimit 60 --fuel 1 --ifuel 0"
let rec fix_keeps_from (none: U64.t) (fwd: Promote.forwarding_map) (r: real_state)
                       (h: GC.Gen.Run.History.cycle_history) (g0: heap) (el: list obj_addr) (sl dl: seq U64.t) (i n: nat)
  : Lemma (requires PD.run_invariant r h /\ SPI.same_heads g0 r.memory.major /\
                    (forall (x: obj_addr). L.memP x el ==> eblock g0 x /\ in_use (GI.phase_free r.phase) g0 x) /\
                    slots_ok g0 el sl /\ n <= Seq.length sl /\ n <= Seq.length dl)
          (ensures PD.run_invariant (with_major r (fix_slots none fwd r.memory.major sl dl i n)) h)
          (decreases (n - i))
  = if i >= n then ()
    else begin
      let g = r.memory.major in
      let s = Seq.index sl i in
      let d = Seq.index dl i in
      fix_one_keeps none fwd r h g0 el s d;
      fix_one_heads none fwd g0 g el s d;
      let r1 = with_major r (fix_one none fwd g s d) in
      fix_keeps_from none fwd r1 h g0 el sl dl (i + 1) n
    end
#pop-options

/// **The pass keeps the run invariant** (and the history).
let fix_keeps_run_invariant (none: U64.t) (fwd: Promote.forwarding_map) (r: real_state)
                            (h: GC.Gen.Run.History.cycle_history) (el: list obj_addr) (sl dl: seq U64.t)
  : Lemma (requires PD.run_invariant r h /\
                    (forall (x: obj_addr). L.memP x el ==> eblock r.memory.major x /\
                                                       in_use (GI.phase_free r.phase) r.memory.major x) /\
                    slots_ok r.memory.major el sl /\ Seq.length sl <= Seq.length dl)
          (ensures PD.run_invariant (with_major r (fix_slots none fwd r.memory.major sl dl 0 (Seq.length sl))) h)
  = SPM.same_heads_refl r.memory.major;
    fix_keeps_from none fwd r h r.memory.major el sl dl 0 (Seq.length sl)
