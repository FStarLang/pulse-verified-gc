/// ---------------------------------------------------------------------------
/// GC.Spec.Pages.CarvePhases - carving pages keeps the invariant of every phase
/// ---------------------------------------------------------------------------
///
/// `GC.Spec.Pages.Carve` proves that taking pages out of the reserve keeps
/// `pages_ok`, the invariant between collections.  The allocator also runs
/// while the collector marks and while it sweeps.  Here:
///   - **marking** (`carve_mc`): the invariant holds up to the colours of the
///     objects in use.  Carving writes only inside the reserve's blue block, so
///     it commutes with whitening those objects (`carve_whiten`);
///   - **sweeping** (`carve_sw`): the mid-sweep invariant, with some pages
///     unswept.  The blocks in use are the same before and after, and keep
///     their contents (`sw_use`, `sw_block`).
/// `carve_phase` and `carve_to_phase` state it for every phase at once, on the
/// invariant the allocator's interface uses (`MidSweepAlloc.inv_sw`).

module GC.Spec.Pages.CarvePhases

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Lib.Header
open GC.Spec.Pages.Params
open GC.Spec.Pages.Layout
open GC.Spec.Pages.Map
open GC.Spec.Pages.Walk
open GC.Spec.Pages.Shape
open GC.Spec.Pages.Inv
open GC.Spec.Pages.Frame
open GC.Spec.Pages.Blocks
open GC.Spec.Pages.Theorems
open GC.Spec.Pages.Recolour
open GC.Spec.Pages.ColourFacts
open GC.Spec.Pages.AllocPhase
open GC.Spec.Pages.Carve

module U64 = FStar.UInt64
module Seq = FStar.Seq
module L = FStar.List.Tot
module Wf = GC.Spec.Pages.Wf
module R = GC.Spec.Pages.Replace
module St = GC.Spec.Pages.Step
module G = GC.Spec.Pages.Graft
module MS = GC.Spec.Pages.MidSweep
module MA = GC.Spec.Pages.MidSweepAlloc
module MP = GC.Spec.Pages.MarkPhase
module PA = GC.Spec.Pages.Allocator
module I = GC.Spec.AllocIface
module SPI = GC.Spec.SweepPhase.Intrinsic

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// Marking: the invariant up to colours
/// ---------------------------------------------------------------------------

/// The reserve's block is in the real heap too, and holds no header of an
/// object in use.
let mc_reserve (g: heap) (ys: list obj_addr) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires well_formed_heap g /\ live_list g ys /\ pages_ok (whiten g ys) st /\ frontier st.pm i)
          (ensures map_ok st.pm /\ reserve_at g i /\ avoid_range ys (page_base i) pages_end)
  = let gw = whiten g ys in
    let a = page_base i in
    mc_ctx g ys st;
    St.pages_ok_elim gw st;
    reserve_at_frontier gw st.pm i;
    rest_w_bound i;
    blue_avoid gw ys a;
    page_base_mono i n_pages;
    page_base_aligned i;
    pages_end_bound ();
    assert (avoid ys a);
    paint_hdr g ys White a;
    let x : obj_addr = f_address (mk_hp_addr a) in
    f_address_spec (mk_hp_addr a);
    assert (U64.v x == a + 8);
    assert (words_at gw a == rest_w i);
    assert (reserve_shape g i);
    whiten_objects g ys;
    R.obj_iff gw x;
    R.obj_iff g x;
    assert (steps_to g R.z a)

/// Carving commutes with whitening the objects in use.
let carve_whiten (g: heap) (ys: list obj_addr) (i: nat{i < n_pages})
  : Lemma (requires avoid_range ys (page_base i) pages_end)
          (ensures carve_heap (whiten g ys) i == whiten (carve_heap g i) ys)
  = page_base_mono i n_pages;
    if i + 1 < n_pages then begin
      page_base_mono i (i + 1);
      page_base_mono (i + 1) n_pages;
      paint_wr g ys White (page_base (i + 1)) (rest_hdr (i + 1));
      paint_wr (wr g (page_base (i + 1)) (rest_hdr (i + 1))) ys White (page_base i) one_hdr
    end
    else paint_wr g ys White (page_base i) one_hdr

let live_list_kept (g g': heap) (ys: list obj_addr)
  : Lemma (requires live_list g ys /\ others_unchanged g g') (ensures live_list g' ys)
  = let one (y: obj_addr) : Lemma (L.mem y ys ==> Seq.mem y (objects zero_addr g') /\ ~(is_blue y g'))
      = if L.mem y ys then color_of_header_eq y g g'
    in
    FStar.Classical.forall_intro one

let carve_mc_at (g: heap) (ys: list obj_addr) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires well_formed_heap g /\ live_list g ys /\ pages_ok (whiten g ys) st /\ frontier st.pm i)
          (ensures (let (g', st') = carve g st i in
                    well_formed_heap g' /\ live_list g' ys /\ pages_ok (whiten g' ys) st' /\
                    carved g g' st st' i (i + 1)))
  = let g' = carve_heap g i in
    mc_reserve g ys st i;
    mc_ctx g ys st;
    carve_ok (whiten g ys) st i;
    carve_whiten g ys i;
    carve_carved g st i;
    live_list_kept g g' ys;
    whiten_facts g' ys

/// **Carving a page keeps the invariant up to colours.**
let carve_mc (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires pages_ok_mc g st /\ frontier st.pm i)
          (ensures (let (g', st') = carve g st i in
                    pages_ok_mc g' st' /\ carved g g' st st' i (i + 1)))
  = eliminate exists (ys: list obj_addr). live_list g ys /\ pages_ok (whiten g ys) st
    with carve_mc_at g ys st i

let carve_all_swept (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires MP.all_swept st) (ensures MP.all_swept (carve_st st i))
  = ()

/// ---------------------------------------------------------------------------
/// Sweeping: the mid-sweep invariant
/// ---------------------------------------------------------------------------

/// The carved page is a free page before and after, so it is swept: the
/// unswept words are the same.
let carve_uw (st: pstate) (i: nat{i < n_pages}) (a: nat)
  : Lemma (requires map_ok st.pm /\ frontier st.pm i)
          (ensures G.uw (carve_st st i).pm a == G.uw st.pm a)
  = reveal_opaque (`%G.uw) G.uw;
    assert (reserved st.pm i);
    assert (free_ok st.pm i);
    if U64.v zero_addr <= a && a < pages_end then page_of_spec a

/// The context of the lemmas below.
let sw_ctx (g: heap) (st: pstate) (i: nat{i < n_pages}) : prop =
  map_ok st.pm /\ frontier st.pm i /\ reserve_at g i

/// Inside the reserve every block is blue, before and after.
let sw_inside (g: heap) (st: pstate) (i: nat{i < n_pages}) (x: obj_addr)
  : Lemma (requires sw_ctx g st i /\ page_base i <= U64.v x - 8 /\ U64.v x - 8 < pages_end)
          (ensures (let g' = carve_heap g i in
                    (Seq.mem x (objects zero_addr g) ==> is_blue x g) /\
                    (Seq.mem x (objects zero_addr g') ==>
                       is_blue x g' /\ getTag (hdr g' (U64.v x - 8)) <> infix_tag)))
  = let g' = carve_heap g i in
    let a = page_base i in
    carve_replaces g i;
    R.replaces_frame_prefix g g' a pages_end;
    R.replace_obj_in g a pages_end x;
    R.replace_obj_in g' a pages_end x;
    R.hdr_obj g x;
    R.hdr_obj g' x;
    is_blue_iff x g;
    is_blue_iff x g'

/// The blocks in use are the same.
let sw_use (g: heap) (st: pstate) (i: nat{i < n_pages}) (x: obj_addr)
  : Lemma (requires sw_ctx g st i)
          (ensures in_use (MS.free_sw (carve_st st i).pm) (carve_heap g i) x ==
                   in_use (MS.free_sw st.pm) g x)
  = let g' = carve_heap g i in
    let h = U64.v x - 8 in
    if page_base i <= h && h < pages_end then sw_inside g st i x
    else begin
      carve_replaces g i;
      R.replace_obj_out g g' (page_base i) pages_end x;
      carve_uw st i h;
      if Seq.mem x (objects zero_addr g) then begin
        hd_address_spec x;
        R.hdr_obj g x;
        color_of_header_eq x g g';
        is_white_iff x g;
        is_white_iff x g';
        is_blue_iff x g;
        is_blue_iff x g'
      end
    end

/// And each keeps its block.
let sw_block (g: heap) (st: pstate) (i: nat{i < n_pages}) (x: obj_addr)
  : Lemma (requires sw_ctx g st i /\ in_use (MS.free_sw st.pm) g x)
          (ensures SPI.same_block g (carve_heap g i) (hd_address x))
  = let h = U64.v x - 8 in
    hd_address_spec x;
    if page_base i <= h && h < pages_end then sw_inside g st i x
    else begin
      carve_replaces g i;
      R.hdr_obj g x;
      R.replace_obj_out g (carve_heap g i) (page_base i) pages_end x
    end

let sw_infix (g: heap) (st: pstate) (i: nat{i < n_pages}) (x: obj_addr)
  : Lemma (requires sw_ctx g st i /\ no_infix_block g /\ Seq.mem x (objects zero_addr (carve_heap g i)))
          (ensures ~(is_infix x (carve_heap g i)))
  = let g' = carve_heap g i in
    let h = U64.v x - 8 in
    hd_address_spec x;
    R.hdr_obj g' x;
    is_infix_spec x g';
    if page_base i <= h && h < pages_end then sw_inside g st i x
    else begin
      carve_replaces g i;
      R.replace_obj_out g g' (page_base i) pages_end x;
      R.hdr_obj g x;
      resolve_object_locality x g g'
    end

let sw_wf (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires sw_ctx g st i /\ well_formed_heap_with (MS.free_sw st.pm) g)
          (ensures well_formed_heap_with (MS.free_sw (carve_st st i).pm) (carve_heap g i))
  = let g' = carve_heap g i in
    let pm' = (carve_st st i).pm in
    wf_with_parts ();
    MS.free_sw_ok pm';
    FStar.Classical.forall_intro (FStar.Classical.move_requires (sw_infix g st i));
    FStar.Classical.forall_intro (sw_use g st i);
    FStar.Classical.forall_intro (FStar.Classical.move_requires (sw_block g st i));
    SPI.wf_transport g g' (MS.free_sw st.pm) (MS.free_sw pm')

/// Every page below the frontier keeps its words, so an unswept page still
/// holds no grey block.
let sw_no_grey (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires sw_ctx g st i /\ MS.no_grey_unswept g st.pm)
          (ensures MS.no_grey_unswept (carve_heap g i) (carve_st st i).pm)
  = let g' = carve_heap g i in
    let pm = st.pm in
    let pm' = (carve_st st i).pm in
    carve_replaces g i;
    let pool (j: nat{j < n_pages}) (c: nat{c < n_cls}) (k: nat)
      : Lemma ((entry pm' j).kind == Pool c /\ not (entry pm' j).swept /\ k < n_slots c /\ slot_used g' j c k ==>
               color_at g' (slot_base j c k) =!= Gray)
      = if (entry pm' j).kind = Pool c && not (entry pm' j).swept && k < n_slots c then begin
          assert (not (reserved pm j) /\ j < i);
          page_base_mono (j + 1) i;
          slot_kept g g' j c k;
          slot_frame g g' j c k
        end
    in
    FStar.Classical.forall_intro_3 pool;
    let run (h: nat{h < n_pages}) (a: nat)
      : Lemma (LargeHead? (entry pm' h).kind /\ not (entry pm' h).swept /\
               run_block g' h (run_len (entry pm' h).kind) a ==> color_at g' a =!= Gray)
      = if LargeHead? (entry pm' h).kind && not (entry pm' h).swept then begin
          assert (not (reserved pm h) /\ h < i);
          frontier_first pm i;
          assert (reserved pm i);
          St.span_apart pm i n_pages h;
          page_base_mono h i;
          run_block_frame g g' h (run_len (entry pm h).kind) a
        end
    in
    FStar.Classical.forall_intro_2 run

/// **Carving a page keeps the mid-sweep invariant.**
let carve_sw (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires MS.pages_ok_sw g st /\ frontier st.pm i)
          (ensures (let (g', st') = carve g st i in
                    MS.pages_ok_sw g' st' /\ carved g g' st st' i (i + 1)))
  = MS.pages_ok_sw_elim g st;
    reserve_at_frontier g st.pm i;
    assert (clauses g st);
    carve_clauses g st i;
    carve_carved g st i;
    sw_no_grey g st i;
    sw_wf g st i;
    MS.pages_ok_sw_intro (carve_heap g i) (carve_st st i)

/// ---------------------------------------------------------------------------
/// Every phase
/// ---------------------------------------------------------------------------

/// What the heap-level facts need holds in every phase.
let phase_ctx (ph: I.phase) (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires MA.inv_sw ph g st /\ frontier st.pm i) (ensures sw_ctx g st i)
  = match ph with
    | I.Idle -> St.pages_ok_elim g st; reserve_at_frontier g st.pm i
    | I.Marking ->
      eliminate exists (ys: list obj_addr). live_list g ys /\ pages_ok (whiten g ys) st
      with mc_reserve g ys st i
    | I.Sweeping -> MS.pages_ok_sw_elim g st; reserve_at_frontier g st.pm i

/// **Carving a page keeps the invariant, in every phase**, and leaves alone
/// what `carved` lists: the objects in use, the unswept pages, the lists.
let carve_phase (ph: I.phase) (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires MA.inv_sw ph g st /\ frontier st.pm i)
          (ensures (let (g', st') = carve g st i in
                    MA.inv_sw ph g' st' /\ carved g g' st st' i (i + 1)))
  = match ph with
    | I.Idle -> carve_ok g st i; carve_all_swept st i
    | I.Marking -> carve_mc g st i; carve_all_swept st i
    | I.Sweeping -> carve_sw g st i

/// **So does carving up to any page.**
let rec carve_to_phase (ph: I.phase) (g: heap) (st: pstate) (i: nat) (j: nat{i <= j /\ j <= n_pages})
  : Lemma (requires MA.inv_sw ph g st /\ frontier st.pm i)
          (ensures (let (g', st') = carve_to g st i j in
                    MA.inv_sw ph g' st' /\ carved g g' st st' i j))
          (decreases (j - i))
  = if i = j then begin carve_to_nil g st i; carved_refl g st i end
    else begin
      let g1 = carve_heap g i in
      let st1 = carve_st st i in
      phase_ctx ph g st i;
      carve_to_step g st i j;
      carve_phase ph g st i;
      carve_to_phase ph g1 st1 (i + 1) j;
      carve_to_below g1 st1 (i + 1) j;
      carved_trans g (fst (carve_to g st i j)) st (snd (carve_to g st i j)) i j
    end
