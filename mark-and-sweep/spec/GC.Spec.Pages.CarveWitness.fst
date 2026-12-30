/// ---------------------------------------------------------------------------
/// GC.Spec.Pages.CarveWitness - carving, on states that exist
/// ---------------------------------------------------------------------------
///
/// The vacuity rule (docs/pages-allocator-proof-plan.md §18): the hypotheses of
/// `CarvePhases.carve_phase` and `carve_to_phase` hold of states built here,
/// one for each phase, from the empty heap of pages.
///
/// In each, page 0 is a run of one page that holds one object, X, and every
/// other page is still in the reserve, so the frontier is page 1:
///   - `Idle`: X is white, its page swept;
///   - `Marking`: X is black, its page swept, so the invariant holds up to
///     colours only;
///   - `Sweeping`: X is black and its page is **unswept**, so the state is
///     really in the middle of a sweep.
///
/// The three witnesses, each in every phase, on a heap of at least 4 pages:
///   1. `one_page`: page 1 is carved, and reserve is left;
///   2. `run_across`: page 1 is free and below the frontier, page 2 is above
///      it.  Carving to page 3 makes them two ordinary free pages in a row,
///      which a large run can take;
///   3. `last_page`: the last page of the reserve is carved, and nothing is
///      left: one header is written, not two.

module GC.Spec.Pages.CarveWitness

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
open GC.Spec.Pages.Cells
open GC.Spec.Pages.Blocks
open GC.Spec.Pages.Theorems
open GC.Spec.Pages.Recolour
open GC.Spec.Pages.ColourFacts
open GC.Spec.Pages.AllocPhase
open GC.Spec.Pages.Carve
open GC.Spec.Pages.CarvePhases

module U64 = FStar.UInt64
module Seq = FStar.Seq
module L = FStar.List.Tot
module Wf = GC.Spec.Pages.Wf
module HE = GC.Gen.HeapExtensional
module Init = GC.Spec.Pages.Init
module A = GC.Spec.Pages.Alloc
module R = GC.Spec.Pages.Replace
module St = GC.Spec.Pages.Step
module G = GC.Spec.Pages.Graft
module MS = GC.Spec.Pages.MidSweep
module MA = GC.Spec.Pages.MidSweepAlloc
module MP = GC.Spec.Pages.MarkPhase
module I = GC.Spec.AllocIface
module SPI = GC.Spec.SweepPhase.Intrinsic

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The state with X
/// ---------------------------------------------------------------------------

let enough : prop = n_pages >= 4

/// The empty heap of pages, its first page carved.
let h0 (g: heap{enough}) : GTot heap = carve_heap (Init.init_heap g) 0
let s0 : (s: pstate) = if n_pages > 0 then carve_st Init.init_state 0 else Init.init_state

let base_ok (g: heap{enough})
  : Lemma (pages_ok (h0 g) s0 /\ well_formed_heap (h0 g) /\ frontier s0.pm 1 /\
           entry s0.pm 0 == free_entry /\ free_page_shape (h0 g) 0)
  = A.init_alloc_pre g;
    assert (frontier Init.init_state.pm 0);
    carve_ok (Init.init_heap g) Init.init_state 0

/// X fills page 0.
let wzX : (w: nat{w < pow2 54 /\ w + 1 == page_wsize}) = rest_w_bound 0; page_wsize - 1

let hX (c: color) : U64.t = colorHeader (ohdr wzX) c

/// Recolouring keeps the tag.
let colour_tag (h: U64.t) (c: color)
  : Lemma (getTag (colorHeader h c) == getTag h)
  = let w = U64.v h in
    colorHeader_spec h c;
    setColor_preserves_tag w (pack_color c);
    getTag_spec h;
    getTag_spec (colorHeader h c);
    mask_tag_value ();
    assert_norm (pow2 8 - 1 == 255);
    FStar.UInt.logand_mask #64 w 8;
    FStar.UInt.logand_mask #64 (set_color w (pack_color c)) 8

let hX_spec (c: color)
  : Lemma (U64.v (getWosize (hX c)) == wzX /\ getColor (hX c) == c /\ getTag (hX c) == 0UL)
  = ohdr_spec wzX;
    colorHeader_getColor (ohdr wzX) c;
    colorHeader_preserves_wosize (ohdr wzX) c;
    colour_tag (ohdr wzX) c

/// X, of colour `c`, its fields 0.
let hx_heap (g: heap{enough}) (c: color) : GTot heap =
  wr (zeros (h0 g) (page_base 0 + 8) wzX) (page_base 0) (hX c)

/// Page 0 is a run of one page, swept or not.
let run_entry (b: bool) : page_info = { free_entry with kind = LargeHead 1; swept = b }

let s1 (b: bool) : pstate =
  if n_pages > 0 then { s0 with pm = Seq.upd s0.pm 0 (run_entry b) } else s0

let oX : (x: obj_addr{enough ==> U64.v x == page_base 0 + 8}) =
  if n_pages >= 4 then begin
    page_base_aligned 0;
    page_base_mono 0 1;
    pages_end_bound ();
    f_address_spec (mk_hp_addr (page_base 0));
    f_address (mk_hp_addr (page_base 0))
  end
  else begin
    heap_room ();
    f_address (mk_hp_addr (U64.v zero_addr))
  end

let hx_read (g: heap{enough}) (c: color) (x: hp_addr)
  : Lemma (read_word (hx_heap g c) x ==
           (if U64.v x = page_base 0 then hX c
            else if page_base 0 < U64.v x && U64.v x < page_base 1 then 0UL
            else read_word (h0 g) x))
  = page_base_aligned 0;
    zeros_read (h0 g) (page_base 0 + 8) wzX x;
    wr_read (zeros (h0 g) (page_base 0 + 8) wzX) (page_base 0) (hX c) x

/// X's page is one block.
let x_block (g: heap{enough}) (c: color)
  : Lemma (let h = hx_heap g c in
           words_at h (page_base 0) == page_wsize /\ color_at h (page_base 0) == c /\
           R.new_block_ok h (page_base 0) /\
           page_base 0 + page_wsize * 8 == page_base 1 /\ page_base 1 <= heap_size /\
           steps_to h (page_base 0) (page_base 1) /\
           (forall (b: nat). steps_to h (page_base 0) b /\ b < page_base 1 ==> b == page_base 0))
  = let h = hx_heap g c in
    page_base_aligned 0;
    page_base_mono 0 1;
    page_base_mono 1 n_pages;
    FStar.Classical.forall_intro (hx_read g c);
    hX_spec c;
    infix_tag_val ();
    assert (hdr h (page_base 0) == hX c);
    two_blocks h (page_base 0) page_wsize 0

let x_replaces (g: heap{enough}) (c: color)
  : Lemma (R.replaces (h0 g) (hx_heap g c) (page_base 0) (page_base 1))
  = base_ok g;
    x_block g c;
    FStar.Classical.forall_intro (hx_read g c);
    page_base_mono 0 1;
    steps_to_refl (h0 g) (page_base 0);
    free_page_steps (h0 g) 0;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (one_block_pos (h0 g) (page_base 0)))

/// X is an object, of colour `c`, and the only one in page 0.
let x_object (g: heap{enough}) (c: color) (x: obj_addr)
  : Lemma (let h = hx_heap g c in
           Seq.mem oX (objects zero_addr h) /\ color_of_object oX h == c /\
           (Seq.mem x (objects zero_addr h) /\ page_base 0 <= hx x /\ hx x < page_base 1 ==> x == oX))
  = let h = hx_heap g c in
    x_replaces g c;
    x_block g c;
    pages_end_bound ();
    page_base_mono 1 n_pages;
    R.replaces_frame_prefix (h0 g) h (page_base 0) (page_base 1);
    steps_to_refl h (page_base 0);
    R.replace_obj_in h (page_base 0) (page_base 1) oX;
    R.hdr_obj h oX;
    if page_base 0 <= hx x && hx x < page_base 1 then
      R.replace_obj_in h (page_base 0) (page_base 1) x

let s1_map (g: heap{enough}) (b: bool)
  : Lemma (ensures map_ok (s1 b).pm /\ frontier (s1 b).pm 1)
  = let pm = s0.pm in
    let pm' = (s1 b).pm in
    base_ok g;
    St.pages_ok_elim (h0 g) s0;
    let aux (k: nat{k < n_pages}) : Lemma (run_ok pm' k /\ cont_ok pm' k /\ free_ok pm' k)
      = assert (run_ok pm k /\ cont_ok pm k /\ free_ok pm k);
        assert (reserved pm k <==> 1 <= k)
    in
    FStar.Classical.forall_intro aux

let s1_large (g: heap{enough}) (c: color{c <> Blue}) (b: bool)
  : Lemma (large_ok (hx_heap g c) (s1 b))
  = let h = hx_heap g c in
    let st = s1 b in
    base_ok g;
    St.pages_ok_elim (h0 g) s0;
    large_ok_lview (h0 g) s0;
    let cs = walk (h0 g) (large_head s0) heap_words in
    assert (forall (k: nat{k < n_pages}). (entry s0.pm k).kind == Free);
    assert (forall (a: nat). ~(in_swept_run s0.pm a));
    (match cs with | [] -> () | y :: _ -> assert_norm (L.mem y cs));
    assert (cs == []);
    let none (y: obj_addr)
      : Lemma (~(Seq.mem y (objects zero_addr h) /\ is_blue y h /\ large_listable h st.pm y))
      = hd_address_spec y;
        x_object g c y;
        is_blue_iff y h;
        assert (forall (k: nat{k < n_pages}). LargeHead? (entry st.pm k).kind ==> k == 0)
    in
    FStar.Classical.forall_intro none;
    assert_norm (cells (h0 g) (large_head s0) [] == cells h (large_head st) []);
    lview_large_ok h st []

/// X's page has its shape, and if it is swept, X is white.
let x_page (g: heap{enough}) (c: color{c <> Blue}) (b: bool)
  : Lemma (requires b ==> c == White)
          (ensures page_local (hx_heap g c) (s1 b).pm 0)
  = let h = hx_heap g c in
    let pm = (s1 b).pm in
    x_block g c;
    assert (entry pm 0 == run_entry b);
    assert (page_shape h pm 0);
    let block (a: nat)
      : Lemma (run_block h 0 1 a ==> a == page_base 0 /\ color_at h a == c)
      = ()
    in
    FStar.Classical.forall_intro block;
    assert (run_swept_ok h pm 0)

let s1_clauses (g: heap{enough}) (c: color{c <> Blue}) (b: bool)
  : Lemma (requires b ==> c == White)
          (ensures clauses (hx_heap g c) (s1 b) /\ frontier (s1 b).pm 1)
  = let h = hx_heap g c in
    let st = s1 b in
    base_ok g;
    St.pages_ok_elim (h0 g) s0;
    s1_map g b;
    x_replaces g c;
    St.others_local (h0 g) h s0.pm st.pm 0 1;
    x_page g c b;
    page_base_mono 1 n_pages;
    St.tail_kept (h0 g) h 1;
    avail_frame s0 st;
    s1_large g c b

let x_wf (g: heap{enough}) (c: color)
  : Lemma (well_formed_heap (hx_heap g c) /\ Wf.no_pointer_to_blue (hx_heap g c))
  = base_ok g;
    St.pages_ok_elim (h0 g) s0;
    x_replaces g c;
    R.replace_ok (h0 g) (hx_heap g c) (page_base 0) (page_base 1)

/// ---------------------------------------------------------------------------
/// It satisfies each phase's invariant
/// ---------------------------------------------------------------------------

let idle_state (g: heap{enough})
  : Lemma (MA.inv_sw I.Idle (hx_heap g White) (s1 true))
  = s1_clauses g White true;
    x_wf g White;
    St.pages_ok_intro (hx_heap g White) (s1 true)

/// Whitening X gives the idle state.
let x_whiten (g: heap{enough})
  : Lemma (whiten (hx_heap g Black) [oX] == hx_heap g White)
  = let l = whiten (hx_heap g Black) [oX] in
    let r = hx_heap g White in
    paint_one (hx_heap g Black) oX White;
    page_base_aligned 0;
    page_base_mono 0 1;
    let aux (b: nat) : Lemma (b < heap_size /\ b % 8 == 0 ==>
                              read_word l (U64.uint_to_t b) == read_word r (U64.uint_to_t b))
      = if b < heap_size && b % 8 = 0 then begin
          let ba : hp_addr = U64.uint_to_t b in
          hx_read g Black ba;
          hx_read g White ba;
          hx_read g Black (mk_hp_addr (page_base 0));
          wr_read (hx_heap g Black) (hx oX) (colorHeader (hdr (hx_heap g Black) (hx oX)) White) ba;
          colorHeader_twice (ohdr wzX) Black White
        end
    in
    FStar.Classical.forall_intro aux;
    HE.heap_read_word_ext l r

#push-options "--fuel 2"
let one_live (h: heap) (x: obj_addr)
  : Lemma (requires Seq.mem x (objects zero_addr h) /\ ~(is_blue x h)) (ensures live_list h [x])
  = ()
#pop-options

let marking_state (g: heap{enough})
  : Lemma (MA.inv_sw I.Marking (hx_heap g Black) (s1 true))
  = let h = hx_heap g Black in
    idle_state g;
    x_whiten g;
    x_wf g Black;
    x_object g Black oX;
    is_blue_iff oX h;
    one_live h oX

let sweeping_state (g: heap{enough})
  : Lemma (MA.inv_sw I.Sweeping (hx_heap g Black) (s1 false))
  = let h = hx_heap g Black in
    let pm = (s1 false).pm in
    s1_clauses g Black false;
    x_block g Black;
    x_wf g Black;
    let use (x: obj_addr) : Lemma (in_use (MS.free_sw pm) h x == in_use free_stw h x)
      = x_object g Black x;
        is_white_iff x h;
        if MS.unswept_at pm x then begin
          reveal_opaque (`%G.uw) G.uw;
          page_of_spec (hx x);
          assert (page_of (hx x) == 0)
        end
    in
    FStar.Classical.forall_intro use;
    SPI.well_formed_heap_with_congr free_stw (MS.free_sw pm) h;
    assert (MS.no_grey_unswept h pm);
    MS.pages_ok_sw_intro h (s1 false)

/// The witness state of each phase.
let wh (ph: I.phase) (g: heap{enough}) : GTot heap =
  match ph with
  | I.Idle -> hx_heap g White
  | _ -> hx_heap g Black

let ws (ph: I.phase) : pstate = s1 (not (I.Sweeping? ph))

/// **It exists in every phase**: X is an object in use, its page is a run,
/// unswept in the middle of a sweep, and pages 1 to the last are the reserve.
let state_ok (ph: I.phase) (g: heap{enough})
  : Lemma (MA.inv_sw ph (wh ph g) (ws ph) /\ frontier (ws ph).pm 1 /\
           Seq.mem oX (objects zero_addr (wh ph g)) /\ ~(is_blue oX (wh ph g)) /\
           color_of_object oX (wh ph g) == (if I.Idle? ph then White else Black) /\
           (entry (ws ph).pm 0).kind == LargeHead 1 /\
           (entry (ws ph).pm 0).swept == not (I.Sweeping? ph) /\
           reserve_shape (wh ph g) 1)
  = (match ph with
     | I.Idle -> idle_state g; x_object g White oX
     | I.Marking -> marking_state g; x_object g Black oX
     | I.Sweeping -> sweeping_state g; x_object g Black oX);
    is_blue_iff oX (wh ph g);
    s1_map g (not (I.Sweeping? ph));
    phase_ctx ph (wh ph g) (ws ph) 1

/// X is where it was, with the same header.
let x_kept (g g': heap) : prop =
  Seq.mem oX (objects zero_addr g') /\ read_word g' (hd_address oX) == read_word g (hd_address oX)

/// ---------------------------------------------------------------------------
/// 1. One page
/// ---------------------------------------------------------------------------

let one (ph: I.phase) (g: heap{enough}) : GTot (heap & pstate) = carve (wh ph g) (ws ph) 1

/// **Page 1 is carved**: it was in the reserve, and is now a free page with its
/// own header; the reserve starts at page 2, under a header of its own.
let one_page (ph: I.phase) (g: heap{enough})
  : Lemma (let (g', st') = one ph g in
           reserved (ws ph).pm 1 /\
           MA.inv_sw ph g' st' /\ carved (wh ph g) g' (ws ph) st' 1 2 /\
           entry st'.pm 1 == free_entry /\ free_page_shape g' 1 /\
           frontier st'.pm 2 /\ reserve_shape g' 2 /\ x_kept (wh ph g) g')
  = state_ok ph g;
    carve_phase ph (wh ph g) (ws ph) 1;
    phase_ctx ph (fst (one ph g)) (snd (one ph g)) 2

/// ---------------------------------------------------------------------------
/// 2. A run across the frontier
/// ---------------------------------------------------------------------------

let across (ph: I.phase) (g: heap{enough}) : GTot (heap & pstate) =
  let (g1, st1) = one ph g in carve_to g1 st1 2 3

/// **A run of two pages across the frontier**: page 1 is free and below it,
/// page 2 is its first page.  After carving to page 3 both are ordinary free
/// pages in a row, each with its own header, and page 3 starts the reserve.
let run_across (ph: I.phase) (g: heap{enough})
  : Lemma (let (g1, st1) = one ph g in
           let (g', st') = across ph g in
           free_run st1.pm 1 2 /\ not (reserved st1.pm 1) /\ reserved st1.pm 2 /\
           MA.inv_sw ph g' st' /\ carved g1 g' st1 st' 2 3 /\
           free_run st'.pm 1 2 /\ not (reserved st'.pm 1) /\ not (reserved st'.pm 2) /\
           free_page_shape g' 1 /\ free_page_shape g' 2 /\
           frontier st'.pm 3 /\ reserve_shape g' 3 /\ x_kept g1 g')
  = let (g1, st1) = one ph g in
    let (g', st') = across ph g in
    state_ok ph g;
    one_page ph g;
    color_of_header_eq oX (wh ph g) g1;
    is_blue_iff oX (wh ph g);
    is_blue_iff oX g1;
    carve_to_phase ph g1 st1 2 3;
    carve_to_below g1 st1 2 3;
    page_base_mono 1 2;
    kept_hdr g1 g' 0 (page_base 2) (page_base 1);
    phase_ctx ph g' st' 3

/// ---------------------------------------------------------------------------
/// 3. The last page of the reserve
/// ---------------------------------------------------------------------------

let but_last (ph: I.phase) (g: heap{enough}) : GTot (heap & pstate) =
  carve_to (wh ph g) (ws ph) 1 (n_pages - 1)

let last (ph: I.phase) (g: heap{enough}) : GTot (heap & pstate) =
  let (g1, st1) = but_last ph g in carve g1 st1 (n_pages - 1)

/// **The last reserve page is carved**: nothing is left in the reserve, and
/// only that page's header is written.
let last_page (ph: I.phase) (g: heap{enough})
  : Lemma (let (g1, st1) = but_last ph g in
           let (g', st') = last ph g in
           MA.inv_sw ph g1 st1 /\ frontier st1.pm (n_pages - 1) /\ reserved st1.pm (n_pages - 1) /\
           MA.inv_sw ph g' st' /\ carved g1 g' st1 st' (n_pages - 1) n_pages /\
           (forall (k: nat{k < n_pages}). not (reserved st'.pm k)) /\
           free_page_shape g' (n_pages - 1) /\
           (forall (x: hp_addr). U64.v x <> page_base (n_pages - 1) ==> read_word g' x == read_word g1 x) /\
           x_kept (wh ph g) g1 /\ x_kept g1 g')
  = let (g1, st1) = but_last ph g in
    state_ok ph g;
    carve_to_phase ph (wh ph g) (ws ph) 1 (n_pages - 1);
    color_of_header_eq oX (wh ph g) g1;
    is_blue_iff oX (wh ph g);
    is_blue_iff oX g1;
    carve_phase ph g1 st1 (n_pages - 1);
    FStar.Classical.forall_intro (carve_read g1 (n_pages - 1))
