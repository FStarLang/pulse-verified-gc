/// ---------------------------------------------------------------------------
/// GC.Spec.Pages.Init - vacuity: `pages_ok` holds of an empty heap
/// ---------------------------------------------------------------------------
///
/// The heap the runtime starts with: every page in the reserve, which is one
/// blue block over all the pages, the heap's tail one blue block, every list
/// empty.  Only the two headers are written (`init_untouched`), so a page
/// costs no memory before its first use.  `init_pages_ok` shows that this heap
/// satisfies `pages_ok`, for every heap size and both page sizes, so the
/// invariant is not vacuous; `init_reserve_witness` shows that the reserve is
/// really there when the heap has two pages.

module GC.Spec.Pages.Init

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Spec.Pages.Wf
module Wf = GC.Spec.Pages.Wf
open GC.Lib.Header
open GC.Spec.Pages.Params
open GC.Spec.Pages.Layout
open GC.Spec.Pages.Map
open GC.Spec.Pages.Walk
open GC.Spec.Pages.Shape
open GC.Spec.Pages.Inv
open GC.Spec.Pages.Blocks

module U64 = FStar.UInt64
module Seq = FStar.Seq
module L = FStar.List.Tot
module FLs = GC.Spec.FreeLists
module FL = GC.Spec.FreeList
module AL = GC.Spec.Allocator.Lemmas
module Chain = GC.Spec.Allocator.Lemmas.Chain
module Mark = GC.Spec.Mark

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// The header of a blue block of `w` words.
let blue_hdr (w: pos{w < pow2 20}) : U64.t =
  FStar.Math.Lemmas.pow2_lt_compat 54 20;
  FStar.Math.Lemmas.pow2_lt_compat 64 20;
  makeHeader (U64.uint_to_t (w - 1)) Blue 0UL

let blue_hdr_spec (w: pos{w < pow2 20})
  : Lemma (U64.v (getWosize (blue_hdr w)) + 1 == w /\ getColor (blue_hdr w) == Blue)
  = FStar.Math.Lemmas.pow2_lt_compat 54 20;
    FStar.Math.Lemmas.pow2_lt_compat 64 20;
    makeHeader_getWosize (U64.uint_to_t (w - 1)) Blue 0UL;
    makeHeader_getColor (U64.uint_to_t (w - 1)) Blue 0UL

/// The header of a free page, and of the heap's tail block.
let page_hdr : U64.t = cls_bounds 0; blue_hdr page_wsize

let page_addr (j: nat{j < n_pages}) : a: hp_addr{U64.v a == page_base j} =
  page_base_mono j (j + 1);
  page_base_aligned j;
  mk_hp_addr (page_base j)

/// ---------------------------------------------------------------------------
/// The heap
/// ---------------------------------------------------------------------------

/// The words of all the pages: one block's worth, as `heap_size < pow2 57`.
let reserve_w : nat = n_pages * page_wsize

let reserve_w_bound () : Lemma (reserve_w <= pow2 54)
  = pages_end_bound ();
    FStar.Math.Lemmas.paren_mul_right n_pages page_wsize 8;
    assert_norm (pow2 57 == 8 * pow2 54)

/// The header of the reserve at start-up.
let reserve_hdr : U64.t = reserve_w_bound (); if reserve_w > 0 then bhdr reserve_w else 0UL

/// The reserve's header, at page 0.
let put_reserve (g: heap) : GTot heap =
  if n_pages > 0 then write_word g (page_addr 0) reserve_hdr else g

let tail_w : nat = (heap_size - pages_end) / 8

let tail_hdr : U64.t = if tail_w < pow2 20 && tail_w > 0 then blue_hdr tail_w else 0UL

let tail_addr () : Pure hp_addr (requires heap_size - pages_end >= 16)
                                (ensures fun a -> U64.v a == pages_end) =
  pages_end_bound ();
  page_base_aligned n_pages;
  mk_hp_addr pages_end

let init_heap (g: heap) : GTot heap =
  let g1 = put_reserve g in
  if heap_size - pages_end >= 16 then begin
    pages_end_bound ();
    cls_bounds 0;
    write_word g1 (tail_addr ()) tail_hdr
  end
  else g1

let init_state : pstate = {
  pm = all_reserve;
  avail = Seq.create n_cls 0UL;
  atail = Seq.create n_cls 0UL;
  large = FLs.fls_empty;
}

/// ---------------------------------------------------------------------------
/// Reading it back
/// ---------------------------------------------------------------------------

let init_reserve (g: heap)
  : Lemma (requires n_pages > 0)
          (ensures read_word (init_heap g) (page_addr 0) == reserve_hdr)
  = read_write_same g (page_addr 0) reserve_hdr;
    if heap_size - pages_end >= 16 then begin
      page_base_mono 0 n_pages;
      read_write_different (put_reserve g) (tail_addr ()) (page_addr 0) tail_hdr
    end

let init_tail (g: heap)
  : Lemma (requires heap_size - pages_end >= 16)
          (ensures read_word (init_heap g) (tail_addr ()) == tail_hdr)
  = read_write_same (put_reserve g) (tail_addr ()) tail_hdr

/// **Start-up writes two words**: every other word is as it was.
let init_untouched (g: heap) (a: hp_addr)
  : Lemma (requires U64.v a <> page_base 0 /\ U64.v a <> pages_end)
          (ensures read_word (init_heap g) a == read_word g a)
  = if n_pages > 0 then read_write_different g (page_addr 0) a reserve_hdr;
    if heap_size - pages_end >= 16 then
      read_write_different (put_reserve g) (tail_addr ()) a tail_hdr

/// ---------------------------------------------------------------------------
/// Its shape
/// ---------------------------------------------------------------------------

let init_reserve_shape (g: heap)
  : Lemma (requires n_pages > 0) (ensures reserve_shape (init_heap g) 0)
  = init_reserve g;
    reserve_w_bound ();
    bhdr_spec reserve_w;
    page_base_mono 0 1;
    page_base_aligned 0;
    assert (mk_hp_addr (page_base 0) == page_addr 0)

let tail_bound () : Lemma (heap_size - pages_end >= 16 ==> tail_w * 8 == heap_size - pages_end /\ tail_w < pow2 20)
  = pages_end_bound ();
    cls_bounds 0;
    page_wsize_small ();
    page_base_aligned n_pages;
    assert (heap_size % 8 == 0);
    FStar.Math.Lemmas.lemma_mod_sub_distr heap_size pages_end 8;
    FStar.Math.Lemmas.lemma_div_exact (heap_size - pages_end) 8

let init_tail_shape (g: heap)
  : Lemma (tail_shape (init_heap g))
  = if heap_size - pages_end >= 16 then begin
      tail_bound ();
      init_tail g;
      blue_hdr_spec tail_w;
      pages_end_bound ();
      page_base_aligned n_pages;
      assert (mk_hp_addr pages_end == tail_addr ())
    end

let init_shape_ok (g: heap)
  : Lemma (shape_ok (init_heap g) all_reserve)
  = all_reserve_ok ();
    init_tail_shape g;
    if n_pages > 0 then init_reserve_shape g;
    let aux (i: nat{i < n_pages}) : Lemma (page_shape (init_heap g) all_reserve i)
      = assert (reserved all_reserve i);
        if i > 0 then assert (reserved all_reserve (i - 1))
    in
    FStar.Classical.forall_intro aux

/// ---------------------------------------------------------------------------
/// Every object of it is blue
/// ---------------------------------------------------------------------------

/// The walk over the empty heap lands only on the reserve, on the heap's tail,
/// or so close to the end of the heap that no header fits.
let init_steps_tail (g: heap) (a: nat)
  : Lemma (requires steps_to (init_heap g) pages_end a)
          (ensures a == pages_end \/ a + 8 >= heap_size)
  = let g' = init_heap g in
    steps_to_le g' pages_end a;
    pages_end_bound ();
    page_base_aligned n_pages;
    if a = pages_end then ()
    else begin
      let s = mk_hp_addr pages_end in
      steps_to_next g' s a;
      tail_bound ();
      init_tail g;
      blue_hdr_spec tail_w;
      assert (s == tail_addr ());
      steps_to_le g' heap_size a
    end

let init_steps (g: heap) (a: nat)
  : Lemma (requires steps_to (init_heap g) (page_base 0) a)
          (ensures (n_pages > 0 /\ a == page_base 0) \/ a == pages_end \/ a + 8 >= heap_size)
  = let g' = init_heap g in
    if n_pages = 0 then init_steps_tail g a
    else begin
      steps_to_le g' (page_base 0) a;
      if a = page_base 0 then ()
      else begin
        page_base_aligned 0;
        page_base_mono 0 n_pages;
        let s = mk_hp_addr (page_base 0) in
        steps_to_next g' s a;
        init_reserve g;
        reserve_w_bound ();
        bhdr_spec reserve_w;
        assert (s == page_addr 0);
        FStar.Math.Lemmas.paren_mul_right n_pages page_wsize 8;
        init_steps_tail g a
      end
    end

let init_all_blue (g: heap) (x: obj_addr)
  : Lemma (requires Seq.mem x (objects zero_addr (init_heap g)))
          (ensures is_blue x (init_heap g))
  = let g' = init_heap g in
    objects_steps_to g' zero_addr x;
    hd_address_spec x;
    steps_to_refl g' (U64.v zero_addr);
    init_steps g (U64.v (hd_address x));
    is_blue_iff x g';
    color_of_object_spec x g';
    pages_end_bound ();
    if n_pages > 0 && U64.v (hd_address x) = page_base 0 then begin
      init_reserve g;
      assert (hd_address x == page_addr 0);
      reserve_w_bound ();
      bhdr_spec reserve_w
    end else begin
      (* the tail block: it has room for a header, so it was written *)
      tail_bound ();
      init_tail g;
      assert (hd_address x == tail_addr ());
      blue_hdr_spec tail_w
    end

/// ---------------------------------------------------------------------------
/// The invariant
/// ---------------------------------------------------------------------------

#push-options "--fuel 1"
let init_large_ok (g: heap)
  : Lemma (large_ok (init_heap g) init_state)
  = let g' = init_heap g in
    let fls = FLs.fls_empty in
    let null (i: nat) (y: U64.t)
      : Lemma (FLs.fls_head fls i == 0UL /\ AL.chain_avoids g' 0UL y heap_words = true)
      = Chain.chain_avoids_null g' y heap_words
    in
    FStar.Classical.forall_intro_2 null;
    AL.fl_valid_null g' heap_words;
    FLs.fls_valid_intro g' fls;
    AL.fl_chain_terminates_terminal g' 0UL heap_words;
    FLs.fls_terminates_intro g' fls;
    let sound (i: nat) (y: U64.t) : Lemma (~(FL.reachable_on_fl g' (FLs.fls_head fls i) y))
      = introduce forall (n: nat). ~(FL.on_fl g' 0UL y n) with (if n = 0 then () else ())
    in
    FStar.Classical.forall_intro_2 sound;
    FStar.Classical.forall_intro (FLs.fls_avoids_iff g' fls)
#pop-options

#push-options "--fuel 1"
let init_avail_ok () : Lemma (avail_ok init_state)
  = let aux (c: nat{c < n_cls})
      : Lemma (exists (ps: list nat).
                 page_chain all_reserve (Seq.index init_state.avail c) ps /\ L.noRepeats ps /\
                 (forall (p: nat{p < n_pages}). L.mem p ps <==> has_free_slot all_reserve c p) /\
                 Seq.index init_state.atail c == chain_tail ps)
      = assert (page_chain all_reserve (Seq.index init_state.avail c) []);
        assert (L.noRepeats #nat [])
    in
    FStar.Classical.forall_intro aux
#pop-options

let init_page_clauses (g: heap) (i: nat{i < n_pages})
  : Lemma (pool_list_ok (init_heap g) all_reserve i /\ pool_white (init_heap g) all_reserve i /\
           run_swept_ok (init_heap g) all_reserve i)
  = assert (entry all_reserve i == reserve_entry)

let init_no_pointer_to_blue (g: heap)
  : Lemma (Wf.no_pointer_to_blue (init_heap g))
  = FStar.Classical.forall_intro (FStar.Classical.move_requires (init_all_blue g))

/// **Vacuity.**  The empty heap of pages satisfies the invariant.
let init_pages_ok (g: heap)
  : Lemma (pages_ok (init_heap g) init_state)
  = reveal_opaque (`%pages_ok) pages_ok;
    init_shape_ok g;
    init_large_ok g;
    init_avail_ok ();
    init_no_pointer_to_blue g;
    FStar.Classical.forall_intro (init_page_clauses g)

/// **The reserve is really there.**  With at least two pages, the start-up
/// state has a page that is in the reserve and has no header of its own: page
/// 1's first word is whatever it was before.  One blue object covers all the
/// pages.
let init_reserve_witness (g: heap)
  : Lemma (requires n_pages >= 2)
          (ensures (let g' = init_heap g in
                    let pm = init_state.pm in
                    pages_ok g' init_state /\
                    reserved pm 0 /\ walk_page pm 0 /\ span pm 0 == n_pages /\
                    reserved pm 1 /\ not (walk_page pm 1) /\
                    words_at g' (page_base 0) == n_pages * page_wsize /\
                    Seq.mem (f_address (page_addr 0)) (objects zero_addr g') /\
                    is_blue (f_address (page_addr 0)) g' /\
                    read_word g' (page_addr 1) == read_word g (page_addr 1)))
  = let g' = init_heap g in
    init_pages_ok g;
    init_shape_ok g;
    init_reserve_shape g;
    heap_tiled g' init_state.pm;
    page_base_mono 0 1;
    page_base_mono 1 2;
    page_base_mono 2 n_pages;
    pages_end_bound ();
    assert (mk_hp_addr (page_base 0) == page_addr 0);
    init_all_blue g (f_address (page_addr 0));
    init_untouched g (page_addr 1)
