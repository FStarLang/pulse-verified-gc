/// ---------------------------------------------------------------------------
/// GC.Spec.Pages.Carve - taking pages out of the reserve
/// ---------------------------------------------------------------------------
///
/// The pages never used so far are the reserve: a suffix of the pages, under
/// one blue block (`GC.Spec.Pages.Map`, `GC.Spec.Pages.Shape`).  Its first page
/// is the frontier.  Before the allocator uses a reserve page it carves it:
///   - a free page's header is written at the page's start;
///   - if pages are left, a header for the smaller reserve is written at the
///     next page's start;
///   - the page's entry becomes an ordinary free page's.
///
/// `carve` does this for the frontier page, `carve_to` for every page from the
/// frontier up to a given one.  `carve_ok` shows that carving keeps the
/// invariant's clauses, and `carved` says what else it keeps: every object that
/// is not free, every unswept page, and every word but the headers it writes
/// (`carve_to_touches`), so a page costs memory only when it is needed.
///
/// This module is below the allocator, which will use it.  The invariants of
/// the marking and sweeping phases are defined above the allocator, so their
/// proofs are in `GC.Spec.Pages.CarvePhases`.

module GC.Spec.Pages.Carve

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
module Wf = GC.Spec.Pages.Wf
open GC.Lib.Header
open GC.Spec.Pages.Params
open GC.Spec.Pages.Layout
open GC.Spec.Pages.Map
open GC.Spec.Pages.Walk
open GC.Spec.Pages.Shape
open GC.Spec.Pages.Inv
open GC.Spec.Pages.Frame
open GC.Spec.Pages.Replace
open GC.Spec.Pages.Cells
open GC.Spec.Pages.Blocks
open GC.Spec.Pages.Theorems
open GC.Spec.Pages.Step

module U64 = FStar.UInt64
module Seq = FStar.Seq
module L = FStar.List.Tot

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The frontier
/// ---------------------------------------------------------------------------

/// Page `i` is the frontier: the reserve is exactly the pages from `i` on.
/// `n_pages` when nothing is left.
let frontier (pm: page_map) (i: nat) : prop =
  i <= n_pages /\ (forall (k: nat{k < n_pages}). reserved pm k <==> i <= k)

/// The first reserve page at or after `i`.
let rec find_frontier (pm: page_map) (i: nat{i <= n_pages})
  : Tot (j: nat{i <= j /\ j <= n_pages}) (decreases (n_pages - i))
  = if i = n_pages || reserved pm i then i else find_frontier pm (i + 1)

#push-options "--fuel 1"
let rec find_frontier_spec (pm: page_map) (i: nat{i <= n_pages})
  : Lemma (requires map_ok pm /\ (forall (k: nat{k < n_pages}). k < i ==> not (reserved pm k)))
          (ensures frontier pm (find_frontier pm i))
          (decreases (n_pages - i))
  = if i = n_pages then ()
    else if reserved pm i then assert (free_ok pm i)
    else find_frontier_spec pm (i + 1)
#pop-options

/// Every map has one.
let frontier_exists (pm: page_map)
  : Lemma (requires map_ok pm) (ensures frontier pm (find_frontier pm 0))
  = find_frontier_spec pm 0

/// The frontier page starts the reserve.
let frontier_first (pm: page_map) (i: nat{i < n_pages})
  : Lemma (requires frontier pm i)
          (ensures reserved pm i /\ not (reserve_cont pm i) /\ walk_page pm i)
  = if i > 0 then assert (not (reserved pm (i - 1)))

/// Page `i` starts a unit of the walk that holds page `j`.
let unit_holds (pm: page_map) (i: nat{i < n_pages}) (j: nat) : prop =
  walk_page pm i /\ i <= j /\ j < i + span pm i /\ i + span pm i <= n_pages

/// **Every page lies in a unit**: its own, its run's, or the reserve.
let page_unit (pm: page_map) (j: nat{j < n_pages})
  : Lemma (requires map_ok pm) (ensures exists (i: nat{i < n_pages}). unit_holds pm i j)
  = assert (run_ok pm j /\ cont_ok pm j);
    if walk_page pm j then assert (unit_holds pm j j)
    else if (entry pm j).kind = LargeCont then
      eliminate exists (u: nat{u < n_pages}). u < j /\ in_run pm u j
      with begin
        assert (run_ok pm u);
        assert (unit_holds pm u j)
      end
    else begin
      frontier_exists pm;
      let f = find_frontier pm 0 in
      frontier_first pm f;
      assert (unit_holds pm f j)
    end

/// The byte offsets of the unit's pages.
let unit_bytes (pm: page_map) (i: nat{i < n_pages}) (j: nat{j < n_pages})
  : Lemma (requires unit_holds pm i j)
          (ensures page_base i <= page_base j /\ page_base (j + 1) <= page_base (i + span pm i))
  = FStar.Math.Lemmas.lemma_mult_le_right page_bytes i j;
    FStar.Math.Lemmas.lemma_mult_le_right page_bytes (j + 1) (i + span pm i)

/// ---------------------------------------------------------------------------
/// Carving one page
/// ---------------------------------------------------------------------------

/// The words of pages `i` to the last.
let rest_w (i: nat{i <= n_pages}) : nat = (n_pages - i) * page_wsize

let rest_w_bound (i: nat{i <= n_pages})
  : Lemma (rest_w i <= pow2 54 /\ (i < n_pages ==> rest_w i > 0) /\ page_wsize <= pow2 54 /\
           page_base i + rest_w i * 8 == pages_end)
  = pages_end_bound ();
    page_wsize_small ();
    FStar.Math.Lemmas.pow2_lt_compat 54 20;
    FStar.Math.Lemmas.paren_mul_right (n_pages - i) page_wsize 8;
    FStar.Math.Lemmas.distributivity_sub_left n_pages i page_bytes;
    assert_norm (pow2 57 == 8 * pow2 54)

/// The header of the reserve when it starts at page `i`.
let rest_hdr (i: nat{i < n_pages}) : U64.t = rest_w_bound i; bhdr (rest_w i)

/// The header of a free page.
let one_hdr : U64.t = rest_w_bound 0; bhdr page_wsize

/// The rest of the reserve gets its header first, then the page.
let carve_heap (g: heap) (i: nat{i < n_pages}) : GTot heap =
  let g1 = if i + 1 < n_pages then wr g (page_base (i + 1)) (rest_hdr (i + 1)) else g in
  wr g1 (page_base i) one_hdr

let carve_st (st: pstate) (i: nat{i < n_pages}) : pstate =
  { st with pm = Seq.upd st.pm i free_entry }

let carve (g: heap) (st: pstate) (i: nat{i < n_pages}) : GTot (heap & pstate) =
  (carve_heap g i, carve_st st i)

let carve_read (g: heap) (i: nat{i < n_pages}) (x: hp_addr)
  : Lemma (read_word (carve_heap g i) x ==
           (if U64.v x = page_base i then one_hdr
            else if i + 1 < n_pages && U64.v x = page_base (i + 1) then rest_hdr (i + 1)
            else read_word g x))
  = let g1 = if i + 1 < n_pages then wr g (page_base (i + 1)) (rest_hdr (i + 1)) else g in
    wr_read g1 (page_base i) one_hdr x;
    if i + 1 < n_pages then wr_read g (page_base (i + 1)) (rest_hdr (i + 1)) x

/// The two headers, as blocks.
let carve_blocks (g: heap) (i: nat{i < n_pages})
  : Lemma (let g' = carve_heap g i in
           free_page_shape g' i /\ new_block_ok g' (page_base i) /\
           (i + 1 < n_pages ==> reserve_shape g' (i + 1) /\ new_block_ok g' (page_base (i + 1))))
  = let g' = carve_heap g i in
    rest_w_bound (i + 1);
    page_base_mono i (i + 1);
    page_base_aligned i;
    carve_read g i (mk_hp_addr (page_base i));
    blue_block_ok g' (page_base i) page_wsize;
    if i + 1 < n_pages then begin
      page_base_mono (i + 1) n_pages;
      page_base_aligned (i + 1);
      carve_read g i (mk_hp_addr (page_base (i + 1)));
      blue_block_ok g' (page_base (i + 1)) (rest_w (i + 1))
    end

/// The walk reaches the reserve's block, at page `i`.  This is all that the
/// heap-level facts need, so they serve every phase, whatever the colours of
/// the objects in use.
let reserve_at (g: heap) (i: nat{i < n_pages}) : prop =
  steps_to g z (page_base i) /\ reserve_shape g i

let reserve_at_frontier (g: heap) (pm: page_map) (i: nat{i < n_pages})
  : Lemma (requires shape_ok g pm /\ frontier pm i) (ensures reserve_at g i)
  = frontier_first pm i;
    assert (page_shape g pm i);
    walk_pages_reached g pm i

/// **Carving rewrites the reserve only**, one blue block, as one or two blue
/// blocks.
let carve_replaces (g: heap) (i: nat{i < n_pages})
  : Lemma (requires reserve_at g i)
          (ensures replaces g (carve_heap g i) (page_base i) pages_end /\
                   (forall (b: nat). steps_to (carve_heap g i) (page_base i) b /\ b < pages_end ==>
                      color_at (carve_heap g i) b == Blue))
  = let g' = carve_heap g i in
    let a = page_base i in
    reserve_steps g i;
    rest_w_bound i;
    rest_w_bound (i + 1);
    page_base_aligned i;
    page_base_mono i (i + 1);
    page_base_mono (i + 1) n_pages;
    pages_end_bound ();
    FStar.Math.Lemmas.distributivity_add_left i 1 page_bytes;
    carve_blocks g i;
    two_blocks g' a page_wsize (rest_w (i + 1));
    FStar.Classical.forall_intro (carve_read g i);
    FStar.Classical.forall_intro (FStar.Classical.move_requires (one_block_pos g a))

/// ---------------------------------------------------------------------------
/// The clauses of the invariant
/// ---------------------------------------------------------------------------

/// `pages_ok` but for `no_pointer_to_blue`: what the invariants of the three
/// phases share (`GC.Spec.Pages.Scrub.core`, defined above this module).
let clauses (g: heap) (st: pstate) : prop =
  map_ok st.pm /\ (forall (i: nat{i < n_pages}). page_local g st.pm i) /\ tail_shape g /\
  avail_ok st /\ large_ok g st

let clauses_shape (g: heap) (st: pstate)
  : Lemma (requires clauses g st) (ensures shape_ok g st.pm)
  = let one (i: nat{i < n_pages}) : Lemma (page_shape g st.pm i) = assert (page_local g st.pm i) in
    FStar.Classical.forall_intro one

let carve_map_ok (pm: page_map) (i: nat{i < n_pages})
  : Lemma (requires map_ok pm /\ frontier pm i)
          (ensures (let pm' = Seq.upd pm i free_entry in map_ok pm' /\ frontier pm' (i + 1)))
  = let pm' = Seq.upd pm i free_entry in
    assert (reserved pm i);
    assert (free_ok pm i);
    let same (k: nat{k < n_pages})
      : Lemma ((entry pm' k).kind == (entry pm k).kind /\ (entry pm' k).swept == (entry pm k).swept /\
               (reserved pm' k <==> i + 1 <= k))
      = ()
    in
    FStar.Classical.forall_intro same;
    let aux (k: nat{k < n_pages}) : Lemma (run_ok pm' k /\ cont_ok pm' k /\ free_ok pm' k)
      = assert (run_ok pm k /\ cont_ok pm k /\ free_ok pm k)
    in
    FStar.Classical.forall_intro aux

/// Pages below the frontier are not touched.
let carve_below (g: heap) (pm: page_map) (i: nat{i < n_pages}) (k: nat{k < i})
  : Lemma (requires shape_ok g pm /\ frontier pm i /\ page_local g pm k)
          (ensures page_local (carve_heap g i) (Seq.upd pm i free_entry) k)
  = reserve_at_frontier g pm i;
    carve_replaces g i;
    frontier_first pm i;
    span_apart pm i n_pages k;
    page_base_mono k n_pages;
    if page_base k >= page_base n_pages then page_base_mono k i;
    page_local_frame g (carve_heap g i) pm (Seq.upd pm i free_entry) k

let carve_local (g: heap) (st: pstate) (i: nat{i < n_pages}) (k: nat{k < n_pages})
  : Lemma (requires clauses g st /\ frontier st.pm i)
          (ensures page_local (carve_heap g i) (carve_st st i).pm k)
  = let pm' = (carve_st st i).pm in
    clauses_shape g st;
    carve_map_ok st.pm i;
    carve_blocks g i;
    if k < i then carve_below g st.pm i k
    else if k = i then assert (entry pm' k == free_entry)
    else begin
      assert (reserved pm' k);
      if k = i + 1 then assert (not (reserved pm' i))
      else assert (reserved pm' (k - 1))
    end

/// No address of the reserve lies in a swept run.
let reserve_not_run (pm: page_map) (i: nat{i < n_pages}) (x: nat)
  : Lemma (requires map_ok pm /\ frontier pm i /\ page_base i <= x /\ x < pages_end)
          (ensures ~(in_swept_run pm x))
  = page_base_mono 0 i;
    page_of_spec x;
    let j = page_of x in
    if j < i then page_base_mono (j + 1) i;
    assert (reserved pm j);
    FStar.Classical.move_requires (not_in_run pm j) x

let carve_large (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires clauses g st /\ frontier st.pm i)
          (ensures large_ok (carve_heap g i) (carve_st st i))
  = let g' = carve_heap g i in
    let st' = carve_st st i in
    let cs = walk g (large_head st) heap_words in
    clauses_shape g st;
    reserve_at_frontier g st.pm i;
    carve_replaces g i;
    large_ok_lview g st;
    assert (reserved st.pm i);
    swept_run_same st.pm st'.pm;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (reserve_not_run st.pm i));
    lview_away g g' (page_base i) pages_end st st' cs;
    lview_large_ok g' st' cs

let carve_clauses (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires clauses g st /\ frontier st.pm i)
          (ensures clauses (carve_heap g i) (carve_st st i))
  = let g' = carve_heap g i in
    let st' = carve_st st i in
    clauses_shape g st;
    carve_map_ok st.pm i;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (carve_local g st i));
    reserve_at_frontier g st.pm i;
    carve_replaces g i;
    tail_kept g g' n_pages;
    assert (reserved st.pm i);
    avail_frame st st';
    carve_large g st i

/// ---------------------------------------------------------------------------
/// What carving keeps
/// ---------------------------------------------------------------------------

/// `(g', st')` is `(g, st)` with the reserve's pages from `i` up to `j`, not
/// included, carved.
let carved (g g': heap) (st st': pstate) (i j: nat) : prop =
  i <= j /\ j <= n_pages /\
  frontier st'.pm j /\
  (* the carved pages are ordinary free pages, each with its own header *)
  (forall (k: nat{k < n_pages}). i <= k /\ k < j ==>
     entry st'.pm k == free_entry /\ free_page_shape g' k) /\
  (* no other entry changes, and no list *)
  (forall (k: nat{k < n_pages}). k < i \/ k >= j ==> entry st'.pm k == entry st.pm k) /\
  st'.avail == st.avail /\ st'.atail == st.atail /\ st'.large == st.large /\
  (* the objects that are not free, and the unswept pages, are left alone *)
  others_unchanged g g' /\ unswept_unchanged g g' st st'

/// An object that is not free keeps its place, header and fields.
let carve_others (g: heap) (i: nat{i < n_pages})
  : Lemma (requires reserve_at g i)
          (ensures others_unchanged g (carve_heap g i))
  = carve_replaces g i;
    FStar.Classical.forall_intro
      (FStar.Classical.move_requires (replace_others g (carve_heap g i) (page_base i) pages_end))

/// A page outside the reserve keeps its words.
let carve_page_kept (g: heap) (i: nat{i < n_pages}) (k: nat{k < i})
  : Lemma (page_kept g (carve_heap g i) k)
  = FStar.Classical.forall_intro (carve_read g i);
    page_base_mono (k + 1) i;
    page_base_mono i (i + 1)

let carve_carved (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires map_ok st.pm /\ frontier st.pm i /\ reserve_at g i)
          (ensures carved g (carve_heap g i) st (carve_st st i) i (i + 1))
  = carve_map_ok st.pm i;
    carve_blocks g i;
    carve_others g i;
    let kept (k: nat{k < n_pages})
      : Lemma (not (entry st.pm k).swept ==>
               entry (carve_st st i).pm k == entry st.pm k /\ page_kept g (carve_heap g i) k)
      = assert (free_ok st.pm k);
        if k < i then carve_page_kept g i k else assert (reserved st.pm k)
    in
    FStar.Classical.forall_intro kept

/// **Carving a page keeps the invariant** between collections.
let carve_ok (g: heap) (st: pstate) (i: nat{i < n_pages})
  : Lemma (requires pages_ok g st /\ well_formed_heap g /\ frontier st.pm i)
          (ensures (let (g', st') = carve g st i in
                    pages_ok g' st' /\ well_formed_heap g' /\ carved g g' st st' i (i + 1)))
  = pages_ok_elim g st;
    carve_clauses g st i;
    reserve_at_frontier g st.pm i;
    carve_replaces g i;
    replace_ok g (carve_heap g i) (page_base i) pages_end;
    pages_ok_intro (carve_heap g i) (carve_st st i);
    carve_carved g st i

/// ---------------------------------------------------------------------------
/// Carving several pages
/// ---------------------------------------------------------------------------

/// Carve the pages from the frontier `i` up to `j`, not included: what a large
/// run needs when it reaches past the frontier.
#push-options "--fuel 1"
let rec carve_to (g: heap) (st: pstate) (i: nat) (j: nat{i <= j /\ j <= n_pages})
  : GTot (heap & pstate) (decreases (j - i))
  = if i = j then (g, st)
    else carve_to (carve_heap g i) (carve_st st i) (i + 1) j

let carve_to_nil (g: heap) (st: pstate) (i: nat{i <= n_pages})
  : Lemma (carve_to g st i i == (g, st)) = ()

let carve_to_step (g: heap) (st: pstate) (i: nat) (j: nat{i < j /\ j <= n_pages})
  : Lemma (carve_to g st i j == carve_to (carve_heap g i) (carve_st st i) (i + 1) j) = ()
#pop-options

let carved_refl (g: heap) (st: pstate) (i: nat)
  : Lemma (requires frontier st.pm i) (ensures carved g g st st i i)
  = ()

let unswept_trans (g g1 g2: heap) (st st1 st2: pstate)
  : Lemma (requires unswept_unchanged g g1 st st1 /\ unswept_unchanged g1 g2 st1 st2)
          (ensures unswept_unchanged g g2 st st2)
  = ()

/// A free page below the frontier keeps its header when later pages are carved.
let carved_trans (g: heap) (g2: heap) (st st2: pstate) (i: nat{i < n_pages}) (j: nat)
  : Lemma (requires map_ok st.pm /\ frontier st.pm i /\ reserve_at g i /\
                    carved (carve_heap g i) g2 (carve_st st i) st2 (i + 1) j /\
                    kept_range (carve_heap g i) g2 0 (page_base (i + 1)))
          (ensures carved g g2 st st2 i j)
  = let g1 = carve_heap g i in
    let st1 = carve_st st i in
    carve_carved g st i;
    others_trans g g1 g2;
    unswept_trans g g1 g2 st st1 st2;
    page_base_mono i (i + 1);
    kept_hdr g1 g2 0 (page_base (i + 1)) (page_base i)

/// The only words that change are the headers of the pages carved, and of the
/// reserve that is left.
let rec carve_to_touches (g: heap) (st: pstate) (i: nat) (j: nat{i <= j /\ j <= n_pages}) (x: hp_addr)
  : Lemma (requires forall (k: nat{k < n_pages}). i <= k /\ k <= j ==> U64.v x <> page_base k)
          (ensures read_word (fst (carve_to g st i j)) x == read_word g x)
          (decreases (j - i))
  = if i = j then carve_to_nil g st i
    else begin
      carve_to_step g st i j;
      carve_read g i x;
      carve_to_touches (carve_heap g i) (carve_st st i) (i + 1) j x
    end

/// So nothing below the frontier changes.
let carve_to_below (g: heap) (st: pstate) (i: nat) (j: nat{i <= j /\ j <= n_pages})
  : Lemma (kept_range g (fst (carve_to g st i j)) 0 (page_base i))
  = let one (x: hp_addr)
      : Lemma (U64.v x < page_base i ==> read_word (fst (carve_to g st i j)) x == read_word g x)
      = if U64.v x < page_base i then begin
          let far (k: nat{k < n_pages}) : Lemma (i <= k /\ k <= j ==> U64.v x <> page_base k)
            = if i <= k then page_base_mono i k
          in
          FStar.Classical.forall_intro far;
          carve_to_touches g st i j x
        end
    in
    FStar.Classical.forall_intro one

let rec carve_to_carved (g: heap) (st: pstate) (i: nat) (j: nat{i <= j /\ j <= n_pages})
  : Lemma (requires clauses g st /\ frontier st.pm i)
          (ensures (let (g', st') = carve_to g st i j in
                    clauses g' st' /\ carved g g' st st' i j))
          (decreases (j - i))
  = if i = j then begin carve_to_nil g st i; carved_refl g st i end
    else begin
      let g1 = carve_heap g i in
      let st1 = carve_st st i in
      clauses_shape g st;
      reserve_at_frontier g st.pm i;
      carve_to_step g st i j;
      carve_clauses g st i;
      carve_map_ok st.pm i;
      carve_to_carved g1 st1 (i + 1) j;
      carve_to_below g1 st1 (i + 1) j;
      carved_trans g (fst (carve_to g st i j)) st (snd (carve_to g st i j)) i j
    end

/// **Carving up to any page keeps the invariant** between collections.
let rec carve_to_ok (g: heap) (st: pstate) (i: nat) (j: nat{i <= j /\ j <= n_pages})
  : Lemma (requires pages_ok g st /\ well_formed_heap g /\ frontier st.pm i)
          (ensures (let (g', st') = carve_to g st i j in
                    pages_ok g' st' /\ well_formed_heap g' /\ carved g g' st st' i j))
          (decreases (j - i))
  = pages_ok_elim g st;
    carve_to_carved g st i j;
    if i = j then carve_to_nil g st i
    else begin
      carve_to_step g st i j;
      carve_ok g st i;
      carve_to_ok (carve_heap g i) (carve_st st i) (i + 1) j
    end
