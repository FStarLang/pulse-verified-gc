/// ---------------------------------------------------------------------------
/// GC.Spec.Pages.ReadyWitness - the allocator takes pages from the reserve
/// ---------------------------------------------------------------------------
///
/// The vacuity rule, for the allocator that carves (`GC.Spec.Pages.Ready`).
/// On the states of `GC.Spec.Pages.CarveWitness`, one for each phase, where
/// page 0 holds an object X (unswept in the middle of a sweep) and the other
/// pages are the reserve, the allocator's own calls succeed and move the
/// reserve:
///   1. `small_from_reserve`: a one-word object takes page 1, the reserve's
///      first page; the reserve starts at page 2;
///   2. `run_from_both`: page 1 is an ordinary free page and page 2 is the
///      reserve's first; a large object takes both, and the reserve starts
///      at page 3;
///   3. `run_takes_all`: a large object takes every page of the reserve;
///      nothing is left, and no header is written past the pages.

module GC.Spec.Pages.ReadyWitness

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
open GC.Spec.Pages.Cells
open GC.Spec.Pages.Blocks
open GC.Spec.Pages.Theorems
open GC.Spec.Pages.Carve
open GC.Spec.Pages.Ready
open GC.Spec.Pages.CarveWitness

module U64 = FStar.UInt64
module Seq = FStar.Seq
module A = GC.Spec.Pages.Alloc
module AP = GC.Spec.Pages.AllocPhase
module PA = GC.Spec.Pages.Allocator
module Pool = GC.Spec.Pages.Pool
module PI = GC.Spec.Pages.PoolInit
module NR = GC.Spec.Pages.NewRun
module LG = GC.Spec.Pages.Large
module MA = GC.Spec.Pages.MidSweepAlloc
module I = GC.Spec.AllocIface
module Wt = GC.Spec.Pages.Witness
module CP = GC.Spec.Pages.CarvePhases
module FLs = GC.Spec.FreeLists

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// The allocator's call in phase `ph`, its fields cleared by the caller.
let call (ph: I.phase) (g: heap) (st: pstate) (wz: nat) : GTot (heap & pstate & U64.t) =
  let (g', st', o) = PA.alloc ph g st wz in (zeros g' (U64.v o) wz, st', o)

/// The call succeeds, and the reserve starts at page `j` after it, under a
/// header of its own if anything is left; the phase's invariant holds.
let moves_to (ph: I.phase) (g: heap) (st: pstate) (wz: nat) (j: nat) : prop =
  let (g', st', o) = call ph g st wz in
  o =!= 0UL /\ MA.inv_sw ph g' st' /\ frontier st'.pm j /\ (j < n_pages ==> reserve_shape g' j)

/// One instance of the interface's statement.
let with_elim (a: I.allocator) (free: I.phase -> a.I.ast -> GC.Spec.Fields.free_def) (ph: I.phase) (g: heap)
              (s: a.I.ast) (wz: nat)
  : Lemma (requires I.allocator_ok_with a free /\ a.I.inv ph g s)
          (ensures (let (g', s', o) = a.I.alloc ph g s wz in
                    I.alloc_post_with (free ph s) a ph g s wz g' s' o))
  = ()

/// The allocator's theorem gives all but the frontier.
let call_ok (ph: I.phase) (g: heap) (st: pstate) (wz: nat) (j: nat)
  : Lemma (requires MA.inv_sw ph g st /\
                    (let (_, st', o) = PA.alloc ph g st wz in o =!= 0UL /\ frontier st'.pm j))
          (ensures moves_to ph g st wz j)
  = MA.pages_allocator_sw_ok ();
    with_elim MA.pages_allocator_sw MA.free_ph ph g st wz;
    let (g', st', o) = PA.alloc ph g st wz in
    assert (I.alloc_post_with (MA.free_ph ph st) MA.pages_allocator_sw ph g st wz g' st' o);
    let x : obj_addr = o in
    let gz = zeros g' (U64.v x) wz in
    FStar.Classical.forall_intro (zeros_read g' (U64.v x) wz);
    assert (I.fields_written_with (MA.free_ph ph st) g' gz x);
    assert (MA.inv_sw ph gz st');
    if j < n_pages then CP.phase_ctx ph gz st' j

/// The allocator returns 0 only when nothing fits.
let no_room_not (ph: I.phase) (g: heap) (st: pstate) (wz: nat)
  : Lemma (requires MA.inv_sw ph g st /\ wz + 1 < pow2 54 /\ ~(no_fit g st (wz + 1)))
          (ensures (let (_, _, o) = PA.alloc ph g st wz in o =!= 0UL))
  = match ph with
    | I.Sweeping -> MA.alloc_sw_ok g st wz
    | _ -> PA.alloc_no_fit ph g st wz

/// ---------------------------------------------------------------------------
/// The states
/// ---------------------------------------------------------------------------

/// Page 0 is in use and every other page is free; nothing is listed.
let fresh_but_x (st: pstate) : prop =
  n_pages >= 4 /\ map_ok st.pm /\ (entry st.pm 0).kind =!= Free /\
  (forall (j: nat{j < n_pages}). 1 <= j ==> (entry st.pm j).kind == Free) /\
  st.large == FLs.fls_empty /\ st.avail == Seq.create n_cls 0UL

let ws_fresh (ph: I.phase) (g: heap{enough})
  : Lemma (fresh_but_x (ws ph) /\ fresh_but_x (snd (one ph g)))
  = state_ok ph g;
    s1_map g (not (I.Sweeping? ph));
    one_page ph g;
    let st = ws ph in
    let st1 = snd (one ph g) in
    assert (map_ok st.pm);
    carve_map_ok st.pm 1

/// ---------------------------------------------------------------------------
/// 1. A small object
/// ---------------------------------------------------------------------------

/// Page 1 is the first free page.
#push-options "--fuel 2"
let first_is_1 (st: pstate)
  : Lemma (requires fresh_but_x st) (ensures Pool.find_free st.pm 0 == 1)
  = ()
#pop-options

/// Every entry but page 1's is kept.
let small_entries (g: heap) (st: pstate) (wz: nat{wz + 1 <= small_max})
  : Lemma (requires fresh_but_x st)
          (ensures (let (_, st', _) = Pool.small_alloc_as false g st wz in
                    forall (j: nat{j < n_pages}). j <> 1 ==> entry st'.pm j == entry st.pm j))
  = let c = class_of (wz + 1) in
    class_of_fits (wz + 1);
    Pool.small_wz_intro wz c;
    first_is_1 st;
    let (g1, st1) = Pool.acquire g st 1 c in
    assert (Pool.avail_at st1 c == U64.uint_to_t 2);
    assert (forall (j: nat{j < n_pages}). j <> 1 ==> entry st1.pm j == entry st.pm j)

/// **A one-word object takes the reserve's first page**, in every phase.
let small_from_reserve (ph: I.phase) (g: heap{enough})
  : Lemma (let (_, st', _) = call ph (wh ph g) (ws ph) 1 in
           reserved (ws ph).pm 1 /\ moves_to ph (wh ph g) (ws ph) 1 2 /\
           Pool? (entry st'.pm 1).kind)
  = let h = wh ph g in
    let st = ws ph in
    state_ok ph g;
    ws_fresh ph g;
    params_ok ();
    cls_bounds 0;
    FStar.Math.Lemmas.pow2_lt_compat 54 20;
    let (_, st', o) = PA.alloc ph h st 1 in
    assert ((entry st.pm 1).kind == Free);
    assert (~(no_fit h st 2));
    no_room_not ph h st 1;
    Wt.small_kinds false h st 1;
    small_entries h st 1;
    call_ok ph h st 1 2

/// ---------------------------------------------------------------------------
/// 2 and 3. Large objects
/// ---------------------------------------------------------------------------

/// No large block is listed.
#push-options "--fuel 1"
let none_listed (g: heap) (st: pstate) (w: pos)
  : Lemma (requires st.large == FLs.fls_empty)
          (ensures walk g (large_head st) heap_words == [] /\ LG.split_fit g [] w == None)
  = ()
#pop-options

/// A run of `k` pages goes to page 1.
#push-options "--fuel 2"
let run_is_1 (st: pstate) (k: pos)
  : Lemma (requires fresh_but_x st /\ 1 + k <= n_pages) (ensures NR.find_run st.pm k 0 == 1)
  = NR.all_free_spec st.pm 1 k;
    assert (free_run st.pm 1 k)
#pop-options

/// A large object of `k` pages takes pages `1 .. k`, and the reserve, which
/// held page `k`, starts at page `1 + k`.
let large_moves (ph: I.phase) (g: heap) (st: pstate) (k: pos) (wz: nat{wz < pow2 54})
  : Lemma (requires MA.inv_sw ph g st /\ fresh_but_x st /\ 1 + k <= n_pages /\
                    wz + 1 > small_max /\ wz + 1 < pow2 54 /\ k == pages_for (wz + 1) /\
                    reserved st.pm k)
          (ensures (let (_, st', o) = call ph g st wz in
                    moves_to ph g st wz (1 + k) /\
                    (entry st'.pm 1).kind == LargeHead k /\ o == LG.obj_at (page_base 1 + 8)))
  = none_listed g st (wz + 1);
    run_is_1 st k;
    page_base_mono 1 n_pages;
    pages_end_bound ();
    LG.obj_at_spec (page_base 1 + 8);
    let (_, st', o) = PA.alloc ph g st wz in
    assert (st' == NR.run_state st 1 k (wz + 1));
    NR.run_entries st.pm 1 k;
    assert (free_ok st.pm k);
    call_ok ph g st wz (1 + k)

/// One page and a word: two pages.
let wz2 : (w: nat{w < pow2 54 /\ w == page_wsize}) = rest_w_bound 0; FStar.Math.Lemmas.pow2_lt_compat 54 20; page_wsize_small (); page_wsize

let wz2_ok () : Lemma (wz2 + 1 > small_max /\ wz2 + 1 < pow2 54 /\ pages_for (wz2 + 1) == 2)
  = cls_bounds 0;
    page_wsize_small ();
    FStar.Math.Lemmas.pow2_lt_compat 54 20;
    FStar.Math.Lemmas.lemma_div_plus 0 2 page_wsize

/// **A run across the frontier**, in every phase: page 1 is an ordinary free
/// page, page 2 the reserve's first; the object takes both.
let run_from_both (ph: I.phase) (g: heap{enough})
  : Lemma (let (g1, st1) = one ph g in
           let (_, st', _) = call ph g1 st1 wz2 in
           not (reserved st1.pm 1) /\ reserved st1.pm 2 /\
           moves_to ph g1 st1 wz2 3 /\ (entry st'.pm 1).kind == LargeHead 2)
  = let (g1, st1) = one ph g in
    one_page ph g;
    ws_fresh ph g;
    wz2_ok ();
    large_moves ph g1 st1 2 wz2

/// The words of every page but the first, less a header.
let wzR : (w: nat{enough ==> w < pow2 54 /\ w + 1 == (n_pages - 1) * page_wsize}) =
  if n_pages >= 4 then begin rest_w_bound 1; rest_w 1 - 1 end else 0

let wzR_ok ()
  : Lemma (requires enough)
          (ensures wzR + 1 > small_max /\ wzR + 1 < pow2 54 /\ pages_for (wzR + 1) == n_pages - 1)
  = cls_bounds 0;
    rest_w_bound 0;
    FStar.Math.Lemmas.distributivity_sub_left n_pages 1 page_wsize;
    FStar.Math.Lemmas.lemma_mult_le_right page_wsize 2 (n_pages - 1);
    FStar.Math.Lemmas.lemma_div_plus (page_wsize - 1) (n_pages - 1) page_wsize;
    FStar.Math.Lemmas.small_div (page_wsize - 1) page_wsize

/// **An object that takes the whole reserve**, in every phase: nothing is left.
let run_takes_all (ph: I.phase) (g: heap{enough})
  : Lemma (let (_, st', _) = call ph (wh ph g) (ws ph) wzR in
           reserved (ws ph).pm 1 /\
           moves_to ph (wh ph g) (ws ph) wzR n_pages /\ (entry st'.pm 1).kind == LargeHead (n_pages - 1) /\
           (forall (j: nat{j < n_pages}). not (reserved st'.pm j)))
  = state_ok ph g;
    ws_fresh ph g;
    wzR_ok ();
    large_moves ph (wh ph g) (ws ph) (n_pages - 1) wzR
