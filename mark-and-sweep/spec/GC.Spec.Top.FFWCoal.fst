/// ---------------------------------------------------------------------------
/// GC.Spec.Top.FFWCoal - a first-fit witness run whose sweep coalesces
/// ---------------------------------------------------------------------------
///
/// Design doc §18.18 (§15.5, §17.7: the coalescing case).  The heaps and
/// the merge on the bytes are in `FFWCoalHeap`.  A run of the
/// first-fit collector (`FFComps.fc`), sequential style, from the
/// allocator's initial heap, under `ff_room`:
///   0  A allocated (2 fields), right above the free block at 0;
///   1  the roots become []: A is garbage;
///   2  the cycle starts (nothing is reachable, nothing is greyed);
///   3  hand-over (nothing to mark);
///   4  a sweep step: the free block, left alone;
///   5  a sweep step: A, white, right after the free block: akhil's sweep
///      grows the free block over it (`FusedSweep.sweep_step`, the case
///      "white, and the previous block is free"), one header write;
///   6  the cycle ends.
/// After the merge the heap is one free block again.  Its fields hold A's
/// old words: the header word (white, 2 fields, tag 0) and A's two
/// fields.  The model reads them (`mM`), so the run's
/// last two configurations are described by a model heap (`hm`), not by a
/// `FFWState.wst` record.
///
/// `coal_run_ok`: every event is allowed; `ff_vacuity_coal`: every
/// hypothesis of `gc_correct` and `gc_correct_local` holds; `coal_merges`:
/// before event 5 the heap has two blocks, the free block of `msize - 4`
/// fields and A, and after it one, the free block of `msize - 1` fields.

module GC.Spec.Top.FFWCoal

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Low
open GC.Spec.Top.ByteRep
open GC.Spec.Top.Run
open GC.Spec.Top.RunFacts
open GC.Spec.Top.FFAlloc
open GC.Spec.Top.FFWWords
open GC.Spec.Top.FFWModel
open GC.Spec.Top.FFWState
open GC.Spec.Top.FFWOps
open GC.Spec.Top.FFWStep
open GC.Spec.Top.FFWRun
module M = GC.Spec.Top.Heap
module R = GC.Spec.Top.Rep
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module U64 = FStar.UInt64
module FC = GC.Spec.Top.FFComps
module FWA = GC.Spec.Top.FFWAlloc
module FWS = GC.Spec.Top.FFWSweep
module FM0 = GC.Spec.Top.FFWMinor0
module FSw = GC.Spec.Top.FFSweep
module TM = GC.Spec.Top.ToyMark
module TC = GC.Spec.Top.ToyComps
module Y = GC.Spec.Top.Young
module FS = GC.Spec.FusedSweep
module FSI = GC.Spec.FusedSweep.Inv
module SPI = GC.Spec.SweepPhase.Intrinsic
module MK = GC.Spec.Top.FFWMark
module SS = GC.Spec.Top.FFWStart
module FSq = GC.Spec.Top.FFWSeq
module Header = GC.Lib.Header

open GC.Spec.Top.FFWCoalHeap

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"


/// ---------------------------------------------------------------------------
/// Configurations described by a model heap
/// ---------------------------------------------------------------------------

let ym0 : M.mheap = FSq.ym0

/// As `FFWStep.holds`, for any representable model heap, the nursery empty
/// and no root.
[@@"opaque_to_smt"]
let hm (x: config fc) (ph: T.phase U64.t) (m: M.mheap) : prop =
  x.stopped == false /\ x.ph == ph /\ U64.v (x.ast <: ffst).fp == base + 8 /\
  brepr m x.w.cmaj /\ x.w.cyng == FM0.ms0 /\ Y.yrepr ym0 FM0.ms0 /\
  x.w.croots == [] /\ x.w.crem == [] /\ x.ms == None /\ brep_ok m /\ R.canonical m

let hm_def (x: config fc) (ph: T.phase U64.t) (m: M.mheap)
  : Lemma (hm x ph m <==>
           (x.stopped == false /\ x.ph == ph /\ U64.v (x.ast <: ffst).fp == base + 8 /\
            brepr m x.w.cmaj /\ x.w.cyng == FM0.ms0 /\ Y.yrepr ym0 FM0.ms0 /\
            x.w.croots == [] /\ x.w.crem == [] /\ x.ms == None /\ brep_ok m /\ R.canonical m))
  = reveal_opaque (`%hm) (hm x ph m)

let wm (m: M.mheap) : M.world = { M.maj = m; M.yng = ym0; M.roots = []; M.rem = [] }

let hm_views (x: config fc) (ph: T.phase U64.t) (m: M.mheap)
  : Lemma (requires hm x ph m) (ensures views x (wm m) /\ has_view x)
  = hm_def x ph m

/// ---------------------------------------------------------------------------
/// The run
/// ---------------------------------------------------------------------------

let es_coal : list event = [
  EAlloc 2 0 [i1; i1];     (* 0: A *)
  ERoots [];               (* 1: A unreachable *)
  EStart;                  (* 2 *)
  EHandover;               (* 3 *)
  ESweep;                  (* 4: the free block *)
  ESweep;                  (* 5: A merged into the free block *)
  EEnd                     (* 6 *)
]

let len_coal () : Lemma (L.length es_coal == 7) = assert_norm (L.length es_coal == 7)

let cs (i: nat) : GTot (config fc) = at fc msize ywords es_coal i

let next (i: nat) (e: event)
  : Lemma (requires i < L.length es_coal /\ ev es_coal i == e) (ensures cs (i + 1) == step fc (cs i) e)
  = at_succ fc msize ywords es_coal i

let d1 : dsc = FSq.dI stA [FSq.vA]
let d2 : dsc = FSq.dI stA []
let d3 : dsc = { d2 with dph = T.Marking }
let d4 : dsc = { d2 with dph = T.Sweeping (FWS.cur 0) }
let d5 : dsc = { d2 with dph = T.Sweeping (FWS.cur xA) }

/// The start: no root, an empty nursery, so nothing is greyed.
#push-options "--fuel 1"
let no_out (x: nat) : Lemma (~(M.outside_ref (wd d2) x) /\ TM.outside_b (wd d2) x == false)
  = TM.outside_b_iff (wd d2) x;
    TM.root_b_iff (mk stA) [] x;
    SS.empty_ywords ();
    MK.young_none (wd d2) x
#pop-options

let start_same (_: unit) : Lemma (R.heq (TM.tmstart (wd d2)) (mk stA))
  = FStar.Classical.forall_intro no_out

/// The free block is blue and A white: nothing is dark.
let no_dark_A (o: nat)
  : Lemma (requires ff_room) (ensures M.is_block (mk stA) o ==> not (M.dark (M.col_of (mk stA) o)))
  = xs ()

let start_pre (_: unit) : Lemma (requires ff_room /\ okm (mk stA)) (ensures T.mark_start_pre (wd d2))
  = okm_def (mk stA);
    SS.brep_wf (mk stA);
    FStar.Classical.forall_intro (FStar.Classical.move_requires no_dark_A);
    assert (T.no_dark (mk stA));
    FStar.Classical.forall_intro no_out;
    let nr (o: nat) : Lemma (~(M.reachable (wd d2) o))
      = TC.not_reachable (wd d2) (fun _ -> False) o in
    FStar.Classical.forall_intro nr

#push-options "--z3rlimit 40"
let h0 () : Lemma (requires ff_room) (ensures holds (cs 0) (FSq.dI st0 []))
  = init_holds es_coal

let h1 () : Lemma (requires ff_room) (ensures holds (cs 1) d1)
  = h0 (); len_coal (); xs (); FSq.stores ();
    assert_norm (ev es_coal 0 == EAlloc 2 0 [i1; i1]);
    next 0 (EAlloc 2 0 [i1; i1]);
    alloc_A st0 M.White;
    assert_norm (L.length [i1; i1] == 2);
    step_alloc (cs 0) (FSq.dI st0 []) 2 0 [i1; i1] stA

let h2 () : Lemma (requires ff_room) (ensures holds (cs 2) d2)
  = h1 (); len_coal ();
    assert_norm (ev es_coal 1 == ERoots []);
    next 1 (ERoots []);
    step_roots (cs 1) d1 []

let h3 () : Lemma (requires ff_room) (ensures holds (cs 3) d3)
  = h2 (); holds_brep (cs 2) d2; len_coal ();
    assert_norm (ev es_coal 2 == EStart);
    next 2 EStart;
    start_pre ();
    start_same ();
    step_start (cs 2) d2 stA

let h4 () : Lemma (requires ff_room) (ensures holds (cs 4) d4)
  = h3 (); len_coal ();
    assert_norm (ev es_coal 3 == EHandover);
    next 3 EHandover;
    step_handover (cs 3) d3

let h5 () : Lemma (requires ff_room) (ensures holds (cs 5) d5)
  = h4 (); len_coal (); xs ();
    assert_norm (ev es_coal 4 == ESweep);
    next 4 ESweep;
    step_sweep_head (cs 4) d4

/// **Event 5: the merge.**
let h6 () : Lemma (requires ff_room) (ensures hm (cs 6) (T.Sweeping (FWS.cur msize)) mM)
  = h5 (); holds_brep (cs 5) d5; len_coal ();
    assert_norm (ev es_coal 5 == ESweep);
    next 5 ESweep;
    let x = cs 5 in
    holds_def x d5;
    sweep_merge x.w.cmaj x.ast;
    okM ();
    hm_def (cs 6) (T.Sweeping (FWS.cur msize)) mM

let h7 () : Lemma (requires ff_room) (ensures hm (cs 7) T.Idle mM)
  = h6 (); len_coal ();
    assert_norm (ev es_coal 6 == EEnd);
    next 6 EEnd;
    hm_def (cs 6) (T.Sweeping (FWS.cur msize)) mM;
    hm_def (cs 7) T.Idle mM
#pop-options

/// ---------------------------------------------------------------------------
/// Every event is allowed
/// ---------------------------------------------------------------------------

#push-options "--z3rlimit 40"
let ok0 () : Lemma (requires ff_room /\ L.length es_coal == 7) (ensures ok_at Sequential (cs 0) (ev es_coal 0))
  = h0 (); FSq.stores (); FSq.ints ();
    assert_norm (ev es_coal 0 == EAlloc 2 0 [i1; i1]);
    FSq.fill_ints (wd (FSq.dI st0 [])) 0 [i1; i1];
    ok_alloc Sequential (cs 0) (FSq.dI st0 []) 2 0 [i1; i1]

#push-options "--fuel 1"
let ok1 () : Lemma (requires ff_room /\ L.length es_coal == 7) (ensures ok_at Sequential (cs 1) (ev es_coal 1))
  = h1 ();
    assert_norm (ev es_coal 1 == ERoots []);
    assert_norm (R.storable_all byte_rep [] == true);
    ok_roots Sequential (cs 1) d1 []
#pop-options

let ok2 () : Lemma (requires ff_room /\ L.length es_coal == 7) (ensures ok_at Sequential (cs 2) (ev es_coal 2))
  = h2 ();
    assert_norm (ev es_coal 2 == EStart);
    ok_start Sequential (cs 2) d2

let ok3 () : Lemma (requires ff_room /\ L.length es_coal == 7) (ensures ok_at Sequential (cs 3) (ev es_coal 3))
  = h3 (); xs ();
    assert_norm (ev es_coal 3 == EHandover);
    assert (T.no_grey (mk stA));
    ok_handover Sequential (cs 3) d3

let ok4 () : Lemma (requires ff_room /\ L.length es_coal == 7) (ensures ok_at Sequential (cs 4) (ev es_coal 4))
  = h4 ();
    assert_norm (ev es_coal 4 == ESweep);
    ok_sweep Sequential (cs 4) d4 0

let ok5 () : Lemma (requires ff_room /\ L.length es_coal == 7) (ensures ok_at Sequential (cs 5) (ev es_coal 5))
  = h5 (); xs ();
    assert_norm (ev es_coal 5 == ESweep);
    ok_sweep Sequential (cs 5) d5 xA

let ok6 () : Lemma (requires ff_room /\ L.length es_coal == 7) (ensures ok_at Sequential (cs 6) (ev es_coal 6))
  = h6 ();
    assert_norm (ev es_coal 6 == EEnd);
    hm_def (cs 6) (T.Sweeping (FWS.cur msize)) mM;
    hm_views (cs 6) (T.Sweeping (FWS.cur msize)) mM;
    is_done ()
#pop-options

let coal_ok (i: nat)
  : Lemma (requires ff_room /\ i < 7) (ensures i < L.length es_coal /\ ok_at Sequential (cs i) (ev es_coal i))
  = len_coal ();
    match i with
    | 0 -> ok0 () | 1 -> ok1 () | 2 -> ok2 () | 3 -> ok3 () | 4 -> ok4 () | 5 -> ok5 () | 6 -> ok6 ()

/// **The coalescing run is allowed.**
let coal_run_ok () : Lemma (requires ff_room) (ensures run_ok fc Sequential msize ywords es_coal)
  = len_coal ();
    let f (i: nat) : Lemma (i < L.length es_coal ==>
                            (let x = at fc msize ywords es_coal i in
                             let e = ev es_coal i in
                             enabled fc x e /\ style_ok Sequential x e /\ mutator_ok x e))
      = if i < 7 then coal_ok i in
    FStar.Classical.forall_intro f

/// **Every hypothesis of `gc_correct` and `gc_correct_local` holds of the
/// coalescing run.**
let ff_vacuity_coal ()
  : Lemma (requires ff_room)
          (ensures components_ok fc /\ run_ok fc Sequential msize ywords es_coal /\
                   run_hyps fc msize ywords es_coal)
  = FC.ff_components_ok ();
    coal_run_ok ();
    run_hyps_of_ok fc msize ywords es_coal

/// **The sweep coalesces**: before event 5 the free block (of `msize - 4`
/// fields) and A (white, 2 fields, right after it) are two blocks; after it
/// the free block covers both (`msize - 1` fields) and A is no block.  The
/// run then ends idle.
let coal_merges ()
  : Lemma (requires ff_room)
          (ensures holds (cs 5) d5 /\ hm (cs 6) (T.Sweeping (FWS.cur msize)) mM /\ hm (cs 7) T.Idle mM /\
                   (mk stA).M.hd 0 == Some (FWA.free_hdr (msize - 4)) /\
                   (mk stA).M.hd xA == Some ({ M.wz = 2; M.tag = 0; M.col = M.White }) /\
                   xA == (msize - 4) + 1 /\
                   mM.M.hd 0 == Some (FWA.free_hdr (msize - 1)) /\ mM.M.hd xA == None)
  = h5 (); h6 (); h7 (); xs ()
