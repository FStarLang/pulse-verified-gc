/// ---------------------------------------------------------------------------
/// GC.Spec.Top.CodeExample - the model's side of the code-level example
/// ---------------------------------------------------------------------------
///
/// Design doc §18, plan step 3.  The example (`GC.Impl.CodeExample`) runs,
/// through the first-fit wrappers, the first seven events of the
/// incremental witness run (`FFWInc.es_inc`): A, B, C, K allocated and
/// filled, A.0 := B, A.1 := an infix pointer into K, roots [A].  Here what
/// the code needs of the model, under `ff_room`:
///   - `pre k`, the first `k` events, one event longer at each step
///     (`pre_step`), and the configuration after them, the witness run's
///     (`xc_pre`);
///   - each event allowed there (`allowed_pre`), from the witness run being a
///     run (`FFWInc.inc_run_ok`);
///   - the remembered set empty along the way (`crem_pre`), so the wrappers'
///     table never lacks room;
///   - at the end (`nontrivial7`): the root A; A, B and K reachable; C in
///     use and unreachable, so a stop-the-world collection there frees it
///     (`stw_freed`).

module GC.Spec.Top.CodeExample

open GC.Spec.Top.Word
open GC.Spec.Top.Run
open GC.Spec.Top.FFWState
module L = FStar.List.Tot
module M = GC.Spec.Top.Heap
module RA = GC.Spec.Top.RunApp
module CR = GC.Spec.Top.CodeRun
module CF = GC.Spec.Top.CodeFF
module St = GC.Spec.Top.FFWStep
module SQ = GC.Spec.Top.FFWSeq
module I = GC.Spec.Top.FFWInc

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// The first `k` events of the witness run.
let pre (k: nat) : list event = take k I.es_inc

/// One event longer.
#push-options "--fuel 2"
let rec take_snoc (#t: Type) (k: nat) (l: list t)
  : Lemma (requires k < L.length l) (ensures take (k + 1) l == L.append (take k l) [L.index l k]) (decreases l)
  = match l with
    | _ :: tl -> if k = 0 then () else take_snoc (k - 1) tl
#pop-options

let pre_step (k: nat)
  : Lemma (requires k < 34) (ensures k < L.length I.es_inc /\ pre (k + 1) == L.append (pre k) [ev I.es_inc k])
  = I.len_inc ();
    take_snoc k I.es_inc

/// The events, by name.
let evs (_: unit)
  : Lemma (L.length I.es_inc == 34 /\
           ev I.es_inc 0 == EAlloc 2 0 [I.i1; I.i1] /\
           ev I.es_inc 1 == EAlloc 1 0 [I.i1] /\
           ev I.es_inc 2 == EAlloc 1 0 [I.vB] /\
           ev I.es_inc 3 == EAlloc 3 M.closure_tag [I.i1; I.iw; I.i1] /\
           ev I.es_inc 4 == EWrite (M.Major xA) 0 I.vB /\
           ev I.es_inc 5 == EWrite (M.Major xA) 1 I.vK2 /\
           ev I.es_inc 6 == ERoots [I.vA])
  = I.len_inc ();
    assert_norm (ev I.es_inc 0 == EAlloc 2 0 [I.i1; I.i1] /\
                 ev I.es_inc 1 == EAlloc 1 0 [I.i1] /\
                 ev I.es_inc 2 == EAlloc 1 0 [I.vB] /\
                 ev I.es_inc 3 == EAlloc 3 M.closure_tag [I.i1; I.iw; I.i1] /\
                 ev I.es_inc 4 == EWrite (M.Major xA) 0 I.vB /\
                 ev I.es_inc 5 == EWrite (M.Major xA) 1 I.vK2 /\
                 ev I.es_inc 6 == ERoots [I.vA])

/// The configuration after them: the witness run's.
let xc_pre (k: nat)
  : Lemma (requires k <= 34) (ensures CF.xc (pre k) == I.ci k)
  = I.len_inc ();
    RA.take_len k I.es_inc;
    L.append_l_nil (take k I.es_inc);
    RA.at_pre CF.fc msize ywords I.es_inc k [] k

/// **Each event is allowed where the code performs it.**
let allowed_pre (k: nat)
  : Lemma (requires ff_room /\ k < 34)
          (ensures k < L.length I.es_inc /\ CR.allowed CF.fc Incremental (CF.xc (pre k)) (ev I.es_inc k))
  = I.len_inc ();
    I.inc_run_ok ();
    xc_pre k

/// **The remembered set stays empty** over the first seven events.
let crem_pre (k: nat)
  : Lemma (requires ff_room /\ k <= 7) (ensures (CF.xc (pre k)).w.crem == [])
  = xc_pre k;
    I.same_prefix k;
    match k with
    | 0 -> SQ.h0 (); St.holds_def (SQ.cs 0) (SQ.dI st0 [])
    | 1 -> SQ.h1 (); St.holds_def (SQ.cs 1) SQ.d1
    | 2 -> SQ.h2 (); St.holds_def (SQ.cs 2) SQ.d2
    | 3 -> SQ.h3 (); St.holds_def (SQ.cs 3) SQ.d3
    | 4 -> SQ.h4 (); St.holds_def (SQ.cs 4) SQ.d4
    | 5 -> SQ.h5 (); St.holds_def (SQ.cs 5) SQ.d5
    | 6 -> SQ.h6 (); St.holds_def (SQ.cs 6) SQ.d6
    | 7 -> SQ.h7 (); St.holds_def (SQ.cs 7) SQ.d7

/// **Not vacuous**: after the seven events, the root A; A, B and K
/// reachable; C in use and unreachable, which a stop-the-world collection
/// there frees.
let nontrivial (x: config CF.fc) : prop =
  let w = wv x in
  L.memP I.vA w.M.roots /\ M.reachable w xA /\ M.reachable w xB /\ M.reachable w xK /\
  stw_freed x xC

let nontrivial7 (_: unit)
  : Lemma (requires ff_room) (ensures nontrivial (CF.xc (pre 7)))
  = xc_pre 7;
    I.inc_nontrivial ()

/// ---------------------------------------------------------------------------
/// The start, on the empty nursery
/// ---------------------------------------------------------------------------

module FM0 = GC.Spec.Top.FFWMinor0
module FW2 = GC.Spec.Top.FFWMinor2
module LV = GC.Spec.Top.PagesLive
module Y = GC.Spec.Top.Young
module Gl = GC.Spec.Top.CodeFFGlue
module GenInv = GC.Gen.HeapInvariant
module CE = GC.Spec.Top.CodeEnd

/// The caller's major roots: A's word.
let mr7 : FStar.Seq.seq FStar.UInt64.t = FStar.Seq.create 1 (concv I.vA)

#push-options "--fuel 2 --ifuel 2"
let mr_ok7 (x: config CF.fc)
  : Lemma (requires x.w.croots == [I.vA])
          (ensures forall (u: FStar.UInt64.t). FStar.Seq.mem u mr7 <==>
                     (exists (a: nat). L.memP (M.VPtr (M.Major a)) x.w.croots /\ u == concv (M.VPtr (M.Major a))))
  = let f (u: FStar.UInt64.t)
      : Lemma (FStar.Seq.mem u mr7 <==>
                 (exists (a: nat). L.memP (M.VPtr (M.Major a)) x.w.croots /\ u == concv (M.VPtr (M.Major a))))
      = FStar.Seq.lemma_eq_elim mr7 (FStar.Seq.cons (concv I.vA) FStar.Seq.empty);
        FStar.Seq.Properties.mem_cons (concv I.vA) (FStar.Seq.empty #FStar.UInt64.t);
        assert (FStar.Seq.mem u mr7 <==> u == concv I.vA) in
    FStar.Classical.forall_intro f
#pop-options

/// **What the start wrapper asks after the seven events**: idle; the
/// nursery empty, so akhil's trusted conditions on it hold (the reset
/// nursery's shape); no young root; the caller's major roots `mr7`.
let start7 (_: unit)
  : Lemma (requires ff_room)
          (ensures (let x = CF.xc (pre 7) in
                    GC.Spec.Top.Iface.Idle? x.ph /\ CE.ff_nursery_trusted x.w.cyng /\
                    LV.yroots (Y.ycabs x.w.cyng) x.w.croots == FStar.Seq.empty /\
                    Gl.mr_ok (pre 7) mr7))
  = xc_pre 7;
    I.h7 ();
    St.holds_def (I.ci 7) I.d7;
    let x = CF.xc (pre 7) in
    assert (x.w.croots == [I.vA] /\ x.w.cyng == FM0.ms0);
    FM0.yreset_yinit FM0.ms0;
    GenInv.minor_reset_heap_shape FM0.ms0;
    GenInv.minor_heap_shape_elim FM0.ms0;
    I.stores_inc ();
    FW2.no_young_roots (Y.ycabs x.w.cyng) x.w.croots;
    FStar.Seq.lemma_eq_elim (LV.yroots (Y.ycabs x.w.cyng) x.w.croots) FStar.Seq.empty;
    mr_ok7 x
