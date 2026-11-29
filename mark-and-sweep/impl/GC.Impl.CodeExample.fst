/// ---------------------------------------------------------------------------
/// GC.Impl.CodeExample - a run of the first-fit code, so the end theorems
/// are not vacuous
/// ---------------------------------------------------------------------------
///
/// Design doc §18, plan step 3 (vacuity rule).  `ff_example` allocates a
/// fresh first-fit generational state (akhil's record, the table), starts
/// it (`FFGen.initg`) and performs, through the wrappers, the first seven
/// events of the incremental witness run (`FFWInc.es_inc`): A, B, C and K
/// allocated and filled (`allocg`), A.0 := B and A.1 := an infix pointer
/// into K (`writeg`, the barrier), roots [A] (`rootsg`).  At the end the
/// code's state represents that run, the end theorems hold of it
/// (`CodeEnd.ff_gen_end`), and it is not trivial
/// (`CodeExample.nontrivial`): the root A, A, B and K reachable, C in use
/// and unreachable (a stop-the-world collection there frees it).  Then the
/// start (`startg`: `EMinor`, `EStart`) on the empty nursery, its trusted
/// conditions (`CodeEnd.ff_nursery_trusted`) proved there, so they are not
/// unsatisfiable; when akhil's collection reports a failed promotion the
/// run ends at the seven events (`stoppedg`), and the end theorems hold of
/// either.
///
/// The witness run needs a heap of at least 32 words and a nursery of at
/// least 4 (`FFWState.ff_room`); both sizes are the platform's, so the
/// example tests them and does nothing otherwise.

module GC.Impl.CodeExample

#lang-pulse

open Pulse.Lib.Pervasives
open GC.Spec.Base
open GC.Gen.Base
open GC.Gen.Impl.MinorHeap
open GC.Impl.Heap
open GC.Impl.Stack
open GC.Spec.Top.Run
open GC.Spec.Top.FFWState

module U64 = FStar.UInt64
module SZ = FStar.SizeT
module R = Pulse.Lib.Reference
module A = Pulse.Lib.Array
module V = Pulse.Lib.Vec
module B = Pulse.Lib.Box
module Seq = FStar.Seq
module L = FStar.List.Tot
module M = GC.Spec.Top.Heap
module W = GC.Spec.Top.Word
module Abs = GC.Spec.Top.Abs
module Ph = GC.Spec.Phase
module MP = GC.Spec.MarkPhase
module MS = GC.Gen.MarkState
module MSI = GC.Gen.Impl.MarkSlice
module GI = GC.Gen.Impl
module AI = GC.Impl.Allocator
module CF = GC.Spec.Top.CodeFF
module CE = GC.Spec.Top.CodeEnd
module EX = GC.Spec.Top.CodeExample
module I = GC.Spec.Top.FFWInc
module FG = GC.Impl.FFGen
module CEI = GC.Impl.CodeEnd
module TM = GC.Impl.Pages.TopMinor
module FA = GC.Gen.ForwardingArray
module AC2 = Pulse.Lib.Array.Core

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The words
/// ---------------------------------------------------------------------------

/// The run with no event.
let pre0 (_: unit) : Lemma (EX.pre 0 == []) = assert_norm (EX.pre 0 == [])

/// No young root.
let empty0 (_: unit) : Lemma (Seq.create 0 0UL == Seq.empty) = Seq.lemma_eq_elim (Seq.create 0 0UL) Seq.empty

/// A's first-field address.
let obj_a (_: unit)
  : Lemma (requires ff_room)
          (ensures U64.v (W.concv I.vA) == Abs.pos xA + 8 /\ U64.v (W.concv I.vA) < heap_size /\
                   U64.v (W.concv I.vA) % 8 == 0 /\ U64.v (W.concv I.vA) >= 8)
  = W.base_facts (); xs ()

/// The Fills' words.
#push-options "--fuel 4 --ifuel 2"
let words_a (_: unit)
  : Lemma (L.length [I.i1; I.i1] == 2 /\
           (forall (i: nat). i < 2 ==> Seq.index (Seq.create 2 (W.concv I.i1)) i == W.concv (L.index [I.i1; I.i1] i)))
  = ()

let words_b (_: unit)
  : Lemma (L.length [I.i1] == 1 /\
           (forall (i: nat). i < 1 ==> Seq.index (Seq.create 1 (W.concv I.i1)) i == W.concv (L.index [I.i1] i)))
  = ()

let words_c (_: unit)
  : Lemma (L.length [I.vB] == 1 /\
           (forall (i: nat). i < 1 ==> Seq.index (Seq.create 1 (W.concv I.vB)) i == W.concv (L.index [I.vB] i)))
  = ()

let words_k (_: unit)
  : Lemma (L.length [I.i1; I.iw; I.i1] == 3 /\ Seq.length (Seq.upd (Seq.create 3 (W.concv I.i1)) 1 (W.concv I.iw)) == 3 /\
           (forall (i: nat). i < 3 ==>
             Seq.index (Seq.upd (Seq.create 3 (W.concv I.i1)) 1 (W.concv I.iw)) i == W.concv (L.index [I.i1; I.iw; I.i1] i)))
  = ()
#pop-options

/// ---------------------------------------------------------------------------
/// One event of the witness run
/// ---------------------------------------------------------------------------

/// **`EAlloc`**, the `k`-th event: the table has room (the remembered set is
/// empty), so the wrapper performs it.
fn alloc_step (c: FG.gcs) (k: erased nat) (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256})
  (fs: A.array U64.t) (#ws: erased (Seq.seq U64.t)) (vs: erased (list M.value))
  requires FG.crepg c Incremental (EX.pre k) ** A.pts_to fs ws **
           pure (ff_room /\ k < 7 /\ U64.v wz <= SZ.v c.tcap /\ L.length I.es_inc == 34 /\
                 ev I.es_inc k == EAlloc (U64.v wz) (U64.v tag) vs /\
                 Seq.length ws == U64.v wz /\ L.length vs == U64.v wz /\
                 (forall (i: nat). i < U64.v wz ==> Seq.index ws i == W.concv (L.index vs i)))
  ensures FG.crepg c Incremental (EX.pre (k + 1)) ** A.pts_to fs ws
{
  EX.allowed_pre k;
  EX.crem_pre k;
  EX.pre_step k;
  let o = FG.allocg c wz tag fs vs;
  rewrite (if o = 1UL then FG.crepg c Incremental (EX.pre k)
           else FG.crepg c Incremental (L.append (EX.pre k) [EAlloc (U64.v wz) (U64.v tag) vs]))
       as (FG.crepg c Incremental (EX.pre (k + 1)))
}

/// **`EWrite`** into A, the `k`-th event: the barrier, the table having room.
fn write_step (c: FG.gcs) (k: erased nat) (obj: obj_addr) (i: U64.t) (w: U64.t) (v: erased M.value)
  requires FG.crepg c Incremental (EX.pre k) **
           pure (ff_room /\ k < 7 /\ SZ.v c.tcap > 0 /\ L.length I.es_inc == 34 /\
                 ev I.es_inc k == EWrite (M.Major xA) (U64.v i) v /\
                 U64.v obj == Abs.pos xA + 8 /\ w == W.concv v)
  ensures FG.crepg c Incremental (EX.pre (k + 1))
{
  EX.allowed_pre k;
  EX.crem_pre k;
  EX.pre_step k;
  let ok = FG.writeg c obj i w #Incremental #(EX.pre k) (hide xA) v;
  rewrite (if ok then FG.crepg c Incremental (L.append (EX.pre k) [EWrite (M.Major xA) (U64.v i) v])
           else FG.crepg c Incremental (EX.pre k))
       as (FG.crepg c Incremental (EX.pre (k + 1)))
}

/// **`ERoots [A]`**, the seventh event.
ghost fn roots_step (c: FG.gcs)
  requires FG.crepg c Incremental (EX.pre 6) ** pure (ff_room /\ L.length I.es_inc == 34 /\ ev I.es_inc 6 == ERoots [I.vA])
  ensures FG.crepg c Incremental (EX.pre 7)
{
  EX.allowed_pre 6;
  EX.pre_step 6;
  FG.rootsg c [I.vA];
  rewrite (FG.crepg c Incremental (L.append (EX.pre 6) [ERoots [I.vA]]))
       as (FG.crepg c Incremental (EX.pre 7))
}

/// ---------------------------------------------------------------------------
/// A fresh state
/// ---------------------------------------------------------------------------

/// A fresh reference (a box, seen as a reference).
fn new_ref (#a: Type0) (x: a)
  returns r: R.ref a
  ensures R.pts_to r x
{
  let b = B.alloc x;
  B.to_ref_pts_to b;
  B.box_to_ref b
}

/// A fresh array (a vector, seen as an array).
fn new_arr (#a: Type0) (x: a) (n: SZ.t)
  returns arr: A.array a
  ensures A.pts_to arr (Seq.create (SZ.v n) x) ** pure (A.length arr == SZ.v n)
{
  let v = V.alloc x n;
  V.to_array_pts_to v;
  V.vec_to_array v
}

/// The table's capacity.
let tcap : (n: SZ.t{SZ.v n == 16}) = 16sz

/// **akhil's record and the table, freshly allocated, started**: the run
/// with no event.
fn fresh (_: unit)
  returns c: FG.gcs
  ensures FG.crepg c Incremental [] ** pure (SZ.v c.tcap == 16)
{
  let hsz = SZ.uint64_to_sizet heap_size_u64;
  let hd = new_arr 0uy hsz;
  let major : heap_t = { data = hd; size = hsz };
  rewrite (A.pts_to hd (Seq.create (SZ.v hsz) 0uy)) as (A.pts_to major.data (Seq.create heap_size 0uy));
  fold (is_heap major (Seq.create heap_size 0uy));
  let msz = SZ.uint64_to_sizet minor_heap_size_u64;
  let md = new_arr 0uy msz;
  let br = new_ref 0UL;
  let minor : minor_heap_t = { data = md; size = msz; bump_ref = br };
  rewrite (A.pts_to md (Seq.create (SZ.v msz) 0uy)) as (A.pts_to minor.data (Seq.create minor_heap_size 0uy));
  rewrite (R.pts_to br 0UL) as (R.pts_to minor.bump_ref 0UL);
  fold (is_minor minor (Seq.create minor_heap_size 0uy) 0UL);
  let fp = new_ref 0UL;
  let phr = new_ref ({ AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL });
  let sv = V.alloc 0UL 64sz;
  let stk = create_stack sv 64sz;
  let ovr = new_ref false;
  let cur = new_ref 0UL;
  let fld = new_ref 1UL;
  let rsc = new_ref 0UL;
  let mw = new_ref 0UL;
  let gh : GI.gen_heap_t = {
    GI.minor = minor; GI.major = major; GI.fp_ref = fp; GI.phase_ref = phr;
    GI.mark_stack = stk; GI.mark_overflow = ovr; GI.mark_cur = cur; GI.mark_field = fld;
    GI.mark_rescan = rsc; GI.mark_words = mw };
  rewrite (is_minor minor (Seq.create minor_heap_size 0uy) 0UL) as (is_minor gh.GI.minor (Seq.create minor_heap_size 0uy) 0UL);
  rewrite (is_heap major (Seq.create heap_size 0uy)) as (is_heap gh.GI.major (Seq.create heap_size 0uy));
  rewrite (R.pts_to fp 0UL) as (R.pts_to gh.GI.fp_ref 0UL);
  fold (GI.is_gen_heap gh (Seq.create minor_heap_size 0uy) 0UL (Seq.create heap_size 0uy) 0UL);
  rewrite (is_gray_stack stk (Seq.empty #obj_addr)) as (is_gray_stack gh.GI.mark_stack (Seq.empty #obj_addr));
  rewrite (R.pts_to ovr false) as (R.pts_to gh.GI.mark_overflow false);
  rewrite (R.pts_to cur 0UL) as (R.pts_to gh.GI.mark_cur 0UL);
  rewrite (R.pts_to fld 1UL) as (R.pts_to gh.GI.mark_field 1UL);
  rewrite (R.pts_to rsc 0UL) as (R.pts_to gh.GI.mark_rescan 0UL);
  rewrite (R.pts_to mw 0UL) as (R.pts_to gh.GI.mark_words 0UL);
  MS.mark_cache_empty (Seq.create heap_size 0uy) Ph.Idle;
  assert (pure (MS.no_pos == MSI.pos 0UL 1UL 0UL));
  fold (GI.mark_state gh (Seq.create heap_size 0uy) Ph.Idle MP.scan_none);
  rewrite (R.pts_to phr ({ AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL }))
       as (R.pts_to gh.GI.phase_ref ({ AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL }));
  let tb = new_arr 0UL tcap;
  let tn = new_ref 0sz;
  let c : FG.gcs = { FG.gh = gh; FG.tb = tb; FG.tcap = tcap; FG.tn = tn };
  rewrite (GI.is_gen_heap gh (Seq.create minor_heap_size 0uy) 0UL (Seq.create heap_size 0uy) 0UL)
       as (GI.is_gen_heap c.FG.gh (Seq.create minor_heap_size 0uy) 0UL (Seq.create heap_size 0uy) 0UL);
  rewrite (R.pts_to gh.GI.phase_ref ({ AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL }))
       as (R.pts_to c.FG.gh.GI.phase_ref ({ AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL }));
  rewrite (GI.mark_state gh (Seq.create heap_size 0uy) Ph.Idle MP.scan_none)
       as (GI.mark_state c.FG.gh (Seq.create heap_size 0uy) Ph.Idle MP.scan_none);
  rewrite (A.pts_to tb (Seq.create (SZ.v tcap) 0UL)) as (A.pts_to c.FG.tb (Seq.create (SZ.v tcap) 0UL));
  rewrite (R.pts_to tn 0sz) as (R.pts_to c.FG.tn 0sz);
  FG.initg c Incremental;
  c
}

/// ---------------------------------------------------------------------------
/// The example
/// ---------------------------------------------------------------------------

/// The run after the start: the seven events, a minor collection on the
/// empty nursery, the cycle's start.
let started_es : list event = L.append (L.append (EX.pre 7) [EMinor]) [EStart]

/// What the example ends with: the code's state represents the run, the
/// seven events then the start (`started`), or, if akhil's collection
/// reported a failed promotion, the seven events with the run ended; the
/// end theorems hold of it; after the seven events the run is not trivial;
/// the nursery's trusted conditions held where the start was called.
let ex_done (c: FG.gcs) (started: bool) : slprop =
  (if started then FG.crepg c Incremental started_es else FG.stoppedg c Incremental (EX.pre 7)) **
  pure (CE.end_ok CF.fc Incremental W.msize W.ywords (if started then started_es else EX.pre 7) /\
        EX.nontrivial (CF.xc (EX.pre 7)) /\ CE.ff_nursery_trusted (CF.xc (EX.pre 7)).w.cyng)

let ex_post (ok: bool) : slprop =
  if ok then (exists* (c: FG.gcs) (started: bool). ex_done c started) else emp

/// **The example**: when the heap has at least 32 words and the nursery at
/// least 4, the run above, on a fresh state.
fn ff_example (_: unit)
  returns ok: bool
  ensures ex_post ok
{
  if (32 <= W.msize && 4 <= W.ywords) {
    EX.evs ();
    obj_a ();
    let c = fresh ();
    pre0 ();
    rewrite (FG.crepg c Incremental []) as (FG.crepg c Incremental (EX.pre 0));
    // 0: A, its two fields the integer 1
    let va = V.alloc (W.concv I.i1) 2sz;
    V.to_array_pts_to va;
    words_a ();
    alloc_step c 0 2UL 0UL (V.vec_to_array va) (hide [I.i1; I.i1]);
    V.to_vec_pts_to va;
    V.free va;
    // 1: B, its field the integer 1
    let vb = V.alloc (W.concv I.i1) 1sz;
    V.to_array_pts_to vb;
    words_b ();
    alloc_step c 1 1UL 0UL (V.vec_to_array vb) (hide [I.i1]);
    V.to_vec_pts_to vb;
    V.free vb;
    // 2: C, its field B
    let vc = V.alloc (W.concv I.vB) 1sz;
    V.to_array_pts_to vc;
    words_c ();
    alloc_step c 2 1UL 0UL (V.vec_to_array vc) (hide [I.vB]);
    V.to_vec_pts_to vc;
    V.free vc;
    // 3: K, a closure with an infix header at K.1
    let vk = V.alloc (W.concv I.i1) 3sz;
    V.to_array_pts_to vk;
    let ak = V.vec_to_array vk;
    rewrite (A.pts_to (V.vec_to_array vk) (Seq.create (SZ.v 3sz) (W.concv I.i1)))
         as (A.pts_to ak (Seq.create 3 (W.concv I.i1)));
    ak.(1sz) <- W.concv I.iw;
    words_k ();
    alloc_step c 3 3UL 247UL ak (hide [I.i1; I.iw; I.i1]);
    rewrite (A.pts_to ak (Seq.upd (Seq.create 3 (W.concv I.i1)) 1 (W.concv I.iw)))
         as (A.pts_to (V.vec_to_array vk) (Seq.upd (Seq.create 3 (W.concv I.i1)) 1 (W.concv I.iw)));
    V.to_vec_pts_to vk;
    V.free vk;
    // 4: A.0 := B
    let oa : obj_addr = W.concv I.vA;
    write_step c 4 oa 0UL (W.concv I.vB) (hide I.vB);
    // 5: A.1 := the infix pointer into K
    write_step c 5 oa 1UL (W.concv I.vK2) (hide I.vK2);
    // 6: roots [A]
    roots_step c;
    CEI.ff_gen_end c;
    EX.nontrivial7 ();
    EX.start7 ();
    // the start (`startg`): a minor collection on the empty nursery, whose
    // trusted conditions hold, then the cycle's start on the roots [A]
    let vfa = V.alloc 0UL TM.fsz;
    V.to_array_pts_to vfa;
    let vq = V.alloc 0UL TM.fsz;
    V.to_array_pts_to vq;
    let q : AC2.larray U64.t FA.queue_size = V.vec_to_array vq;
    rewrite (A.pts_to (V.vec_to_array vq) (Seq.create (SZ.v TM.fsz) 0UL)) as (A.pts_to q (Seq.create (SZ.v TM.fsz) 0UL));
    let vyr = V.alloc 0UL 0sz;
    V.to_array_pts_to vyr;
    let vmr = V.alloc (W.concv I.vA) 1sz;
    V.to_array_pts_to vmr;
    empty0 ();
    let st = FG.startg c (V.vec_to_array vfa) q (V.vec_to_array vyr) 0sz (V.vec_to_array vmr) 1sz;
    with fv' qv'. assert (A.pts_to (V.vec_to_array vfa) fv' ** A.pts_to q qv');
    V.to_vec_pts_to vfa;
    V.free vfa;
    rewrite (A.pts_to q qv') as (A.pts_to (V.vec_to_array vq) qv');
    V.to_vec_pts_to vq;
    V.free vq;
    V.to_vec_pts_to vyr;
    V.free vyr;
    V.to_vec_pts_to vmr;
    V.free vmr;
    if st {
      rewrite (if st then FG.crepg c Incremental (L.append (L.append (EX.pre 7) [EMinor]) [EStart])
               else FG.stoppedg c Incremental (EX.pre 7))
           as (FG.crepg c Incremental started_es);
      CEI.ff_gen_end c;
      rewrite (FG.crepg c Incremental started_es)
           as (if true then FG.crepg c Incremental started_es else FG.stoppedg c Incremental (EX.pre 7));
      fold (ex_done c true);
      fold (ex_post true);
      true
    } else {
      rewrite (if st then FG.crepg c Incremental (L.append (L.append (EX.pre 7) [EMinor]) [EStart])
               else FG.stoppedg c Incremental (EX.pre 7))
           as (FG.stoppedg c Incremental (EX.pre 7));
      rewrite (FG.stoppedg c Incremental (EX.pre 7))
           as (if false then FG.crepg c Incremental started_es else FG.stoppedg c Incremental (EX.pre 7));
      fold (ex_done c false);
      fold (ex_post true);
      true
    }
  } else {
    fold (ex_post false);
    false
  }
}
