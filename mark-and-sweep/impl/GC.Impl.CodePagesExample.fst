/// ---------------------------------------------------------------------------
/// GC.Impl.CodePagesExample - a run of the pages code with a cycle, so the
/// end theorems are not vacuous for pages
/// ---------------------------------------------------------------------------
///
/// Design doc §18.15 (vacuity rule).  `pages_example` allocates a fresh pages
/// state (the heap, the page state, the nursery, the table, the mark
/// cells), starts it (`TopMark.init3`) and performs, through the wrappers,
/// the first seven events of the pages incremental witness run
/// (`PWIncB.es_inc`): A, B, C and K allocated and filled (`alloc3`),
/// A.0 := B and B.0 := an infix pointer into K (`write3`, the barrier),
/// roots [A] (`roots3`).  There the state is not trivial
/// (`CodePagesExample.nontrivial`): the root A, A, B and K reachable, C in
/// use and unreachable.  Then a whole cycle: the start (`start3`: `EMinor`
/// on the empty nursery, which does not fail, then `EStart`), one unbounded
/// mark slice (`slice3`), which ends marking and hands over to the sweep,
/// and sweep steps (`sweep3`) until `EEnd`.  At the end the code's state
/// represents the run, the run is idle again, and the end theorems hold of
/// it (`CodeEnd.pages_mark_end`): `gc_correct`'s conclusions, T1, and T2 for
/// its cycle.
///
/// The witness run needs at least 12 pages and a nursery of at least 4 words
/// (`PWPre.pw_room`); both sizes are the platform's, so the example tests
/// them and does nothing otherwise.

module GC.Impl.CodePagesExample

#lang-pulse

open Pulse.Lib.Pervasives
open GC.Spec.Base
open GC.Gen.Base
open GC.Gen.Impl.MinorHeap
open GC.Impl.Heap
open GC.Impl.Stack
open GC.Impl.Pages.State
open GC.Spec.Top.Run
open GC.Spec.Top.PWDesc
open GC.Spec.Top.PWPre

module U64 = FStar.UInt64
module U8 = FStar.UInt8
module SZ = FStar.SizeT
module R = Pulse.Lib.Reference
module A = Pulse.Lib.Array
module V = Pulse.Lib.Vec
module B = Pulse.Lib.Box
module Seq = FStar.Seq
module L = FStar.List.Tot
module M = GC.Spec.Top.Heap
module T = GC.Spec.Top.Iface
module W = GC.Spec.Top.Word
module Abs = GC.Spec.Top.Abs
module Ph = GC.Spec.Phase
module MP = GC.Spec.MarkPhase
module SB = GC.Spec.Base
module MS = GC.Gen.MarkState
module MSI = GC.Gen.Impl.MarkSlice
module CP = GC.Spec.Top.CodePages
module CE = GC.Spec.Top.CodeEnd
module PE = GC.Spec.Top.CodePagesExample
module PWA = GC.Spec.Top.PWAlloc
module IB = GC.Spec.Top.PWIncB
module IF = GC.Spec.Top.PWIncF
module PK = GC.Impl.Pages.TopMark
module CEI = GC.Impl.CodeEnd
module TM = GC.Impl.Pages.TopMinor
module FA = GC.Gen.ForwardingArray
module Own = GC.Spec.Top.CodePagesOwn

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The Fills' words
/// ---------------------------------------------------------------------------

#push-options "--fuel 4 --ifuel 2"
let words2 (u: M.value)
  : Lemma (L.length [u; u] == 2 /\
           (forall (i: nat). i < 2 ==> Seq.index (Seq.create 2 (W.concv u)) i == W.concv (L.index [u; u] i)))
  = ()

let words1 (u: M.value) (w: U64.t)
  : Lemma (requires w == W.concv u)
          (ensures L.length [u] == 1 /\
                   (forall (i: nat). i < 1 ==> Seq.index (Seq.create 1 w) i == W.concv (L.index [u] i)))
  = ()

let words_k (a b: M.value)
  : Lemma (L.length [a; b; a] == 3 /\ Seq.length (Seq.upd (Seq.create 3 (W.concv a)) 1 (W.concv b)) == 3 /\
           (forall (i: nat). i < 3 ==>
             Seq.index (Seq.upd (Seq.create 3 (W.concv a)) 1 (W.concv b)) i == W.concv (L.index [a; b; a] i)))
  = ()
#pop-options

/// The run with no event.
#push-options "--fuel 1"
let pre0 (_: unit) : Lemma (PE.pre 0 == []) = ()
#pop-options

/// The all-ones budget is unbounded.
let unb (_: unit) : Lemma (GC.Gen.Incremental.unbounded (U64.v 0xFFFFFFFFFFFFFFFFUL)) =
  assert_norm (pow2 64 - 1 == 0xFFFFFFFFFFFFFFFF)

/// A finished slice leaves the sweep.
let fin_sweeping (es: list event) (g2: SB.heap) (sp2: MP.scan_pos) (fin: bool)
  : Lemma (requires fin == true /\ (fin ==> T.Sweeping? (CP.xc (PK.slice_es es g2 sp2 fin)).ph))
          (ensures T.Sweeping? (CP.xc (PK.slice_es es g2 sp2 true)).ph)
  = ()

/// ---------------------------------------------------------------------------
/// One event of the witness run
/// ---------------------------------------------------------------------------

/// The run's good-run fact, from the representation.
ghost fn good_of (c: PK.pcs) (#sty: erased style) (#es: erased (list event))
  requires PK.crep3 c sty es
  ensures PK.crep3 c sty es ** pure (CP.good sty es)
{
  unfold PK.crep3;
  with d b tv n. assert (is_minor c.PK.mh d b ** A.pts_to c.PK.tb tv ** R.pts_to c.PK.tn n);
  fold (PK.crep3 c sty es)
}

/// **`EAlloc`**, the `k`-th event: the table has room (the remembered set is
/// empty), so the wrapper performs it; the result is the model's address's
/// word.
#push-options "--z3rlimit 40"
fn alloc_step (c: PK.pcs) (k: erased nat) (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256})
  (fs: A.array U64.t) (#ws: erased (Seq.seq U64.t)) (vs: erased (list M.value))
  requires PK.crep3 c Incremental (PE.pre k) ** A.pts_to fs ws **
           pure (pw_room /\ k < 7 /\ U64.v wz <= SZ.v c.PK.tcap /\ U64.v tag <> M.infix_tag /\
                 k < L.length (IB.es_inc ()) /\
                 ev (IB.es_inc ()) k == EAlloc (U64.v wz) (U64.v tag) vs /\
                 Seq.length ws == U64.v wz /\ L.length vs == U64.v wz /\
                 (forall (i: nat). i < U64.v wz ==> Seq.index ws i == W.concv (L.index vs i)))
  returns o: U64.t
  ensures PK.crep3 c Incremental (PE.pre (k + 1)) ** A.pts_to fs ws **
          pure (o == W.concv (M.VPtr (M.Major (PWA.aaddr (IF.atn k) (U64.v wz) (U64.v tag)))) /\ o =!= 0UL /\
                U64.v o + 8 * U64.v wz <= GC.Spec.Base.heap_size /\ U64.v o % 8 == 0)
{
  PE.allowed_pre k;
  PE.crem_pre k;
  PE.pre_step k;
  PE.succeeds_pre k;
  PE.xc_pre k;
  good_of c;
  PE.addr_of Incremental (PE.pre k) (U64.v wz) (U64.v tag) vs;
  let o = PK.alloc3 c wz tag fs vs;
  rewrite (if o = 1UL then PK.crep3 c Incremental (PE.pre k)
           else PK.crep3 c Incremental (L.append (PE.pre k) [EAlloc (U64.v wz) (U64.v tag) vs]))
       as (PK.crep3 c Incremental (PE.pre (k + 1)));
  o
}
#pop-options

/// **`EWrite`** into a major block, the `k`-th event: the barrier, the table
/// having room.
fn write_step (c: PK.pcs) (k: erased nat) (obj: obj_addr) (i: U64.t) (w: U64.t) (o: erased nat) (v: erased M.value)
  requires PK.crep3 c Incremental (PE.pre k) **
           pure (pw_room /\ k < 7 /\ SZ.v c.PK.tcap > 0 /\ k < L.length (IB.es_inc ()) /\
                 ev (IB.es_inc ()) k == EWrite (M.Major o) (U64.v i) v /\
                 U64.v obj == Abs.pos o + 8 /\ w == W.concv v)
  ensures PK.crep3 c Incremental (PE.pre (k + 1))
{
  PE.allowed_pre k;
  PE.crem_pre k;
  PE.pre_step k;
  let ok = PK.write3 c obj i w #Incremental #(PE.pre k) o v;
  rewrite (if ok then PK.crep3 c Incremental (L.append (PE.pre k) [EWrite (M.Major o) (U64.v i) v])
           else PK.crep3 c Incremental (PE.pre k))
       as (PK.crep3 c Incremental (PE.pre (k + 1)))
}

/// **`ERoots [A]`**, the seventh event.
ghost fn roots_step (c: PK.pcs)
  requires PK.crep3 c Incremental (PE.pre 6) **
           pure (pw_room /\ 6 < L.length (IB.es_inc ()) /\ ev (IB.es_inc ()) 6 == ERoots [vA ()])
  ensures PK.crep3 c Incremental (PE.pre 7)
{
  PE.allowed_pre 6;
  PE.pre_step 6;
  PK.roots3 c [vA ()];
  rewrite (PK.crep3 c Incremental (L.append (PE.pre 6) [ERoots [vA ()]]))
       as (PK.crep3 c Incremental (PE.pre 7))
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

/// An empty page record.
let prec0 : prec = { pcode = 0uy; parg = 0UL; sep = 0UL; pfree_head = 0UL; pnfree = 0UL; pnext = 0UL }

/// **A fresh pages state, started**: the run with no event; `false` when
/// there is no page (the state is then dropped).
fn fresh (_: unit)
  returns r: (bool & PK.pcs)
  ensures (if fst r then PK.crep3 (snd r) Incremental [] ** pure (SZ.v (snd r).PK.tcap == 16) else emp)
{
  let hsz = SZ.uint64_to_sizet heap_size_u64;
  let hd = new_arr 0uy hsz;
  let major : heap_t = { data = hd; size = hsz };
  rewrite (A.pts_to hd (Seq.create (SZ.v hsz) 0uy)) as (A.pts_to major.data (Seq.create heap_size 0uy));
  fold (is_heap major (Seq.create heap_size 0uy));
  let np = SZ.uint64_to_sizet (n_pages_u64 ());
  let tpm = new_arr prec0 np;
  let wl = SZ.uint64_to_sizet (w_len_u64 ());
  let tw = new_arr 0UL wl;
  let t : pstate_t = { tpm = tpm; tw = tw };
  rewrite (A.pts_to tpm (Seq.create (SZ.v np) prec0)) as (A.pts_to t.tpm (Seq.create (SZ.v np) prec0));
  rewrite (A.pts_to tw (Seq.create (SZ.v wl) 0UL)) as (A.pts_to t.tw (Seq.create (SZ.v wl) 0UL));
  fold (pages_raw t);
  let pr = new_ref 0uy;
  let cr = new_ref 0UL;
  let msz = SZ.uint64_to_sizet minor_heap_size_u64;
  let md = new_arr 0uy msz;
  let br = new_ref 0UL;
  let minor : minor_heap_t = { data = md; size = msz; bump_ref = br };
  rewrite (A.pts_to md (Seq.create (SZ.v msz) 0uy)) as (A.pts_to minor.data (Seq.create minor_heap_size 0uy));
  rewrite (R.pts_to br 0UL) as (R.pts_to minor.bump_ref 0UL);
  fold (is_minor minor (Seq.create minor_heap_size 0uy) 0UL);
  let tb = new_arr 0UL tcap;
  let tn = new_ref 0sz;
  let sv = V.alloc 0UL 64sz;
  let stk = create_stack sv 64sz;
  let ovr = new_ref false;
  let cur = new_ref 0UL;
  let fld = new_ref 1UL;
  let rsc = new_ref 0UL;
  let mw = new_ref 0UL;
  let c : PK.pcs = { PK.heap = major; PK.t = t; PK.pr = pr; PK.cr = cr; PK.mh = minor; PK.tb = tb;
                     PK.tcap = tcap; PK.tn = tn; PK.stk = stk; PK.ovr = ovr; PK.mcur = cur; PK.mfld = fld;
                     PK.mrc = rsc; PK.mwr = mw };
  rewrite (is_heap major (Seq.create heap_size 0uy)) as (is_heap c.PK.heap (Seq.create heap_size 0uy));
  rewrite (pages_raw t) as (pages_raw c.PK.t);
  rewrite (R.pts_to pr 0uy) as (R.pts_to c.PK.pr 0uy);
  rewrite (R.pts_to cr 0UL) as (R.pts_to c.PK.cr 0UL);
  rewrite (is_minor minor (Seq.create minor_heap_size 0uy) 0UL) as (is_minor c.PK.mh (Seq.create minor_heap_size 0uy) 0UL);
  rewrite (A.pts_to tb (Seq.create (SZ.v tcap) 0UL)) as (A.pts_to c.PK.tb (Seq.create (SZ.v tcap) 0UL));
  rewrite (R.pts_to tn 0sz) as (R.pts_to c.PK.tn 0sz);
  rewrite (is_gray_stack stk (Seq.empty #obj_addr)) as (is_gray_stack c.PK.stk (Seq.empty #obj_addr));
  rewrite (R.pts_to ovr false) as (R.pts_to c.PK.ovr false);
  rewrite (R.pts_to cur 0UL) as (R.pts_to c.PK.mcur 0UL);
  rewrite (R.pts_to fld 1UL) as (R.pts_to c.PK.mfld 1UL);
  rewrite (R.pts_to rsc 0UL) as (R.pts_to c.PK.mrc 0UL);
  rewrite (R.pts_to mw 0UL) as (R.pts_to c.PK.mwr 0UL);
  MS.mark_cache_empty (Seq.create heap_size 0uy) Ph.Idle;
  assert (pure (MS.no_pos == MSI.pos 0UL 1UL 0UL));
  fold (PK.mstate c (Seq.create heap_size 0uy) Ph.Idle MP.scan_none);
  let ok = PK.init3 c Incremental;
  if ok {
    rewrite (if ok then PK.crep3 c Incremental []
             else is_heap c.PK.heap (Seq.create heap_size 0uy) ** pages_raw c.PK.t ** R.pts_to c.PK.pr 0uy **
                  R.pts_to c.PK.cr 0UL ** is_minor c.PK.mh (Seq.create minor_heap_size 0uy) 0UL **
                  A.pts_to c.PK.tb (Seq.create (SZ.v tcap) 0UL) ** R.pts_to c.PK.tn 0sz **
                  PK.mstate c (Seq.create heap_size 0uy) Ph.Idle MP.scan_none)
         as (PK.crep3 c Incremental []);
    rewrite (PK.crep3 c Incremental [] ** pure (SZ.v c.PK.tcap == 16))
         as (if fst (true, c) then PK.crep3 (snd (true, c)) Incremental [] ** pure (SZ.v (snd (true, c)).PK.tcap == 16) else emp);
    (true, c)
  } else {
    drop_ (if ok then PK.crep3 c Incremental []
           else is_heap c.PK.heap (Seq.create heap_size 0uy) ** pages_raw c.PK.t ** R.pts_to c.PK.pr 0uy **
                R.pts_to c.PK.cr 0UL ** is_minor c.PK.mh (Seq.create minor_heap_size 0uy) 0UL **
                A.pts_to c.PK.tb (Seq.create (SZ.v tcap) 0UL) ** R.pts_to c.PK.tn 0sz **
                PK.mstate c (Seq.create heap_size 0uy) Ph.Idle MP.scan_none);
    rewrite emp as (if fst (false, c) then PK.crep3 (snd (false, c)) Incremental [] ** pure (SZ.v (snd (false, c)).PK.tcap == 16) else emp);
    (false, c)
  }
}

/// ---------------------------------------------------------------------------
/// The example
/// ---------------------------------------------------------------------------

/// The run after the start: the seven events, a minor collection on the
/// empty nursery, the cycle's start.
let started_es () : GTot (list event) = L.append (L.append (PE.pre 7) [EMinor]) [EStart]

/// What the example ends with: the code's state represents a run that is
/// the seven events, the start, then the rest of the cycle up to its end
/// (idle again, with a hand-over on the way); the end theorems hold of it;
/// after the seven events the run is not trivial.
let ex_done (c: PK.pcs) : slprop =
  exists* (rest: list event).
    PK.crep3 c Incremental (L.append (started_es ()) rest) **
    pure (CE.end_ok CP.pc Incremental W.msize W.ywords (L.append (started_es ()) rest) /\
          L.memP EHandover rest /\ T.Idle? (CP.xc (L.append (started_es ()) rest)).ph /\
          PE.nontrivial (CP.xc (PE.pre 7)))

let ex_post (ok: bool) : slprop =
  if ok then (exists* (c: PK.pcs). ex_done c) else emp

/// The events after the start: the slice's (its moves, when it made some),
/// the hand-over, then the sweep's.
let rest_of (es: list event) (g2: SB.heap) (sp2: MP.scan_pos) (tl: list event) : GTot (list event) =
  let mvs = GC.Spec.Top.CodePagesMark.slice_mvs es g2 sp2 in
  L.append (L.append (if Cons? mvs then [ESlice mvs] else []) [EHandover]) tl

#push-options "--fuel 2 --ifuel 2"
let rest_eq (es: list event) (g2: SB.heap) (sp2: MP.scan_pos) (tl: list event)
  : Lemma (L.append (PK.slice_es es g2 sp2 true) tl == L.append es (rest_of es g2 sp2 tl) /\
           L.memP EHandover (rest_of es g2 sp2 tl))
  = let mvs = GC.Spec.Top.CodePagesMark.slice_mvs es g2 sp2 in
    let a = if Cons? mvs then [ESlice mvs] else [] in
    L.append_l_nil es;
    L.append_assoc es a [EHandover];
    L.append_assoc es (L.append a [EHandover]) tl;
    L.append_memP a [EHandover] EHandover;
    L.append_memP (L.append a [EHandover]) tl EHandover
#pop-options

/// The sweep, step by step, until its end: each step moves the cursor past
/// a unit, so after `n_pages` steps the sweep is done and one more call
/// ends it.
#push-options "--z3rlimit 40"
fn sweep_all (c: PK.pcs) (#es0: erased (list event))
  requires PK.crep3 c Incremental es0 ** pure (T.Sweeping? (CP.xc es0).ph)
  ensures exists* (tl: list event). PK.crep3 c Incremental (L.append es0 tl) **
          pure (T.Idle? (CP.xc (L.append es0 tl)).ph)
{
  L.append_l_nil (reveal es0);
  rewrite (PK.crep3 c Incremental es0) as (PK.crep3 c Incremental (L.append es0 []));
  let np = n_pages_u64 ();
  GC.Impl.Pages.State.n_pages_small ();
  let mut go = true;
  let mut i = 0UL;
  while (!go && U64.lte !i np)
    invariant exists* (g: bool) (vi: U64.t) (tl: list event).
      R.pts_to go g ** R.pts_to i vi ** PK.crep3 c Incremental (L.append es0 tl) **
      pure (U64.v vi <= GC.Spec.Pages.Layout.n_pages + 1 /\
            (g ==> T.Sweeping? (CP.xc (L.append es0 tl)).ph /\ PE.scur (CP.xc (L.append es0 tl)) >= U64.v vi) /\
            (not g ==> T.Idle? (CP.xc (L.append es0 tl)).ph))
    decreases (GC.Spec.Pages.Layout.n_pages + 1 - U64.v !i)
  {
    with tl. assert (PK.crep3 c Incremental (L.append es0 tl));
    let vi = !i;
    good_of c;
    let more = PK.sweep3 c;
    good_of c;
    PE.sweep_moves Incremental (L.append es0 tl) more;
    L.append_assoc es0 tl [if more then ESweep else EEnd];
    rewrite (PK.crep3 c Incremental (L.append (L.append es0 tl) [if more then ESweep else EEnd]))
         as (PK.crep3 c Incremental (L.append es0 (L.append tl [if more then ESweep else EEnd])));
    go := more;
    i := U64.add vi 1UL
  };
  let g = !go;
  if g {
    with tl. assert (PK.crep3 c Incremental (L.append es0 tl));
    good_of c;
    let more = PK.sweep3 c;
    good_of c;
    PE.sweep_moves Incremental (L.append es0 tl) more;
    L.append_assoc es0 tl [if more then ESweep else EEnd];
    rewrite (PK.crep3 c Incremental (L.append (L.append es0 tl) [if more then ESweep else EEnd]))
         as (PK.crep3 c Incremental (L.append es0 (L.append tl [if more then ESweep else EEnd])))
  } else {
    ()
  }
}
#pop-options

/// **The example**: when there are at least 12 pages and the nursery has at
/// least 4 words, the run above, on a fresh state.
#push-options "--z3rlimit 40"
fn pages_example (_: unit)
  returns ok: bool
  ensures ex_post ok
{
  if (U64.lte 12UL (n_pages_u64 ()) && 4 <= W.ywords) {
    PE.evs ();
    let r = fresh ();
    let st = fst r;
    let c = snd r;
    if st {
      rewrite (if fst r then PK.crep3 (snd r) Incremental [] ** pure (SZ.v (snd r).PK.tcap == 16) else emp)
           as (PK.crep3 c Incremental [] ** pure (SZ.v c.PK.tcap == 16));
      pre0 ();
      rewrite (PK.crep3 c Incremental []) as (PK.crep3 c Incremental (PE.pre 0));
      PE.at_x ();
      // 0: A, its two fields the integer 1
      let va = V.alloc (W.concv i1) 2sz;
      V.to_array_pts_to va;
      words2 i1;
      let oa = alloc_step c 0 2UL 0UL (V.vec_to_array va) (hide [i1; i1]);
      V.to_vec_pts_to va;
      V.free va;
      // 1: B, its field the integer 1
      let vb = V.alloc (W.concv i1) 1sz;
      V.to_array_pts_to vb;
      words1 i1 (W.concv i1);
      let ob = alloc_step c 1 1UL 0UL (V.vec_to_array vb) (hide [i1]);
      V.to_vec_pts_to vb;
      V.free vb;
      // 2: C, its field B
      let vc = V.alloc ob 1sz;
      V.to_array_pts_to vc;
      words1 (vB ()) ob;
      let _oc = alloc_step c 2 1UL 0UL (V.vec_to_array vc) (hide [vB ()]);
      V.to_vec_pts_to vc;
      V.free vc;
      // 3: K, a closure with an infix header at K.1
      let vk = V.alloc (W.concv i1) 3sz;
      V.to_array_pts_to vk;
      let ak = V.vec_to_array vk;
      rewrite (A.pts_to (V.vec_to_array vk) (Seq.create (SZ.v 3sz) (W.concv i1)))
           as (A.pts_to ak (Seq.create 3 (W.concv i1)));
      ak.(1sz) <- W.concv iw;
      words_k i1 iw;
      let ok = alloc_step c 3 3UL 247UL ak (hide [i1; iw; i1]);
      rewrite (A.pts_to ak (Seq.upd (Seq.create 3 (W.concv i1)) 1 (W.concv iw)))
           as (A.pts_to (V.vec_to_array vk) (Seq.upd (Seq.create 3 (W.concv i1)) 1 (W.concv iw)));
      V.to_vec_pts_to vk;
      V.free vk;
      // 4: A.0 := B
      PE.ptr_word (xA ()) oa;
      PE.ptr_word (xB ()) ob;
      let oa' : obj_addr = oa;
      write_step c 4 oa' 0UL ob (hide (xA ())) (hide (vB ()));
      // 5: B.0 := the infix pointer into K
      PE.k2_word ok;
      let ob' : obj_addr = ob;
      write_step c 5 ob' 0UL (U64.add ok 16UL) (hide (xB ())) (hide (vK2 ()));
      // 6: roots [A]
      roots_step c;
      PE.nontrivial7 ();
      PE.start7 ();
      PE.mr_ok7 oa;
      // the start (`start3`): a minor collection on the empty nursery, which
      // does not fail, then the cycle's start on the roots [A]
      let vfa = V.alloc 0UL TM.fsz;
      V.to_array_pts_to vfa;
      let vq = V.alloc 0UL TM.fsz;
      V.to_array_pts_to vq;
      let vyr = V.alloc 0UL 0sz;
      V.to_array_pts_to vyr;
      let vmr = V.alloc oa 1sz;
      V.to_array_pts_to vmr;
      assert (pure (Seq.equal (Seq.create 0 0UL) Seq.empty));
      let started = PK.start3 c (V.vec_to_array vfa) (V.vec_to_array vq) (V.vec_to_array vyr) 0sz
                      (V.vec_to_array vmr) 1sz;
      with fv' qv'. assert (A.pts_to (V.vec_to_array vfa) fv' ** A.pts_to (V.vec_to_array vq) qv');
      V.to_vec_pts_to vfa;
      V.free vfa;
      V.to_vec_pts_to vq;
      V.free vq;
      V.to_vec_pts_to vyr;
      V.free vyr;
      V.to_vec_pts_to vmr;
      V.free vmr;
      rewrite (if started then PK.crep3 c Incremental (L.append (L.append (PE.pre 7) [EMinor]) [EStart])
               else PK.stopped3 c Incremental (L.append (PE.pre 7) [EMinor]))
           as (PK.crep3 c Incremental (started_es ()));
      // one unbounded slice: marking ends, the hand-over
      let fin = PK.slice3 c 0xFFFFFFFFFFFFFFFFUL;
      with g2 sp2. assert (PK.crep3 c Incremental (PK.slice_es (started_es ()) g2 sp2 fin));
      unb ();
      assert (pure (fin == true));
      fin_sweeping (started_es ()) g2 sp2 fin;
      rewrite (PK.crep3 c Incremental (PK.slice_es (started_es ()) g2 sp2 fin))
           as (PK.crep3 c Incremental (PK.slice_es (started_es ()) g2 sp2 true));
      L.append_l_nil (started_es ());
      // the sweep, to its end
      sweep_all c;
      with tl. assert (PK.crep3 c Incremental (L.append (PK.slice_es (started_es ()) g2 sp2 true) tl));
      rest_eq (started_es ()) g2 sp2 tl;
      let rest : erased (list event) = rest_of (started_es ()) g2 sp2 tl;
      rewrite (PK.crep3 c Incremental (L.append (PK.slice_es (started_es ()) g2 sp2 true) tl))
           as (PK.crep3 c Incremental (L.append (started_es ()) rest));
      CEI.pages_mark_end c;
      fold (ex_done c);
      fold (ex_post true);
      true
    } else {
      rewrite (if fst r then PK.crep3 (snd r) Incremental [] ** pure (SZ.v (snd r).PK.tcap == 16) else emp)
           as emp;
      fold (ex_post false);
      false
    }
  } else {
    fold (ex_post false);
    false
  }
}
#pop-options
