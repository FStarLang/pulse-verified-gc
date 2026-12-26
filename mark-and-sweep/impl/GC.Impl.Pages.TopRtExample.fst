/// ---------------------------------------------------------------------------
/// GC.Impl.Pages.TopRtExample - a run of the runtime's pages wrappers, so
/// their contracts are not vacuous
/// ---------------------------------------------------------------------------
///
/// Design doc §18.22 (vacuity rule).  `toprt_example` starts a fresh pages
/// state on a zero heap, as the runtime does (`fresh_rt`, through
/// `TopRt.init_rt`), and performs, through the runtime's
/// wrappers (`GC.Impl.Pages.TopRt`), the first seven events of the pages
/// incremental witness run (`PWIncB.es_inc`):
///   - A = [1; 1], B = [1] and C = [B] allocated with a constant Fill
///     (`alloc_rt`); K, a closure with an infix header, by `alloc3`;
///   - the table moved from 16 to 32 words (`grow_rt`);
///   - A.0 := B by `write3`, the barrier given the block; B.0 := an infix
///     pointer into K by `write3s`, the barrier given the slot; roots [A];
/// then a whole cycle at once (`full_rt`: the start, one unbounded slice,
/// the sweep to its end by `sweep_rt`), which does not fail (the nursery is
/// empty).  Then a cycle step by step, with, in each phase, the program's
/// roots dropped, a young block holding 1 allocated (`yalloc3`), and a
/// minor collection with that block as its one young root (`minor_rt`,
/// `young_minor`): marking (after `start3`), sweeping (after an unbounded
/// `slice3`), and idle (after `sweep_rt` with a budget above the number of
/// pages).  A collection that promotes a block needs a major allocation,
/// which the model does not promise here, so from the first of them on the
/// run goes on only while each collection succeeds; when all do, the
/// result is true and the code's state represents an idle run.
///
/// `write3s` runs on three reachable states (model side:
/// `GC.Spec.WriteSlotPagesExample`): above, idle, the fast path; in
/// `slot_marking`, while marking, a white block to darken; in
/// `slot_remembered`, a young block stored, the slot appended to the table.
/// `slot_marking` is reached whenever `init_rt` returns true, and
/// `slot_remembered` when `yalloc3` had room too; neither contract promises
/// it.  The end theorems hold of both runs (`CodeEnd.pages_mark_end`).
///
/// The witness run needs at least 12 pages and a nursery of at least 4
/// words (`PWPre.pw_room`); both sizes are the platform's, so the example
/// tests them and does nothing otherwise.

module GC.Impl.Pages.TopRtExample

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
module Seq = FStar.Seq
module L = FStar.List.Tot
module M = GC.Spec.Top.Heap
module T = GC.Spec.Top.Iface
module W = GC.Spec.Top.Word
module Abs = GC.Spec.Top.Abs
module SB = GC.Spec.Base
module MP = GC.Spec.MarkPhase
module CP = GC.Spec.Top.CodePages
module CR = GC.Spec.Top.CodeRun
module PE = GC.Spec.Top.CodePagesExample
module PWA = GC.Spec.Top.PWAlloc
module IB = GC.Spec.Top.PWIncB
module IF = GC.Spec.Top.PWIncF
module Own = GC.Spec.Top.CodePagesOwn
module LV = GC.Spec.Top.PagesLive
module Y = GC.Spec.Top.Young
module PX = GC.Spec.Top.PagesRtExample
module PK = GC.Impl.Pages.TopMark
module RT = GC.Impl.Pages.TopRt
module CPE = GC.Impl.CodePagesExample
module TM = GC.Impl.Pages.TopMinor
module FA = GC.Gen.ForwardingArray
module PAl = GC.Spec.Top.PagesAlloc
module Ph = GC.Spec.Phase
module MS = GC.Gen.MarkState
module MSI = GC.Gen.Impl.MarkSlice
module CE = GC.Spec.Top.CodeEnd
module CEI = GC.Impl.CodeEnd
module WS = GC.Spec.WriteSlotPagesExample
module WTE = GC.Spec.WriteTableExample

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The run's facts
/// ---------------------------------------------------------------------------

/// The run is good and has not stopped (opaque, so that a Pulse context
/// holding several of them does not unfold the runs).
[@@"opaque_to_smt"]
let gd (es: list event) : prop = CP.good Incremental es /\ (CP.xc es).stopped == false

let gd_elim (es: list event) : Lemma (requires gd es) (ensures CP.good Incremental es /\ (CP.xc es).stopped == false)
  = reveal_opaque (`%gd) (gd es)

ghost fn facts_of (c: PK.pcs) (#es: erased (list event))
  requires PK.crep3 c Incremental es
  ensures PK.crep3 c Incremental es ** pure (gd es)
{
  unfold PK.crep3;
  with d b tv n. assert (is_minor c.PK.mh d b ** A.pts_to c.PK.tb tv ** R.pts_to c.PK.tn n);
  reveal_opaque (`%gd) (gd es);
  fold (PK.crep3 c Incremental es)
}

/// After `ERoots []`: no roots, the phase kept (opaque, as `gd`).
[@@"opaque_to_smt"]
let dropped (es: list event) : prop =
  (CP.xc (L.append es [ERoots []])).w.croots == [] /\
  (CP.xc (L.append es [ERoots []])).ph == (CP.xc es).ph

/// `ERoots []` is allowed, and leaves no roots in the same phase.
let drop_lemma (es: list event)
  : Lemma (requires gd es)
          (ensures CR.allowed CP.pc Incremental (CP.xc es) (ERoots []) /\
                   (gd (L.append es [ERoots []]) ==> dropped es))
  = gd_elim es;
    PX.nil_allowed es;
    let step_ok () : Lemma (requires gd (L.append es [ERoots []])) (ensures dropped es)
      = gd_elim (L.append es [ERoots []]);
        PX.last_step Incremental es (ERoots []);
        reveal_opaque (`%dropped) (dropped es) in
    FStar.Classical.move_requires step_ok ()

/// What the code needs of `dropped`: no roots after it, the phase kept.
let dropped_roots (es: list event)
  : Lemma (requires dropped es)
          (ensures (CP.xc (L.append es [ERoots []])).w.croots == [] /\
                   (CP.xc (L.append es [ERoots []])).ph == (CP.xc es).ph)
  = reveal_opaque (`%dropped) (dropped es)

/// **`ERoots []`**: the program drops its roots.
ghost fn drop_roots (c: PK.pcs) (#es: erased (list event))
  requires PK.crep3 c Incremental es
  ensures PK.crep3 c Incremental (L.append es [ERoots []]) ** pure (dropped es)
{
  facts_of c;
  drop_lemma es;
  PK.roots3 c [];
  facts_of c
}

/// The young allocation of the example is the program's to make.
let yalloc_lemma (es: list event)
  : Lemma (requires gd es) (ensures style_ok Incremental (CP.xc es) PX.ey /\ mutator_ok (CP.xc es) PX.ey)
  = gd_elim es; PX.yalloc_ok es

/// ---------------------------------------------------------------------------
/// The first seven events
/// ---------------------------------------------------------------------------

/// The constant Fills of the witness's first three blocks.
#push-options "--fuel 3"
let rep_eqs (_: unit) : Lemma (RT.rep 2 i1 == [i1; i1] /\ RT.rep 1 i1 == [i1] /\ RT.rep 1 (vB ()) == [vB ()]) = ()
#pop-options

/// A major pointer's word is not a young pointer.
let major_not_young (a: nat) (o: U64.t)
  : Lemma (requires o == W.concv (M.VPtr (M.Major a)) /\ o =!= 0UL) (ensures not (W.is_young_w o))
  = W.base_facts ()

/// The integer 1's word is not a young pointer.
let one_not_young (_: unit) : Lemma (W.concv i1 == 1UL /\ not (W.is_young_w (W.concv i1))) = ()

/// **`EAlloc` with a constant Fill**, the `k`-th event, by `alloc_rt`: the
/// result is the model's address's word.
#push-options "--z3rlimit 40"
fn alloc_rt_step (c: PK.pcs) (k: erased nat) (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256})
  (w: U64.t) (v: erased M.value)
  requires PK.crep3 c Incremental (PE.pre k) **
           pure (pw_room /\ k < 7 /\ U64.v tag <> M.infix_tag /\ k < L.length (IB.es_inc ()) /\
                 ev (IB.es_inc ()) k == RT.ealloc (U64.v wz) (U64.v tag) v /\
                 w == W.concv v /\ not (W.is_young_w w))
  returns o: U64.t
  ensures PK.crep3 c Incremental (PE.pre (k + 1)) **
          pure (o == W.concv (M.VPtr (M.Major (PWA.aaddr (IF.atn k) (U64.v wz) (U64.v tag)))) /\ o =!= 0UL /\
                U64.v o + 8 * U64.v wz <= SB.heap_size /\ U64.v o % 8 == 0)
{
  PE.allowed_pre k;
  PE.crem_pre k;
  PE.pre_step k;
  PE.succeeds_pre k;
  PE.xc_pre k;
  RT.good_of c;
  PE.addr_of Incremental (PE.pre k) (U64.v wz) (U64.v tag) (RT.rep (U64.v wz) v);
  let o = RT.alloc_rt c wz tag w v;
  rewrite (PK.crep3 c Incremental (L.append (PE.pre k) [RT.ealloc (U64.v wz) (U64.v tag) v]))
       as (PK.crep3 c Incremental (PE.pre (k + 1)));
  o
}
#pop-options

/// ---------------------------------------------------------------------------
/// A minor collection with one young root
/// ---------------------------------------------------------------------------

/// The events: the roots dropped, a young block holding 1.
let ymin (es: list event) : GTot (list event) = L.append (L.append es [ERoots []]) [PX.ey]

/// After them: the promotion's one young root, 8 below the bump pointer
/// `b`; the phase kept.
#push-options "--z3rlimit 40"
let ymin_facts (es: list event) (b: U64.t)
  : Lemma (requires dropped es /\ gd (L.append es [ERoots []]) /\ gd (ymin es) /\
                    (CP.xc (ymin es)).w.cyng.GC.Gen.MinorHeap.bump == b)
          (ensures U64.v b >= 16 /\
                   LV.yroots (Y.ycabs (CP.xc (ymin es)).w.cyng) (CP.xc (ymin es)).w.croots == Seq.create 1 (U64.sub b 8UL) /\
                   Own.kof (ymin es) == 1 /\
                   (CP.xc (ymin es)).ph == (CP.xc es).ph)
  = reveal_opaque (`%dropped) (dropped es);
    gd_elim (L.append es [ERoots []]);
    gd_elim (ymin es);
    PX.yroot_word (L.append es [ERoots []]) b;
    PX.last_step Incremental (L.append es [ERoots []]) PX.ey
#pop-options

/// A fresh array (a vector, seen as an array).
fn new_arr (#a: Type0) (x: a) (n: SZ.t)
  returns arr: V.vec a
  ensures A.pts_to (V.vec_to_array arr) (Seq.create (SZ.v n) x) ** pure (V.is_full_vec arr)
{
  let v = V.alloc x n;
  V.to_array_pts_to v;
  v
}

/// Free it.
fn free_arr (#a: Type0) (v: V.vec a)
  requires (exists* (s: Seq.seq a). A.pts_to (V.vec_to_array v) s) ** pure (V.is_full_vec v)
  ensures emp
{
  V.to_vec_pts_to v;
  V.free v
}

/// The bump pointer of the nursery, as the run's configuration has it.
fn read_bump (c: PK.pcs) (#es: erased (list event))
  requires PK.crep3 c Incremental es
  returns b: U64.t
  ensures PK.crep3 c Incremental es ** pure ((CP.xc es).w.cyng.GC.Gen.MinorHeap.bump == b)
{
  unfold PK.crep3;
  with d b tv n. assert (is_minor c.PK.mh d b ** A.pts_to c.PK.tb tv ** R.pts_to c.PK.tn n);
  unfold is_minor;
  let bv = !c.PK.mh.bump_ref;
  fold (is_minor c.PK.mh d b);
  fold (PK.crep3 c Incremental es);
  bv
}

/// What the minor collection leaves: the run after it, in the same phase.
let ymin_post (c: PK.pcs) (es: list event) (ok: bool) : slprop =
  if ok then PK.crep3 c Incremental (L.append (ymin es) [EMinor]) **
             pure ((CP.xc (L.append (ymin es) [EMinor])).ph == (CP.xc es).ph /\ Own.kof (ymin es) == 1)
  else emp

/// **A minor collection with one young root** (`minor_rt`), in any phase:
/// the roots dropped, a young block holding 1 allocated, then the
/// collection, whose young roots are that block alone (`Own.kof` is 1).
/// False when the nursery has no room or the collection fails.
#push-options "--z3rlimit 40"
fn young_minor (c: PK.pcs) (#es: erased (list event))
  requires PK.crep3 c Incremental es ** pure (SZ.v c.PK.tcap <= 1024)
  returns ok: bool
  ensures ymin_post c es ok
{
  drop_roots c;
  facts_of c;
  yalloc_lemma (L.append es [ERoots []]);
  let vf = new_arr (W.concv i1) 1sz;
  CPE.words1 i1 (W.concv i1);
  let o = PK.yalloc3 c 1UL 0UL (V.vec_to_array vf) (hide [i1]);
  free_arr vf;
  if (o = 0UL) {
    drop_ (PK.crep3 c Incremental (L.append es [ERoots []]));
    fold (ymin_post c es false);
    false
  } else {
    rewrite (PK.crep3 c Incremental (L.append (L.append es [ERoots []]) [EYoungAlloc 1 0 [i1]]))
         as (PK.crep3 c Incremental (ymin es));
    facts_of c;
    let b = read_bump c;
    ymin_facts es b;
    let yb : U64.t = U64.sub b 8UL;
    let vy = new_arr #U64.t yb 1sz;
    let vfa = new_arr #U64.t 0UL TM.fsz;
    let vq = new_arr #U64.t 0UL TM.fsz;
    let ok = RT.minor_rt c (V.vec_to_array vfa) (V.vec_to_array vq) (V.vec_to_array vy) 1sz (hide Seq.empty);
    free_arr vfa;
    free_arr vq;
    free_arr vy;
    if ok {
      rewrite (if ok then PK.crep3 c Incremental (L.append (ymin es) [EMinor])
               else PK.stopped3 c Incremental (L.append (ymin es) [EMinor]))
           as (PK.crep3 c Incremental (L.append (ymin es) [EMinor]));
      fold (ymin_post c es true);
      true
    } else {
      rewrite (if ok then PK.crep3 c Incremental (L.append (ymin es) [EMinor])
               else PK.stopped3 c Incremental (L.append (ymin es) [EMinor]))
           as (PK.stopped3 c Incremental (L.append (ymin es) [EMinor]));
      drop_ (PK.stopped3 c Incremental (L.append (ymin es) [EMinor]));
      fold (ymin_post c es false);
      false
    }
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// A fresh state, started on a zero heap
/// ---------------------------------------------------------------------------

/// **A fresh pages state, started by `init_rt`** on a zero heap (as the
/// runtime starts it, on its `calloc`'d heap): the run with no event;
/// `false` when there is no page (the state is then dropped).
fn fresh_rt (_: unit)
  returns r: (bool & PK.pcs)
  ensures (if fst r then PK.crep3 (snd r) Incremental [] ** pure (SZ.v (snd r).PK.tcap == 16) else emp)
{
  let hsz = SZ.uint64_to_sizet heap_size_u64;
  let hd = CPE.new_arr 0uy hsz;
  let major : heap_t = { data = hd; size = hsz };
  rewrite (A.pts_to hd (Seq.create (SZ.v hsz) 0uy)) as (A.pts_to major.data PAl.zero_heap);
  fold (is_heap major PAl.zero_heap);
  let np = SZ.uint64_to_sizet (n_pages_u64 ());
  let tpm = CPE.new_arr CPE.prec0 np;
  let wl = SZ.uint64_to_sizet (w_len_u64 ());
  let tw = CPE.new_arr 0UL wl;
  let t : pstate_t = { tpm = tpm; tw = tw };
  rewrite (A.pts_to tpm (Seq.create (SZ.v np) CPE.prec0)) as (A.pts_to t.tpm (Seq.create (SZ.v np) CPE.prec0));
  rewrite (A.pts_to tw (Seq.create (SZ.v wl) 0UL)) as (A.pts_to t.tw (Seq.create (SZ.v wl) 0UL));
  fold (pages_raw t);
  let pr = CPE.new_ref 0uy;
  let cr = CPE.new_ref 0UL;
  let msz = SZ.uint64_to_sizet minor_heap_size_u64;
  let md = CPE.new_arr 0uy msz;
  let br = CPE.new_ref 0UL;
  let minor : minor_heap_t = { data = md; size = msz; bump_ref = br };
  rewrite (A.pts_to md (Seq.create (SZ.v msz) 0uy)) as (A.pts_to minor.data (Seq.create minor_heap_size 0uy));
  rewrite (R.pts_to br 0UL) as (R.pts_to minor.bump_ref 0UL);
  fold (is_minor minor (Seq.create minor_heap_size 0uy) 0UL);
  let tb = CPE.new_arr 0UL CPE.tcap;
  let tn = CPE.new_ref 0sz;
  let sv = V.alloc 0UL 64sz;
  let stk = create_stack sv 64sz;
  let ovr = CPE.new_ref false;
  let cur = CPE.new_ref 0UL;
  let fld = CPE.new_ref 1UL;
  let rsc = CPE.new_ref 0UL;
  let mw = CPE.new_ref 0UL;
  let c : PK.pcs = { PK.heap = major; PK.t = t; PK.pr = pr; PK.cr = cr; PK.mh = minor; PK.tb = tb;
                     PK.tcap = CPE.tcap; PK.tn = tn; PK.stk = stk; PK.ovr = ovr; PK.mcur = cur; PK.mfld = fld;
                     PK.mrc = rsc; PK.mwr = mw };
  rewrite (is_heap major PAl.zero_heap) as (is_heap c.PK.heap PAl.zero_heap);
  rewrite (pages_raw t) as (pages_raw c.PK.t);
  rewrite (R.pts_to pr 0uy) as (R.pts_to c.PK.pr 0uy);
  rewrite (R.pts_to cr 0UL) as (R.pts_to c.PK.cr 0UL);
  rewrite (is_minor minor (Seq.create minor_heap_size 0uy) 0UL) as (is_minor c.PK.mh (Seq.create minor_heap_size 0uy) 0UL);
  rewrite (A.pts_to tb (Seq.create (SZ.v CPE.tcap) 0UL)) as (A.pts_to c.PK.tb (Seq.create (SZ.v CPE.tcap) 0UL));
  rewrite (R.pts_to tn 0sz) as (R.pts_to c.PK.tn 0sz);
  rewrite (is_gray_stack stk (Seq.empty #obj_addr)) as (is_gray_stack c.PK.stk (Seq.empty #obj_addr));
  rewrite (R.pts_to ovr false) as (R.pts_to c.PK.ovr false);
  rewrite (R.pts_to cur 0UL) as (R.pts_to c.PK.mcur 0UL);
  rewrite (R.pts_to fld 1UL) as (R.pts_to c.PK.mfld 1UL);
  rewrite (R.pts_to rsc 0UL) as (R.pts_to c.PK.mrc 0UL);
  rewrite (R.pts_to mw 0UL) as (R.pts_to c.PK.mwr 0UL);
  MS.mark_cache_empty PAl.zero_heap Ph.Idle;
  assert (pure (MS.no_pos == MSI.pos 0UL 1UL 0UL));
  fold (PK.mstate c PAl.zero_heap Ph.Idle MP.scan_none);
  let ok = RT.init_rt c Incremental;
  if ok {
    rewrite (if ok then PK.crep3 c Incremental []
             else is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 0uy **
                  R.pts_to c.PK.cr 0UL ** is_minor c.PK.mh (Seq.create minor_heap_size 0uy) 0UL **
                  A.pts_to c.PK.tb (Seq.create (SZ.v CPE.tcap) 0UL) ** R.pts_to c.PK.tn 0sz **
                  PK.mstate c PAl.zero_heap Ph.Idle MP.scan_none)
         as (PK.crep3 c Incremental []);
    rewrite (PK.crep3 c Incremental [] ** pure (SZ.v c.PK.tcap == 16))
         as (if fst (true, c) then PK.crep3 (snd (true, c)) Incremental [] ** pure (SZ.v (snd (true, c)).PK.tcap == 16) else emp);
    (true, c)
  } else {
    drop_ (if ok then PK.crep3 c Incremental []
           else is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 0uy **
                R.pts_to c.PK.cr 0UL ** is_minor c.PK.mh (Seq.create minor_heap_size 0uy) 0UL **
                A.pts_to c.PK.tb (Seq.create (SZ.v CPE.tcap) 0UL) ** R.pts_to c.PK.tn 0sz **
                PK.mstate c PAl.zero_heap Ph.Idle MP.scan_none);
    rewrite emp as (if fst (false, c) then PK.crep3 (snd (false, c)) Incremental [] ** pure (SZ.v (snd (false, c)).PK.tcap == 16) else emp);
    (false, c)
  }
}

/// ---------------------------------------------------------------------------
/// The first seven events, on a fresh state
/// ---------------------------------------------------------------------------

/// The address of field `i` of the block `o`, whose first field is at `obj`.
fn slot_addr (g: erased SB.heap) (o: erased nat) (obj: U64.t) (i: U64.t{U64.v i < 2})
  requires pure (WS.slot_at g o (U64.v i) /\ U64.v obj == Abs.pos o + 8)
  returns a: hp_addr
  ensures pure (U64.v a == Abs.pos (o + 1 + U64.v i))
{
  U64.add obj (U64.mul 8UL i)
}

/// **The sixth event by `TopMark.write3s`**: idle, the word not young, so the
/// write takes the fast path; the infix pointer into K stored in B.0.
fn slot_step5 (cp: R.ref PK.pcs) (ob: U64.t) (w: U64.t) (#c: erased PK.pcs)
  requires R.pts_to cp c ** PK.crep3 c Incremental (PE.pre 5) **
           pure (pw_room /\ SZ.v (reveal c).PK.tcap > 0 /\ U64.v ob == Abs.pos (xB ()) + 8 /\ w == W.concv (vK2 ()))
  ensures R.pts_to cp c ** PK.crep3 c Incremental (PE.pre 6)
{
  WS.fast5 ();
  PE.evs ();
  PE.pre_step 5;
  let a = slot_addr (CP.hof (CP.xc (PE.pre 5))) (hide (xB ())) ob 0UL;
  let ok = PK.write3s cp a w #1.0R #c #Incremental #(PE.pre 5) (hide (xB ())) (hide 0) (hide (vK2 ()));
  rewrite (if ok then PK.crep3 c Incremental (L.append (PE.pre 5) [EWrite (M.Major (xB ())) 0 (vK2 ())])
           else PK.crep3 c Incremental (PE.pre 5))
       as (PK.crep3 c Incremental (PE.pre 6))
}

/// The state after the seven events, its table of 32 words, and A's word.
let seven_post (st: bool) (c: PK.pcs) (oa: U64.t) : slprop =
  if st then PK.crep3 c Incremental (PE.pre 7) **
             pure (SZ.v c.PK.tcap == 32 /\ oa == W.concv (vA ()) /\ U64.v oa == Abs.pos (xA ()) + 8)
  else emp

/// **The first seven events**, from a fresh state; false when `init_rt`
/// refused to start.
#push-options "--z3rlimit 40"
fn seven (_: unit)
  requires pure (pw_room)
  returns r: (bool & (PK.pcs & U64.t))
  ensures seven_post (fst r) (fst (snd r)) (snd (snd r))
{
  PE.evs ();
  let r = fresh_rt ();
  let st = fst r;
  let c = snd r;
  if st {
    rewrite (if fst r then PK.crep3 (snd r) Incremental [] ** pure (SZ.v (snd r).PK.tcap == 16) else emp)
         as (PK.crep3 c Incremental [] ** pure (SZ.v c.PK.tcap == 16));
    CPE.pre0 ();
    rewrite (PK.crep3 c Incremental []) as (PK.crep3 c Incremental (PE.pre 0));
    PE.at_x ();
    rep_eqs ();
    one_not_young ();
    // 0: A = [1; 1], a constant Fill
    let oa = alloc_rt_step c 0 2UL 0UL (W.concv i1) (hide i1);
    // 1: B = [1]
    let ob = alloc_rt_step c 1 1UL 0UL (W.concv i1) (hide i1);
    // 2: C = [B]
    major_not_young (xB ()) ob;
    let _oc = alloc_rt_step c 2 1UL 0UL ob (hide (vB ()));
    // 3: K, a closure with an infix header at K.1 (`alloc3`)
    let vk = V.alloc (W.concv i1) 3sz;
    V.to_array_pts_to vk;
    let ak = V.vec_to_array vk;
    rewrite (A.pts_to (V.vec_to_array vk) (Seq.create (SZ.v 3sz) (W.concv i1)))
         as (A.pts_to ak (Seq.create 3 (W.concv i1)));
    ak.(1sz) <- W.concv iw;
    CPE.words_k i1 iw;
    let ok = CPE.alloc_step c 3 3UL 247UL ak (hide [i1; iw; i1]);
    rewrite (A.pts_to ak (Seq.upd (Seq.create 3 (W.concv i1)) 1 (W.concv iw)))
         as (A.pts_to (V.vec_to_array vk) (Seq.upd (Seq.create 3 (W.concv i1)) 1 (W.concv iw)));
    V.to_vec_pts_to vk;
    V.free vk;
    // the table moved to 32 words (`grow_rt`); the old one is dropped
    let vt = new_arr #U64.t 0UL 32sz;
    let c2 = RT.grow_rt c (V.vec_to_array vt) 32sz;
    drop_ (exists* tv. A.pts_to c.PK.tb tv);
    // 4: A.0 := B
    PE.ptr_word (xA ()) oa;
    PE.ptr_word (xB ()) ob;
    let oa' : obj_addr = oa;
    CPE.write_step c2 4 oa' 0UL ob (hide (xA ())) (hide (vB ()));
    // 5: B.0 := the infix pointer into K, by the barrier given the slot
    PE.k2_word ok;
    let mut cp = c2;
    slot_step5 cp ob (U64.add ok 16UL);
    // 6: roots [A]
    CPE.roots_step c2;
    fold (seven_post true c2 oa);
    (true, (c2, oa))
  } else {
    rewrite (if fst r then PK.crep3 (snd r) Incremental [] ** pure (SZ.v (snd r).PK.tcap == 16) else emp)
         as emp;
    fold (seven_post false c 0UL);
    (false, (c, 0UL))
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// The barrier given the slot: marking, and a slot remembered
/// ---------------------------------------------------------------------------

/// The runs with the write.
let es_mark () : GTot (list event) = L.append (WS.mk7 ()) [EWrite (M.Major (xA ())) 0 i1]
let es_rem () : GTot (list event) = L.append (WTE.ps8 ()) [EWrite (M.Major (xA ())) 0 WTE.y0]

/// What `slot_marking` leaves.
let mark_post (c: PK.pcs) (ok: bool) : slprop =
  if ok then PK.crep3 c Incremental (es_mark ()) **
             pure (CE.end_ok CP.pc Incremental W.msize W.ywords (es_mark ()) /\ PE.nontrivial (CP.xc (PE.pre 7)))
  else emp

/// **A.0 := 1 while marking, by `TopMark.write3s`**: the seven events, then a
/// cycle's start with the root A (the nursery is empty, so its collection
/// does not fail), then the write, out of line: A.0 held B, white, which the
/// barrier darkens (`WriteSlotPagesExample.mark7`).  False only when
/// `init_rt` refused to start.
#push-options "--z3rlimit 40"
fn slot_marking (_: unit)
  requires pure (pw_room)
  returns r: (PK.pcs & bool)
  ensures mark_post (fst r) (snd r)
{
  let r = seven ();
  let st = fst r;
  let c = fst (snd r);
  let oa = snd (snd r);
  rewrite (seven_post (fst r) (fst (snd r)) (snd (snd r))) as (seven_post st c oa);
  if st {
    unfold (seven_post true c oa);
    PE.nontrivial7 ();
    PE.start7 ();
    PE.mr_ok7 oa;
    let vfa = new_arr #U64.t 0UL TM.fsz;
    let vq = new_arr #U64.t 0UL TM.fsz;
    let vyr = new_arr #U64.t 0UL 0sz;
    let vmr = new_arr #U64.t oa 1sz;
    assert (pure (Seq.equal (Seq.create 0 0UL) Seq.empty));
    let sd = PK.start3 c (V.vec_to_array vfa) (V.vec_to_array vq) (V.vec_to_array vyr) 0sz
               (V.vec_to_array vmr) 1sz;
    free_arr vfa;
    free_arr vq;
    free_arr vyr;
    free_arr vmr;
    rewrite (if sd then PK.crep3 c Incremental (L.append (L.append (PE.pre 7) [EMinor]) [EStart])
             else PK.stopped3 c Incremental (L.append (PE.pre 7) [EMinor]))
         as (PK.crep3 c Incremental (WS.mk7 ()));
    RT.good_of c;
    WS.mark7 ();
    let a = slot_addr (CP.hof (CP.xc (WS.mk7 ()))) (hide (xA ())) oa 0UL;
    let mut cp = c;
    let ok = PK.write3s cp a (W.concv i1) #1.0R #c #Incremental #(WS.mk7 ()) (hide (xA ())) (hide 0) (hide i1);
    rewrite (if ok then PK.crep3 c Incremental (L.append (WS.mk7 ()) [EWrite (M.Major (xA ())) 0 i1])
             else PK.crep3 c Incremental (WS.mk7 ()))
         as (PK.crep3 c Incremental (es_mark ()));
    CEI.pages_mark_end c;
    fold (mark_post c true);
    (c, true)
  } else {
    unfold (seven_post false c oa);
    fold (mark_post c false);
    (c, false)
  }
}
#pop-options

/// What `slot_remembered` leaves: the run after the write, its slot in the
/// remembered set, the end theorems.
let rem_post (c: PK.pcs) (ok: bool) : slprop =
  if ok then PK.crep3 c Incremental (es_rem ()) **
             pure ((CP.xc (es_rem ())).w.crem == [(xA (), 0)] /\
                   CE.end_ok CP.pc Incremental W.msize W.ywords (es_rem ()) /\ PE.nontrivial (CP.xc (PE.pre 7)))
  else emp

/// **A.0 := y by `TopMark.write3s`**, y a young block: the seven events, y
/// holding 1 allocated (`yalloc3`, whose contract lets it fail), then the
/// write, out of line, which appends the slot to the table.  False when
/// `init_rt` refused to start or `yalloc3` found no room.
#push-options "--z3rlimit 40"
fn slot_remembered (_: unit)
  requires pure (pw_room)
  returns r: (PK.pcs & bool)
  ensures rem_post (fst r) (snd r)
{
  let r = seven ();
  let st = fst r;
  let c = fst (snd r);
  let oa = snd (snd r);
  rewrite (seven_post (fst r) (fst (snd r)) (snd (snd r))) as (seven_post st c oa);
  if st {
    unfold (seven_post true c oa);
    PE.nontrivial7 ();
    RT.good_of c;
    WTE.pey_ok (PE.pre 7);
    let vf = new_arr (W.concv WTE.i1) 1sz;
    CPE.words1 WTE.i1 (W.concv WTE.i1);
    let o = PK.yalloc3 c 1UL 0UL (V.vec_to_array vf) (hide [WTE.i1]);
    free_arr vf;
    if (o = 0UL) {
      drop_ (PK.crep3 c Incremental (PE.pre 7));
      fold (rem_post c false);
      (c, false)
    } else {
      rewrite (PK.crep3 c Incremental (L.append (PE.pre 7) [EYoungAlloc 1 0 [WTE.i1]]))
           as (PK.crep3 c Incremental (WTE.ps8 ()));
      WS.rem8 ();
      WS.rem9 ();
      let a = slot_addr (CP.hof (CP.xc (WTE.ps8 ()))) (hide (xA ())) oa 0UL;
      let mut cp = c;
      let ok = PK.write3s cp a (W.concv WTE.y0) #1.0R #c #Incremental #(WTE.ps8 ()) (hide (xA ())) (hide 0) (hide WTE.y0);
      rewrite (if ok then PK.crep3 c Incremental (L.append (WTE.ps8 ()) [EWrite (M.Major (xA ())) 0 WTE.y0])
               else PK.crep3 c Incremental (WTE.ps8 ()))
           as (PK.crep3 c Incremental (es_rem ()));
      CEI.pages_mark_end c;
      fold (rem_post c true);
      (c, true)
    }
  } else {
    unfold (seven_post false c oa);
    fold (rem_post c false);
    (c, false)
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// The example
/// ---------------------------------------------------------------------------

/// What the example ends with: an idle run.
let ex_post (ok: bool) : slprop =
  if ok then (exists* (c: PK.pcs) (es: list event). PK.crep3 c Incremental es ** pure (T.Idle? (CP.xc es).ph))
  else emp

/// The run after the seven events.
let es7 () : GTot (list event) = PE.pre 7

/// No roots: no young root, and no major one.
#push-options "--fuel 1"
let no_roots (es: list event)
  : Lemma (requires (CP.xc es).w.croots == [])
          (ensures LV.yroots (Y.ycabs (CP.xc es).w.cyng) (CP.xc es).w.croots == Seq.empty /\
                   Own.mr_ok es Seq.empty)
  = let none (u: U64.t) : Lemma (Seq.mem u (Seq.empty #U64.t) == false) =
      assert (Seq.length (Seq.empty #U64.t) == 0);
      assert (Seq.Properties.count u (Seq.empty #U64.t) == 0)
    in
    FStar.Classical.forall_intro none
#pop-options

/// **The cycle step by step**, from an idle run, with a minor collection
/// with one young root in each phase (`young_minor`).
#push-options "--z3rlimit 40"
fn stepwise (c: PK.pcs) (#es: erased (list event))
  requires PK.crep3 c Incremental es ** pure (T.Idle? (CP.xc es).ph /\ SZ.v c.PK.tcap <= 1024)
  returns ok: bool
  ensures ex_post ok
{
  // the start, on no roots
  drop_roots c;
  dropped_roots es;
  no_roots (L.append es [ERoots []]);
  let vfa = new_arr #U64.t 0UL TM.fsz;
  let vq = new_arr #U64.t 0UL TM.fsz;
  let vyr = new_arr #U64.t 0UL 0sz;
  let vmr = new_arr #U64.t 0UL 0sz;
  assert (pure (Seq.equal (Seq.create 0 0UL) Seq.empty));
  let started = PK.start3 c (V.vec_to_array vfa) (V.vec_to_array vq) (V.vec_to_array vyr) 0sz
                  (V.vec_to_array vmr) 0sz;
  free_arr vfa;
  free_arr vq;
  free_arr vyr;
  free_arr vmr;
  if started {
    rewrite (if started then PK.crep3 c Incremental (L.append (L.append (L.append es [ERoots []]) [EMinor]) [EStart])
             else PK.stopped3 c Incremental (L.append (L.append es [ERoots []]) [EMinor]))
         as (PK.crep3 c Incremental (L.append (L.append (L.append es [ERoots []]) [EMinor]) [EStart]));
    // marking: a minor collection with one young root
    let ok1 = young_minor c;
    if ok1 {
      unfold (ymin_post c (L.append (L.append (L.append es [ERoots []]) [EMinor]) [EStart]) true);
      // one unbounded slice: marking ends, the hand-over
      let fin = PK.slice3 c 0xFFFFFFFFFFFFFFFFUL;
      with g2 sp2. assert (PK.crep3 c Incremental
        (PK.slice_es (L.append (ymin (L.append (L.append (L.append es [ERoots []]) [EMinor]) [EStart])) [EMinor]) g2 sp2 fin));
      RT.unb ();
      // sweeping: a minor collection with one young root
      let ok2 = young_minor c;
      if ok2 {
        with es2. assert (ymin_post c es2 true);
        unfold (ymin_post c es2 true);
        // the sweep to its end
        n_pages_small ();
        FStar.Math.Lemmas.pow2_lt_compat 64 54;
        let np = n_pages_u64 ();
        let swept = RT.sweep_rt c (U64.add np 1UL);
        with tl. assert (PK.crep3 c Incremental (L.append (L.append (ymin es2) [EMinor]) tl));
        // idle: a minor collection with one young root
        let ok3 = young_minor c;
        if ok3 {
          with es3. assert (ymin_post c es3 true);
          unfold (ymin_post c es3 true);
          fold (ex_post true);
          true
        } else {
          with es3. assert (ymin_post c es3 false);
          unfold (ymin_post c es3 false);
          fold (ex_post false);
          false
        }
      } else {
        with es2. assert (ymin_post c es2 false);
        unfold (ymin_post c es2 false);
        fold (ex_post false);
        false
      }
    } else {
      unfold (ymin_post c (L.append (L.append (L.append es [ERoots []]) [EMinor]) [EStart]) false);
      fold (ex_post false);
      false
    }
  } else {
    rewrite (if started then PK.crep3 c Incremental (L.append (L.append (L.append es [ERoots []]) [EMinor]) [EStart])
             else PK.stopped3 c Incremental (L.append (L.append es [ERoots []]) [EMinor]))
         as (PK.stopped3 c Incremental (L.append (L.append es [ERoots []]) [EMinor]));
    drop_ (PK.stopped3 c Incremental (L.append (L.append es [ERoots []]) [EMinor]));
    fold (ex_post false);
    false
  }
}
#pop-options

/// **The example**: when there are at least 12 pages and the nursery has at
/// least 4 words, the run above, on a fresh state.
#push-options "--z3rlimit 40"
fn toprt_example (_: unit)
  returns ok: bool
  ensures ex_post ok
{
  if (U64.lte 12UL (n_pages_u64 ()) && 4 <= W.ywords) {
    let r = seven ();
    let st = fst r;
    let c2 = fst (snd r);
    let oa = snd (snd r);
    rewrite (seven_post (fst r) (fst (snd r)) (snd (snd r))) as (seven_post st c2 oa);
    if st {
      unfold (seven_post true c2 oa);
      PE.start7 ();
      PE.mr_ok7 oa;
      // a whole cycle at once (`full_rt`), on the roots [A]; the nursery is
      // empty, so it does not fail
      let vfa = new_arr #U64.t 0UL TM.fsz;
      let vq = new_arr #U64.t 0UL TM.fsz;
      let vyr = new_arr #U64.t 0UL 0sz;
      let vmr = new_arr #U64.t oa 1sz;
      assert (pure (Seq.equal (Seq.create 0 0UL) Seq.empty));
      let full = RT.full_rt c2 (V.vec_to_array vfa) (V.vec_to_array vq) (V.vec_to_array vyr) 0sz
                   (V.vec_to_array vmr) 1sz;
      free_arr vfa;
      free_arr vq;
      free_arr vyr;
      free_arr vmr;
      assert (pure (full == true));
      rewrite (if full then RT.cycled c2 Incremental (PE.pre 7) else PK.stopped3 c2 Incremental (L.append (PE.pre 7) [EMinor]))
           as (RT.cycled c2 Incremental (PE.pre 7));
      unfold RT.cycled;
      // then a cycle step by step, with a minor collection in each phase
      stepwise c2
    } else {
      unfold (seven_post false c2 oa);
      fold (ex_post false);
      false
    }
  } else {
    fold (ex_post false);
    false
  }
}
#pop-options
