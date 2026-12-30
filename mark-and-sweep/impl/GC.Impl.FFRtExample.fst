/// ---------------------------------------------------------------------------
/// GC.Impl.FFRtExample - a run of the first-fit runtime wrappers, so their
/// contracts are not vacuous
/// ---------------------------------------------------------------------------
///
/// Design doc §18.31 (route D, checkpoint D2; vacuity rule).  `ffrt_example`
/// starts a fresh first-fit state from a zero heap (`FFRt.init_rt`) and
/// performs, through the runtime's wrappers, the first seven events of the
/// first-fit incremental witness run (`FFWInc.es_inc`):
///   - A = [1; 1] and B = [1] allocated with a constant Fill (`alloc_rt`);
///     C = [B] and K, a closure with an infix header, by `FFGen.allocg`;
///   - the table moved from 16 to 32 words (`grow_rt`);
///   - A.0 := B by `FFGen.writeg`, the barrier given the block; A.1 := an
///     infix pointer into K by `FFGen.writegs`, the barrier given the slot;
///     roots [A];
/// at which point the run is not trivial (`CodeExample.nontrivial`) and the
/// end theorems hold of it (`CodeEnd.ff_gen_end`).  Then a whole cycle at
/// once (`full_rt`: `start_rt`, the mark, the sweep by `sweep_rt`), which
/// does not fail (the nursery is empty).  Then, idle, the roots dropped, a
/// young block holding 1 allocated (`FFGen.yallocg`) and a minor
/// collection with that block as its one young root (`minor_rt`); then a
/// cycle's start (`start_rt`), the same minor collection with one young
/// root during the cycle, and the cycle to its end (`finish_rt`).  A
/// collection that promotes a block needs a major allocation, which the
/// model does not promise here, so from the first of them on the run goes
/// on only while each collection succeeds; when all do, the result is true,
/// the code's state represents an idle run, and the end theorems hold of it
/// (`CodeEnd.ff_gen_end`).
///
/// `writegs` runs on three reachable states (model side:
/// `GC.Spec.WriteSlotExample`): above, idle, the fast path; in
/// `slot_marking`, while marking, a white block to darken, the state
/// reached whatever the calls before it return; in `slot_remembered`, a young
/// block stored, the slot appended to the table, when `yallocg` had room.
///
/// The witness run needs a heap of at least 32 words and a nursery of at
/// least 4 (`FFWState.ff_room`); both sizes are the platform's, so the
/// example tests them and does nothing otherwise.  The whole cycle and the
/// cycle's end loop until the phase changes (`FFRt.mark_all`,
/// `sweep_all`), so the example is a divergent function: its postcondition
/// holds when it returns (termination is trusted, design doc §18.13
/// item 6).

module GC.Impl.FFRtExample

#lang-pulse

open Pulse.Lib.Pervasives
open GC.Spec.Base
open GC.Gen.Base
open GC.Gen.MinorHeap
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
module T = GC.Spec.Top.Iface
module W = GC.Spec.Top.Word
module Abs = GC.Spec.Top.Abs
module Ph = GC.Spec.Phase
module MP = GC.Spec.MarkPhase
module MS = GC.Gen.MarkState
module MSI = GC.Gen.Impl.MarkSlice
module GI = GC.Gen.Impl
module AI = GC.Impl.Allocator
module CF = GC.Spec.Top.CodeFF
module CR = GC.Spec.Top.CodeRun
module CE = GC.Spec.Top.CodeEnd
module EX = GC.Spec.Top.CodeExample
module I = GC.Spec.Top.FFWInc
module PAl = GC.Spec.Top.PagesAlloc
module LV = GC.Spec.Top.PagesLive
module Y = GC.Spec.Top.Young
module Gl = GC.Spec.Top.CodeFFGlue
module X = GC.Spec.Top.FFRtExample
module FG = GC.Impl.FFGen
module RT = GC.Impl.FFRt
module CEI = GC.Impl.CodeEnd
module TM = GC.Impl.Pages.TopMinor
module FA = GC.Gen.ForwardingArray
module AC2 = Pulse.Lib.Array.Core
module WS = GC.Spec.WriteSlotExample
module WTE = GC.Spec.WriteTableExample

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// Arrays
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

/// A fresh vector, seen as an array.
fn new_vec (#a: Type0) (x: a) (n: SZ.t)
  returns v: V.vec a
  ensures A.pts_to (V.vec_to_array v) (Seq.create (SZ.v n) x) **
          pure (V.is_full_vec v /\ A.length (V.vec_to_array v) == SZ.v n)
{
  let v = V.alloc x n;
  V.to_array_pts_to v;
  A.pts_to_len (V.vec_to_array v);
  v
}

/// Free it.
fn free_vec (#a: Type0) (v: V.vec a)
  requires (exists* (s: Seq.seq a). A.pts_to (V.vec_to_array v) s) ** pure (V.is_full_vec v)
  ensures emp
{
  V.to_vec_pts_to v;
  V.free v
}

/// ---------------------------------------------------------------------------
/// A fresh state, from a zero heap
/// ---------------------------------------------------------------------------

/// The table's capacity at the start.
let tcap : (n: SZ.t{SZ.v n == 16}) = 16sz

/// **akhil's record and the table, freshly allocated, started by
/// `init_rt`** on a zero heap: the run with no event.
fn fresh (_: unit)
  returns c: FG.gcs
  ensures FG.crepg c Incremental [] ** pure (SZ.v c.FG.tcap == 16)
{
  let hsz = SZ.uint64_to_sizet heap_size_u64;
  let hd = new_arr 0uy hsz;
  let major : heap_t = { data = hd; size = hsz };
  rewrite (A.pts_to hd (Seq.create (SZ.v hsz) 0uy)) as (A.pts_to major.data PAl.zero_heap);
  fold (is_heap major PAl.zero_heap);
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
  rewrite (is_heap major PAl.zero_heap) as (is_heap gh.GI.major PAl.zero_heap);
  rewrite (R.pts_to fp 0UL) as (R.pts_to gh.GI.fp_ref 0UL);
  fold (GI.is_gen_heap gh (Seq.create minor_heap_size 0uy) 0UL PAl.zero_heap 0UL);
  rewrite (is_gray_stack stk (Seq.empty #obj_addr)) as (is_gray_stack gh.GI.mark_stack (Seq.empty #obj_addr));
  rewrite (R.pts_to ovr false) as (R.pts_to gh.GI.mark_overflow false);
  rewrite (R.pts_to cur 0UL) as (R.pts_to gh.GI.mark_cur 0UL);
  rewrite (R.pts_to fld 1UL) as (R.pts_to gh.GI.mark_field 1UL);
  rewrite (R.pts_to rsc 0UL) as (R.pts_to gh.GI.mark_rescan 0UL);
  rewrite (R.pts_to mw 0UL) as (R.pts_to gh.GI.mark_words 0UL);
  MS.mark_cache_empty PAl.zero_heap Ph.Idle;
  assert (pure (MS.no_pos == MSI.pos 0UL 1UL 0UL));
  fold (GI.mark_state gh PAl.zero_heap Ph.Idle MP.scan_none);
  rewrite (R.pts_to phr ({ AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL }))
       as (R.pts_to gh.GI.phase_ref ({ AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL }));
  let tb = new_arr 0UL tcap;
  let tn = new_ref 0sz;
  let c : FG.gcs = { FG.gh = gh; FG.tb = tb; FG.tcap = tcap; FG.tn = tn };
  rewrite (GI.is_gen_heap gh (Seq.create minor_heap_size 0uy) 0UL PAl.zero_heap 0UL)
       as (GI.is_gen_heap c.FG.gh (Seq.create minor_heap_size 0uy) 0UL PAl.zero_heap 0UL);
  rewrite (R.pts_to gh.GI.phase_ref ({ AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL }))
       as (R.pts_to c.FG.gh.GI.phase_ref ({ AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL }));
  rewrite (GI.mark_state gh PAl.zero_heap Ph.Idle MP.scan_none)
       as (GI.mark_state c.FG.gh PAl.zero_heap Ph.Idle MP.scan_none);
  rewrite (A.pts_to tb (Seq.create (SZ.v tcap) 0UL)) as (A.pts_to c.FG.tb (Seq.create (SZ.v tcap) 0UL));
  rewrite (R.pts_to tn 0sz) as (R.pts_to c.FG.tn 0sz);
  RT.init_rt c Incremental;
  c
}

/// ---------------------------------------------------------------------------
/// The first seven events
/// ---------------------------------------------------------------------------

/// The run with no event.
let pre0 (_: unit) : Lemma (EX.pre 0 == []) = assert_norm (EX.pre 0 == [])

/// The constant Fills of A and B.
#push-options "--fuel 3"
let rep_eqs (_: unit) : Lemma (RT.rep 2 I.i1 == [I.i1; I.i1] /\ RT.rep 1 I.i1 == [I.i1]) = ()
#pop-options

/// The integer 1's word is not a young pointer.
let one_not_young (_: unit) : Lemma (W.concv I.i1 == 1UL /\ not (W.is_young_w (W.concv I.i1))) = ()

/// **`EAlloc` with a constant Fill**, the `k`-th event, by `alloc_rt`.
fn alloc_rt_step (c: FG.gcs) (k: erased nat) (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256})
  (w: U64.t) (v: erased M.value)
  requires FG.crepg c Incremental (EX.pre k) **
           pure (ff_room /\ k < 7 /\ L.length I.es_inc == 34 /\
                 ev I.es_inc k == RT.ealloc (U64.v wz) (U64.v tag) v /\
                 w == W.concv v /\ not (W.is_young_w w))
  ensures FG.crepg c Incremental (EX.pre (k + 1))
{
  EX.allowed_pre k;
  EX.pre_step k;
  let o = RT.alloc_rt c wz tag w v;
  rewrite (FG.crepg c Incremental (L.append (EX.pre k) [RT.ealloc (U64.v wz) (U64.v tag) v]))
       as (FG.crepg c Incremental (EX.pre (k + 1)))
}

/// **`EAlloc`** by `FFGen.allocg`, the `k`-th event: the table has room
/// (the remembered set is empty), so the wrapper performs it.
fn alloc_step (c: FG.gcs) (k: erased nat) (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256})
  (fs: A.array U64.t) (#ws: erased (Seq.seq U64.t)) (vs: erased (list M.value))
  requires FG.crepg c Incremental (EX.pre k) ** A.pts_to fs ws **
           pure (ff_room /\ k < 7 /\ U64.v wz <= SZ.v c.FG.tcap /\ L.length I.es_inc == 34 /\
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
           pure (ff_room /\ k < 7 /\ SZ.v c.FG.tcap > 0 /\ L.length I.es_inc == 34 /\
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

/// A's first-field address.
let obj_a (_: unit)
  : Lemma (requires ff_room)
          (ensures U64.v (W.concv I.vA) == Abs.pos xA + 8 /\ U64.v (W.concv I.vA) < heap_size /\
                   U64.v (W.concv I.vA) % 8 == 0 /\ U64.v (W.concv I.vA) >= 8)
  = W.base_facts (); xs ()

/// The Fills' words of C and K.
#push-options "--fuel 4 --ifuel 2"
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
/// The barrier given the slot
/// ---------------------------------------------------------------------------

/// The address of A's field `i`.
fn slot_addr (g: erased heap) (i: U64.t{U64.v i < 2})
  requires pure (WS.slot_a g (U64.v i))
  returns a: hp_addr
  ensures pure (U64.v a == Abs.pos (xA + 1 + U64.v i))
{
  U64.add (W.concv I.vA) (U64.mul 8UL i)
}

/// **The sixth event by `FFGen.writegs`**: idle, the word not young, so the
/// write takes the fast path; the infix pointer into K stored in A.1.
fn slot_step5 (cp: R.ref FG.gcs) (#c: erased FG.gcs)
  requires R.pts_to cp c ** FG.crepg c Incremental (EX.pre 5) ** pure (ff_room /\ SZ.v (reveal c).FG.tcap > 0)
  ensures R.pts_to cp c ** FG.crepg c Incremental (EX.pre 6)
{
  WS.fast5 ();
  EX.evs ();
  EX.pre_step 5;
  let a = slot_addr (CF.hof (CF.xc (EX.pre 5))) 1UL;
  let ok = FG.writegs cp a (W.concv I.vK2) #1.0R #c #Incremental #(EX.pre 5) (hide xA) (hide 1) (hide I.vK2);
  rewrite (if ok then FG.crepg c Incremental (L.append (EX.pre 5) [EWrite (M.Major xA) 1 I.vK2])
           else FG.crepg c Incremental (EX.pre 5))
       as (FG.crepg c Incremental (EX.pre 6))
}

/// The state with the bigger table: its capacity.
let tcap2 : (n: SZ.t{SZ.v n == 32}) = 32sz

/// **The first seven events**, from a fresh state: A and B by `alloc_rt`,
/// C and K by `allocg`, the table grown to 32 words (`grow_rt`), the two
/// writes, the roots.  Returns the state with the bigger table.
fn seven (_: unit)
  requires pure (ff_room)
  returns c: FG.gcs
  ensures FG.crepg c Incremental (EX.pre 7) ** pure (SZ.v c.FG.tcap == 32)
{
  EX.evs ();
  obj_a ();
  rep_eqs ();
  one_not_young ();
  let c0 = fresh ();
  pre0 ();
  rewrite (FG.crepg c0 Incremental []) as (FG.crepg c0 Incremental (EX.pre 0));
  // 0: A = [1; 1], 1: B = [1], each with a constant Fill
  alloc_rt_step c0 0 2UL 0UL (W.concv I.i1) (hide I.i1);
  alloc_rt_step c0 1 1UL 0UL (W.concv I.i1) (hide I.i1);
  // 2: C, its field B
  let vc = new_vec (W.concv I.vB) 1sz;
  words_c ();
  alloc_step c0 2 1UL 0UL (V.vec_to_array vc) (hide [I.vB]);
  free_vec vc;
  // 3: K, a closure with an infix header at K.1
  let vk = new_vec (W.concv I.i1) 3sz;
  let ak = V.vec_to_array vk;
  rewrite (A.pts_to (V.vec_to_array vk) (Seq.create (SZ.v 3sz) (W.concv I.i1)))
       as (A.pts_to ak (Seq.create 3 (W.concv I.i1)));
  ak.(1sz) <- W.concv I.iw;
  words_k ();
  alloc_step c0 3 3UL 247UL ak (hide [I.i1; I.iw; I.i1]);
  rewrite (A.pts_to ak (Seq.upd (Seq.create 3 (W.concv I.i1)) 1 (W.concv I.iw)))
       as (A.pts_to (V.vec_to_array vk) (Seq.upd (Seq.create 3 (W.concv I.i1)) 1 (W.concv I.iw)));
  free_vec vk;
  // the table moved to 32 words
  let nt = new_arr 0UL tcap2;
  let c = RT.grow_rt c0 nt tcap2;
  drop_ (exists* tv. A.pts_to c0.FG.tb tv);
  // 4: A.0 := B
  let oa : obj_addr = W.concv I.vA;
  write_step c 4 oa 0UL (W.concv I.vB) (hide I.vB);
  // 5: A.1 := the infix pointer into K, by the barrier given the slot
  let mut cp = c;
  slot_step5 cp;
  // 6: roots [A]
  roots_step c;
  c
}

/// ---------------------------------------------------------------------------
/// A minor collection with one young root
/// ---------------------------------------------------------------------------

/// After `ERoots []`: no roots, the phase kept (opaque, so that a Pulse
/// context does not unfold the runs).
[@@"opaque_to_smt"]
let dropped (es: list event) : prop =
  (CF.xc (L.append es [ERoots []])).w.croots == [] /\
  (CF.xc (L.append es [ERoots []])).ph == (CF.xc es).ph

/// `ERoots []` is allowed, and leaves no roots in the same phase.
let drop_lemma (es: list event)
  : Lemma (requires CF.good Incremental es)
          (ensures CR.allowed CF.fc Incremental (CF.xc es) (ERoots []) /\
                   (CF.good Incremental (L.append es [ERoots []]) ==> dropped es))
  = X.nil_allowed es;
    let step_ok () : Lemma (requires CF.good Incremental (L.append es [ERoots []])) (ensures dropped es)
      = X.last_step Incremental es (ERoots []);
        reveal_opaque (`%dropped) (dropped es) in
    FStar.Classical.move_requires step_ok ()

/// What the code needs of `dropped`: no roots after it, the phase kept.
let dropped_roots (es: list event)
  : Lemma (requires dropped es)
          (ensures (CF.xc (L.append es [ERoots []])).w.croots == [] /\
                   (CF.xc (L.append es [ERoots []])).ph == (CF.xc es).ph)
  = reveal_opaque (`%dropped) (dropped es)

/// **`ERoots []`**: the program drops its roots.
ghost fn drop_roots (c: FG.gcs) (#es: erased (list event))
  requires FG.crepg c Incremental es
  ensures FG.crepg c Incremental (L.append es [ERoots []]) ** pure (dropped es)
{
  RT.good_of c;
  drop_lemma es;
  FG.rootsg c [];
  RT.good_of c
}

/// The events: the roots dropped, a young block holding 1.
let ymin (es: list event) : GTot (list event) = L.append (L.append es [ERoots []]) [X.ey]

/// After them: the promotion's one young root, 8 below the bump pointer
/// `b`; the phase kept.
#push-options "--z3rlimit 40"
let ymin_facts (es: list event) (b: U64.t)
  : Lemma (requires dropped es /\ CF.good Incremental (L.append es [ERoots []]) /\ CF.good Incremental (ymin es) /\
                    (CF.xc (ymin es)).w.cyng.GC.Gen.MinorHeap.bump == b)
          (ensures U64.v b >= 16 /\
                   LV.yroots (Y.ycabs (CF.xc (ymin es)).w.cyng) (CF.xc (ymin es)).w.croots == Seq.create 1 (U64.sub b 8UL) /\
                   (CF.xc (ymin es)).ph == (CF.xc es).ph)
  = reveal_opaque (`%dropped) (dropped es);
    X.yroot_word (L.append es [ERoots []]) b;
    X.last_step Incremental (L.append es [ERoots []]) X.ey
#pop-options

/// The bump pointer of the nursery, as the run's configuration has it.
fn read_bump (c: FG.gcs) (#es: erased (list event))
  requires FG.crepg c Incremental es
  returns b: U64.t
  ensures FG.crepg c Incremental es ** pure ((CF.xc es).w.cyng.GC.Gen.MinorHeap.bump == b)
{
  unfold FG.crepg;
  with d b tv n. assert (GI.is_gen_heap c.FG.gh d b (CF.hof (CF.xc es)) (CF.sof (CF.xc es)).GC.Spec.Top.FFAlloc.fp **
                         A.pts_to c.FG.tb tv ** R.pts_to c.FG.tn n);
  unfold GI.is_gen_heap;
  unfold is_minor;
  let bv = !c.FG.gh.GI.minor.bump_ref;
  fold (is_minor c.FG.gh.GI.minor d b);
  fold (GI.is_gen_heap c.FG.gh d b (CF.hof (CF.xc es)) (CF.sof (CF.xc es)).GC.Spec.Top.FFAlloc.fp);
  fold (FG.crepg c Incremental es);
  bv
}

/// The Fill [1]'s word.
#push-options "--fuel 2"
let words1 (_: unit)
  : Lemma (L.length [X.i1] == 1 /\
           (forall (i: nat). i < 1 ==> Seq.index (Seq.create 1 (W.concv X.i1)) i == W.concv (L.index [X.i1] i)))
  = ()
#pop-options

/// What the minor collection leaves: the run after it, in the same phase.
let ymin_post (c: FG.gcs) (es: list event) (ok: bool) : slprop =
  if ok then FG.crepg c Incremental (L.append (ymin es) [EMinor]) **
             pure ((CF.xc (L.append (ymin es) [EMinor])).ph == (CF.xc es).ph)
  else emp

/// **A minor collection with one young root** (`minor_rt`), in any phase:
/// the roots dropped, a young block holding 1 allocated, then the
/// collection, whose young roots are that block alone.  False when the
/// nursery has no room or the collection fails.
#push-options "--z3rlimit 40"
fn young_minor (c: FG.gcs) (#es: erased (list event))
  requires FG.crepg c Incremental es ** pure (SZ.v c.FG.tcap <= 1024)
  returns ok: bool
  ensures ymin_post c es ok
{
  drop_roots c;
  RT.good_of c;
  X.yalloc_ok (L.append es [ERoots []]);
  let vf = new_vec (W.concv X.i1) 1sz;
  words1 ();
  let o = FG.yallocg c 1UL 0UL (V.vec_to_array vf) (hide [X.i1]);
  free_vec vf;
  if (o = 0UL) {
    drop_ (FG.crepg c Incremental (L.append es [ERoots []]));
    fold (ymin_post c es false);
    false
  } else {
    rewrite (FG.crepg c Incremental (L.append (L.append es [ERoots []]) [EYoungAlloc 1 0 [X.i1]]))
         as (FG.crepg c Incremental (ymin es));
    RT.good_of c;
    let b = read_bump c;
    ymin_facts es b;
    let yb : U64.t = U64.sub b 8UL;
    let vy = new_vec #U64.t yb 1sz;
    let vfa = new_vec #U64.t 0UL TM.fsz;
    let vq = new_vec #U64.t 0UL TM.fsz;
    let q : AC2.larray U64.t FA.queue_size = V.vec_to_array vq;
    rewrite (A.pts_to (V.vec_to_array vq) (Seq.create (SZ.v TM.fsz) 0UL)) as (A.pts_to q (Seq.create (SZ.v TM.fsz) 0UL));
    let ok = RT.minor_rt c (V.vec_to_array vfa) q (V.vec_to_array vy) 1sz (hide Seq.empty);
    with fv' qv' yv'. assert (A.pts_to (V.vec_to_array vfa) fv' ** A.pts_to q qv' ** A.pts_to (V.vec_to_array vy) yv');
    free_vec vfa;
    rewrite (A.pts_to q qv') as (A.pts_to (V.vec_to_array vq) qv');
    free_vec vq;
    free_vec vy;
    if ok {
      rewrite (if ok then FG.crepg c Incremental (L.append (ymin es) [EMinor])
               else FG.stoppedg c Incremental (L.append (ymin es) [EMinor]))
           as (FG.crepg c Incremental (L.append (ymin es) [EMinor]));
      fold (ymin_post c es true);
      true
    } else {
      rewrite (if ok then FG.crepg c Incremental (L.append (ymin es) [EMinor])
               else FG.stoppedg c Incremental (L.append (ymin es) [EMinor]))
           as (FG.stoppedg c Incremental (L.append (ymin es) [EMinor]));
      drop_ (FG.stoppedg c Incremental (L.append (ymin es) [EMinor]));
      fold (ymin_post c es false);
      false
    }
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// The barrier given the slot: marking, and a slot remembered
/// ---------------------------------------------------------------------------

/// **A.0 := 1 while marking, by `FFGen.writegs`**: the seven events, then a
/// cycle's start with the root A (the nursery is empty, so its collection
/// does not fail), then the write, out of line: A.0 held B, white, which the
/// barrier darkens (`WriteSlotExample.mark7`).  The end theorems hold of the
/// ten events.  Nothing here is conditional but the room.
#push-options "--z3rlimit 40"
fn slot_marking (_: unit)
  requires pure (ff_room)
  returns c: FG.gcs
  ensures FG.crepg c Incremental (L.append WS.mk7 [EWrite (M.Major xA) 0 I.i1]) **
          pure (CE.end_ok CF.fc Incremental W.msize W.ywords (L.append WS.mk7 [EWrite (M.Major xA) 0 I.i1]) /\
                EX.nontrivial (CF.xc (EX.pre 7)))
{
  let c = seven ();
  EX.nontrivial7 ();
  EX.start7 ();
  let vfa = new_vec #U64.t 0UL TM.fsz;
  let vq = new_vec #U64.t 0UL TM.fsz;
  let q : AC2.larray U64.t FA.queue_size = V.vec_to_array vq;
  rewrite (A.pts_to (V.vec_to_array vq) (Seq.create (SZ.v TM.fsz) 0UL)) as (A.pts_to q (Seq.create (SZ.v TM.fsz) 0UL));
  let vyr = new_vec #U64.t 0UL 0sz;
  let vmr = new_vec (W.concv I.vA) 1sz;
  assert (pure (Seq.equal (Seq.create 0 0UL) (Seq.empty #U64.t)));
  let st = RT.start_rt c (V.vec_to_array vfa) q (V.vec_to_array vyr) 0sz (V.vec_to_array vmr) 1sz;
  with fv' qv'. assert (A.pts_to (V.vec_to_array vfa) fv' ** A.pts_to q qv');
  free_vec vfa;
  rewrite (A.pts_to q qv') as (A.pts_to (V.vec_to_array vq) qv');
  free_vec vq;
  free_vec vyr;
  free_vec vmr;
  rewrite (if st then FG.crepg c Incremental (RT.started (EX.pre 7))
           else FG.stoppedg c Incremental (L.append (EX.pre 7) [EMinor]))
       as (FG.crepg c Incremental WS.mk7);
  RT.good_of c;
  WS.mark7 ();
  let a = slot_addr (CF.hof (CF.xc WS.mk7)) 0UL;
  let mut cp = c;
  let ok = FG.writegs cp a (W.concv I.i1) #1.0R #c #Incremental #WS.mk7 (hide xA) (hide 0) (hide I.i1);
  rewrite (if ok then FG.crepg c Incremental (L.append WS.mk7 [EWrite (M.Major xA) 0 I.i1])
           else FG.crepg c Incremental WS.mk7)
       as (FG.crepg c Incremental (L.append WS.mk7 [EWrite (M.Major xA) 0 I.i1]));
  CEI.ff_gen_end c;
  c
}
#pop-options

/// The run with the slot remembered.
let es_rem : list event = L.append WTE.es8 [EWrite (M.Major xA) 0 WTE.y0]

/// What `slot_remembered` leaves: when the nursery had room, the run after
/// the write, its slot in the remembered set, the end theorems.
let rem_post (c: FG.gcs) (ok: bool) : slprop =
  if ok then FG.crepg c Incremental es_rem **
             pure ((CF.xc es_rem).w.crem == [(xA, 0)] /\
                   CE.end_ok CF.fc Incremental W.msize W.ywords es_rem /\ EX.nontrivial (CF.xc (EX.pre 7)))
  else emp

/// **A.0 := y by `FFGen.writegs`**, y a young block: the seven events, y
/// holding 1 allocated (`yallocg`, whose contract lets it fail), then the
/// write, out of line, which appends the slot to the table.  False when
/// `yallocg` found no room.
#push-options "--z3rlimit 40"
fn slot_remembered (_: unit)
  requires pure (ff_room)
  returns r: (FG.gcs & bool)
  ensures rem_post (fst r) (snd r)
{
  let c = seven ();
  EX.nontrivial7 ();
  RT.good_of c;
  X.yalloc_ok (EX.pre 7);
  let vf = new_vec (W.concv X.i1) 1sz;
  words1 ();
  let o = FG.yallocg c 1UL 0UL (V.vec_to_array vf) (hide [X.i1]);
  free_vec vf;
  if (o = 0UL) {
    drop_ (FG.crepg c Incremental (EX.pre 7));
    fold (rem_post c false);
    (c, false)
  } else {
    rewrite (FG.crepg c Incremental (L.append (EX.pre 7) [EYoungAlloc 1 0 [X.i1]]))
         as (FG.crepg c Incremental WTE.es8);
    WS.rem8 ();
    WS.rem9 ();
    let a = slot_addr (CF.hof (CF.xc WTE.es8)) 0UL;
    let mut cp = c;
    let ok = FG.writegs cp a (W.concv WTE.y0) #1.0R #c #Incremental #WTE.es8 (hide xA) (hide 0) (hide WTE.y0);
    rewrite (if ok then FG.crepg c Incremental (L.append WTE.es8 [EWrite (M.Major xA) 0 WTE.y0])
             else FG.crepg c Incremental WTE.es8)
         as (FG.crepg c Incremental es_rem);
    CEI.ff_gen_end c;
    fold (rem_post c true);
    (c, true)
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// The example
/// ---------------------------------------------------------------------------

/// What the example ends with: after the seven events the run is not
/// trivial; at the end the code's state represents an idle run, and the end
/// theorems hold of it.
let ex_post (ok: bool) : slprop =
  if ok then (exists* (c: FG.gcs) (es: list event).
                FG.crepg c Incremental es **
                pure (T.Idle? (CF.xc es).ph /\ CE.end_ok CF.fc Incremental W.msize W.ywords es /\
                      EX.nontrivial (CF.xc (EX.pre 7))))
  else emp

/// The run after the seven events and the whole cycle.
let es7 : list event = EX.pre 7

/// **The cycle's start with no roots**, then a minor collection with one
/// young root during the cycle, then the cycle to its end; the end
/// theorems of the idle run that results.
#push-options "--z3rlimit 40"
divergent
fn cycle_rest (c: FG.gcs) (#es: erased (list event))
  requires FG.crepg c Incremental es ** pure (T.Idle? (CF.xc es).ph /\ SZ.v c.FG.tcap == 32 /\
                                              EX.nontrivial (CF.xc (EX.pre 7)))
  returns ok: bool
  ensures ex_post ok
{
  drop_roots c;
  dropped_roots es;
  X.no_roots (L.append es [ERoots []]);
  let vfa = new_vec #U64.t 0UL TM.fsz;
  let vq = new_vec #U64.t 0UL TM.fsz;
  let q : AC2.larray U64.t FA.queue_size = V.vec_to_array vq;
  rewrite (A.pts_to (V.vec_to_array vq) (Seq.create (SZ.v TM.fsz) 0UL)) as (A.pts_to q (Seq.create (SZ.v TM.fsz) 0UL));
  let vyr = new_vec #U64.t 0UL 0sz;
  let vmr = new_vec #U64.t 0UL 0sz;
  assert (pure (Seq.equal (Seq.create 0 0UL) (Seq.empty #U64.t)));
  let st = RT.start_rt c (V.vec_to_array vfa) q (V.vec_to_array vyr) 0sz (V.vec_to_array vmr) 0sz;
  with fv' qv'. assert (A.pts_to (V.vec_to_array vfa) fv' ** A.pts_to q qv');
  free_vec vfa;
  rewrite (A.pts_to q qv') as (A.pts_to (V.vec_to_array vq) qv');
  free_vec vq;
  free_vec vyr;
  free_vec vmr;
  if st {
    rewrite (if st then FG.crepg c Incremental (RT.started (L.append es [ERoots []]))
             else FG.stoppedg c Incremental (L.append (L.append es [ERoots []]) [EMinor]))
         as (FG.crepg c Incremental (RT.started (L.append es [ERoots []])));
    let ok = young_minor c;
    if ok {
      unfold (ymin_post c (RT.started (L.append es [ERoots []])) true);
      RT.finish_rt c;
      with tl. assert (FG.crepg c Incremental (L.append (L.append (ymin (RT.started (L.append es [ERoots []]))) [EMinor]) tl));
      CEI.ff_gen_end c;
      fold (ex_post true);
      true
    } else {
      rewrite (ymin_post c (RT.started (L.append es [ERoots []])) ok) as emp;
      fold (ex_post false);
      false
    }
  } else {
    rewrite (if st then FG.crepg c Incremental (RT.started (L.append es [ERoots []]))
             else FG.stoppedg c Incremental (L.append (L.append es [ERoots []]) [EMinor]))
         as (FG.stoppedg c Incremental (L.append (L.append es [ERoots []]) [EMinor]));
    drop_ (FG.stoppedg c Incremental (L.append (L.append es [ERoots []]) [EMinor]));
    fold (ex_post false);
    false
  }
}
#pop-options

/// **The example**: when the heap has at least 32 words and the nursery at
/// least 4, the run above, on a fresh state.
#push-options "--z3rlimit 40"
divergent
fn ffrt_example (_: unit)
  returns ok: bool
  ensures ex_post ok
{
  if (32 <= W.msize && 4 <= W.ywords) {
    let c = seven ();
    CEI.ff_gen_end c;
    EX.nontrivial7 ();
    EX.start7 ();
    // a whole cycle at once, roots [A]: the nursery is empty, so the minor
    // collection does not fail
    let vfa = new_vec #U64.t 0UL TM.fsz;
    let vq = new_vec #U64.t 0UL TM.fsz;
    let q : AC2.larray U64.t FA.queue_size = V.vec_to_array vq;
    rewrite (A.pts_to (V.vec_to_array vq) (Seq.create (SZ.v TM.fsz) 0UL)) as (A.pts_to q (Seq.create (SZ.v TM.fsz) 0UL));
    let vyr = new_vec #U64.t 0UL 0sz;
    let vmr = new_vec (W.concv I.vA) 1sz;
    assert (pure (Seq.equal (Seq.create 0 0UL) (Seq.empty #U64.t)));
    let full = RT.full_rt c (V.vec_to_array vfa) q (V.vec_to_array vyr) 0sz (V.vec_to_array vmr) 1sz;
    with fv' qv'. assert (A.pts_to (V.vec_to_array vfa) fv' ** A.pts_to q qv');
    free_vec vfa;
    rewrite (A.pts_to q qv') as (A.pts_to (V.vec_to_array vq) qv');
    free_vec vq;
    free_vec vyr;
    free_vec vmr;
    rewrite (if full then RT.cycled c Incremental es7 else FG.stoppedg c Incremental (L.append es7 [EMinor]))
         as (RT.cycled c Incremental es7);
    unfold RT.cycled;
    with rest. assert (FG.crepg c Incremental (L.append (RT.started es7) rest));
    // idle: a minor collection with one young root
    let ok = young_minor c;
    if ok {
      unfold (ymin_post c (L.append (RT.started es7) rest) true);
      let r = cycle_rest c;
      r
    } else {
      rewrite (ymin_post c (L.append (RT.started es7) rest) ok) as emp;
      fold (ex_post false);
      false
    }
  } else {
    fold (ex_post false);
    false
  }
}
#pop-options
