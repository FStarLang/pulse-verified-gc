/// ---------------------------------------------------------------------------
/// GC.Spec.Top.FFRtExample - the model's side of the first-fit runtime
/// wrappers' example
/// ---------------------------------------------------------------------------
///
/// Design doc §18.31 (route D, checkpoint D2; vacuity rule).  The example
/// (`GC.Impl.FFRtExample`) runs the runtime's wrappers (`GC.Impl.FFRt`)
/// and minor collections with one young root.  Here what it needs of the
/// model, for any run of the first-fit code in the incremental style (as
/// `GC.Spec.Top.PagesRtExample` for the pages code):
///   - the last event of a run is the model's step (`last_step`);
///   - the program may clear its roots (`nil_allowed`) and allocate a young
///     block holding the integer 1 (`yalloc_ok`);
///   - after that allocation, from no roots, the promotion's young roots are
///     one word, the new block's, 8 below the nursery's bump pointer
///     (`yroot_word`);
///   - with no roots, there is no young root and no major one (`no_roots`).

module GC.Spec.Top.FFRtExample

open GC.Spec.Top.Word
open GC.Spec.Top.Run
module L = FStar.List.Tot
module U64 = FStar.UInt64
module Seq = FStar.Seq
module M = GC.Spec.Top.Heap
module T = GC.Spec.Top.Iface
module CR = GC.Spec.Top.CodeRun
module RA = GC.Spec.Top.RunApp
module CF = GC.Spec.Top.CodeFF
module Y = GC.Spec.Top.Young
module LV = GC.Spec.Top.PagesLive
module BM = GC.Spec.Top.ByteMark
module Gl = GC.Spec.Top.CodeFFGlue

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// The integer 1.
let i1 : M.value = M.VInt 1

/// The young allocation of the example: one field, the integer 1.
let ey : event = EYoungAlloc 1 0 [i1]

/// The last event of a run was allowed where it ran.
#push-options "--fuel 1"
let allowed_last (sty: style) (es: list event) (e: event)
  : Lemma (requires CF.good sty (L.append es [e])) (ensures CR.allowed CF.fc sty (CF.xc es) e)
  = let n = L.length es in
    let es' = L.append es [e] in
    L.append_length es [e];
    RA.take_app_le n es [e];
    CR.take_all es;
    L.append_l_nil es;
    RA.at_pre CF.fc msize ywords es' n [] n;
    RA.index_app_ge es [e] 0
#pop-options

/// **The last event of a run is the model's step.**
let last_step (sty: style) (es: list event) (e: event)
  : Lemma (requires CF.good sty es /\ CF.good sty (L.append es [e]))
          (ensures CF.xc (L.append es [e]) == step CF.fc (CF.xc es) e)
  = allowed_last sty es e;
    CF.components ();
    CR.snoc CF.fc sty msize ywords es e

/// A configuration of a run has a world.
let views_of (sty: style) (es: list event)
  : Lemma (requires CF.good sty es)
          (ensures has_view (CF.xc es) /\ views (CF.xc es) (vw (CF.xc es)))
  = CF.components ();
    CR.rinv_cur CF.fc sty msize ywords es;
    vw_views (CF.xc es)

/// **The program may drop its roots**, in any phase.
#push-options "--fuel 1"
let nil_allowed (es: list event)
  : Lemma (requires CF.good Incremental es)
          (ensures CR.allowed CF.fc Incremental (CF.xc es) (ERoots []))
  = views_of Incremental es
#pop-options

/// The integer 1 is a word.
let i1_storable (_: unit) : Lemma (storable_w i1 == true)
  = base_facts ()

/// The Fill [1] is the program's: the integer is a value, and a word.
#push-options "--fuel 2 --ifuel 2"
let value1 (w: M.world) : Lemma (value_ok w i1) = ()

let fill1 (w: M.world) : Lemma (fill_ok w 0 [i1])
  = value1 w;
    let f (i: nat) : Lemma (i < L.length [i1] ==> value_ok w (L.index [i1] i))
      = if i < L.length [i1] then (assert (i == 0); assert (L.index [i1] 0 == i1)) in
    FStar.Classical.forall_intro f

let store1 (_: unit) : Lemma (GC.Spec.Top.Rep.storable_all CF.fc.r [i1])
  = i1_storable ()

/// The young allocation of 1 is the program's in any world.
let ey_w (w: M.world) : Lemma (mutator_ok_w CF.fc w ey)
  = fill1 w; store1 (); assert (L.length [i1] == 1)
#pop-options

/// **The program may allocate a young block holding 1**, in any phase.
let yalloc_ok (es: list event)
  : Lemma (requires CF.good Incremental es)
          (ensures style_ok Incremental (CF.xc es) ey /\ mutator_ok (CF.xc es) ey)
  = views_of Incremental es;
    ey_w (vw (CF.xc es))

/// The Fill [1]: one value, a word.
#push-options "--fuel 2"
let one_fill (_: unit)
  : Lemma (L.length [i1] == 1 /\ (forall (v: M.value). L.memP v [i1] ==> storable_w v))
  = i1_storable ()
#pop-options

/// The new block is a block of the nursery's reading.
#push-options "--z3rlimit 40"
let fresh_block (m: M.mheap) (ms ms': GC.Gen.MinorHeap.minor_state) (a: nat)
  : Lemma (requires Y.yrepr m ms /\ Y.yalloc ms 1 0 [i1] == Some (a, ms'))
          (ensures M.resolve (Y.ycabs ms') a == Some a /\ 8 * a + 16 <= GC.Gen.Base.minor_heap_size /\
                   U64.v ms'.GC.Gen.MinorHeap.bump == 8 * a + 16)
  = one_fill ();
    Y.yalloc_repr m ms 1 0 [i1];
    BM.yrepr_heq (M.young_alloc m a 1 0 [i1]) ms';
    BM.yrepr_heq m ms;
    FStar.Math.Lemmas.lemma_div_exact (U64.v ms.GC.Gen.MinorHeap.bump) 8;
    base_facts ();
    assert (M.is_block (M.young_alloc m a 1 0 [i1]) a);
    assert (M.is_block (Y.ycabs ms') a)
#pop-options

/// One young root, a block of the nursery: its word, 8 below `b`.
#push-options "--fuel 2"
let word_eq (y: M.mheap) (a: nat) (b: U64.t)
  : Lemma (requires M.resolve y a == Some a /\ 8 * a + 16 <= GC.Gen.Base.minor_heap_size /\ U64.v b == 8 * a + 16)
          (ensures U64.v b >= 16 /\ LV.yroots y [M.VPtr (M.Young a)] == Seq.create 1 (U64.sub b 8UL))
  = Y.msz ();
    assert (LV.yword y (M.VPtr (M.Young a)) == Seq.create 1 (U64.uint_to_t (8 * a + 8)));
    assert (U64.v (U64.sub b 8UL) == 8 * a + 8);
    U64.v_inj (U64.sub b 8UL) (U64.uint_to_t (8 * a + 8));
    assert (LV.yroots y [] == Seq.empty);
    assert (LV.yroots y [M.VPtr (M.Young a)] ==
            Seq.append (LV.yword y (M.VPtr (M.Young a))) (LV.yroots y []));
    Seq.append_empty_r (Seq.create 1 (U64.uint_to_t (8 * a + 8)));
    assert (Seq.equal (LV.yroots y [M.VPtr (M.Young a)]) (Seq.create 1 (U64.sub b 8UL)))
#pop-options

/// **After the young allocation, from no roots, the promotion's young roots
/// are the new block's word**, 8 below the bump pointer `b`.
#push-options "--z3rlimit 40"
let yroot_word (es: list event) (b: U64.t)
  : Lemma (requires CF.good Incremental es /\ CF.good Incremental (L.append es [ey]) /\
                    (CF.xc es).w.croots == [] /\
                    (CF.xc (L.append es [ey])).w.cyng.GC.Gen.MinorHeap.bump == b)
          (ensures U64.v b >= 16 /\
                   LV.yroots (Y.ycabs (CF.xc (L.append es [ey])).w.cyng) (CF.xc (L.append es [ey])).w.croots ==
                   Seq.create 1 (U64.sub b 8UL))
  = let x = CF.xc es in
    last_step Incremental es ey;
    allowed_last Incremental es ey;
    views_of Incremental es;
    let Some (a, ms') = Y.yalloc x.w.cyng 1 0 [i1] in
    fresh_block (vw x).M.yng x.w.cyng ms' a;
    let x' = CF.xc (L.append es [ey]) in
    assert (x'.w.cyng == ms' /\ x'.w.croots == [M.VPtr (M.Young a)]);
    word_eq (Y.ycabs ms') a b
#pop-options

/// **No roots: no young root, and no major one.**
#push-options "--fuel 1"
let no_roots (es: list event)
  : Lemma (requires (CF.xc es).w.croots == [])
          (ensures LV.yroots (Y.ycabs (CF.xc es).w.cyng) (CF.xc es).w.croots == Seq.empty /\
                   Gl.mr_ok es Seq.empty)
  = let none (u: U64.t) : Lemma (Seq.mem u (Seq.empty #U64.t) == false) =
      assert (Seq.length (Seq.empty #U64.t) == 0);
      assert (Seq.Properties.count u (Seq.empty #U64.t) == 0)
    in
    FStar.Classical.forall_intro none
#pop-options
