/// ---------------------------------------------------------------------------
/// GC.Spec.Top.PagesRtExample - the model's side of the runtime wrappers'
/// example
/// ---------------------------------------------------------------------------
///
/// Design doc §18.22 (vacuity rule).  The example
/// (`GC.Impl.Pages.TopRtExample`) runs the runtime's wrappers
/// (`GC.Impl.Pages.TopRt`) and, in each phase, a minor collection with one
/// young root.  Here what it needs of the model, for any run of the pages
/// code in the incremental style:
///   - the last event of a run is the model's step (`last_step`);
///   - the program may clear its roots (`nil_allowed`) and allocate a young
///     block holding the integer 1 (`yalloc_ok`);
///   - after that allocation, from no roots, the promotion's young roots are
///     one word, the new block's, 8 below the nursery's bump pointer
///     (`yroot_word`).

module GC.Spec.Top.PagesRtExample

open GC.Spec.Top.Word
open GC.Spec.Top.Run
open GC.Spec.Top.PWPre
module L = FStar.List.Tot
module U64 = FStar.UInt64
module Seq = FStar.Seq
module M = GC.Spec.Top.Heap
module T = GC.Spec.Top.Iface
module R = GC.Spec.Top.Rep
module CR = GC.Spec.Top.CodeRun
module CP = GC.Spec.Top.CodePages
module PE = GC.Spec.Top.CodePagesExample
module Y = GC.Spec.Top.Young
module LV = GC.Spec.Top.PagesLive
module BM = GC.Spec.Top.ByteMark
module PWI = GC.Spec.Top.PWInc

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// The young allocation of the example: one field, the integer 1.
let ey : event = EYoungAlloc 1 0 [i1]

/// **The last event of a run is the model's step.**
let last_step (sty: style) (es: list event) (e: event)
  : Lemma (requires CP.good sty es /\ CP.good sty (L.append es [e]))
          (ensures CP.xc (L.append es [e]) == step CP.pc (CP.xc es) e)
  = PE.allowed_last sty es e;
    CP.components ();
    CR.snoc CP.pc sty msize ywords es e

/// A configuration of a run has a world.
let views_of (sty: style) (es: list event)
  : Lemma (requires CP.good sty es)
          (ensures has_view (CP.xc es) /\ views (CP.xc es) (vw (CP.xc es)))
  = CP.components ();
    CR.rinv_cur CP.pc sty msize ywords es;
    vw_views (CP.xc es)

/// **The program may drop its roots**, in any phase.
#push-options "--fuel 1"
let nil_allowed (es: list event)
  : Lemma (requires CP.good Incremental es /\ (CP.xc es).stopped == false)
          (ensures CR.allowed CP.pc Incremental (CP.xc es) (ERoots []))
  = views_of Incremental es
#pop-options

/// The integer 1 is a word.
let i1_storable (_: unit) : Lemma (storable_w i1 == true)
  = base_facts ()

/// **The program may allocate a young block holding 1**, in any phase.
let yalloc_ok (es: list event)
  : Lemma (requires CP.good Incremental es)
          (ensures style_ok Incremental (CP.xc es) ey /\ mutator_ok (CP.xc es) ey)
  = views_of Incremental es;
    i1_storable ();
    PWI.mut_y (vw (CP.xc es)) i1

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
  : Lemma (requires CP.good Incremental es /\ CP.good Incremental (L.append es [ey]) /\
                    (CP.xc es).w.croots == [] /\
                    (CP.xc (L.append es [ey])).w.cyng.GC.Gen.MinorHeap.bump == b)
          (ensures U64.v b >= 16 /\
                   LV.yroots (Y.ycabs (CP.xc (L.append es [ey])).w.cyng) (CP.xc (L.append es [ey])).w.croots ==
                   Seq.create 1 (U64.sub b 8UL))
  = let x = CP.xc es in
    last_step Incremental es ey;
    PE.allowed_last Incremental es ey;
    views_of Incremental es;
    let Some (a, ms') = Y.yalloc x.w.cyng 1 0 [i1] in
    fresh_block (vw x).M.yng x.w.cyng ms' a;
    let x' = CP.xc (L.append es [ey]) in
    assert (x'.w.cyng == ms' /\ x'.w.croots == [M.VPtr (M.Young a)]);
    word_eq (Y.ycabs ms') a b
#pop-options
