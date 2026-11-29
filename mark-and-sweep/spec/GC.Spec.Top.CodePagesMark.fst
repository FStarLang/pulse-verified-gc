/// ---------------------------------------------------------------------------
/// GC.Spec.Top.CodePagesMark - the pages mark, linked to akhil's Pulse mark
/// ---------------------------------------------------------------------------
///
/// Design doc §18.15 (the pages marking).  The pages code holds akhil's mark
/// cache (`GC.Gen.MarkState`) at the model's scan (`CodeFFGen.spof`), on the
/// page heap.  The model's mark and barrier are those of first-fit
/// (`ByteMark.bmark`, `ByteBarrier.bbarrier`), so the move-by-move link of
/// `CodeFFMark` (about heaps only) is used as it is; here, at a
/// configuration of the pages code's run (`CodePages`):
///   - akhil's slice needs the heap well formed, dense and its walk not
///     empty (`MarkSlice.heap_ok`): the page invariant while marking gives it
///     (`slice_heap`, by `Pages.Cycle.State.mc_walk`);
///   - L8, a slice: akhil's moves are the event `ESlice mvs` (none: no
///     event) (`slice_cfg`);
///   - the hand-over: when the slice says marking is over, the model has
///     nothing grey and nothing being scanned (`handover_ready`);
///   - L7, the start: idle, nothing is grey (`idle_no_grey`: a block not in
///     use is blue on a page heap); akhil's root darkening on any array with
///     the members of the model's start words is `EStart` (`start_cfg`);
///   - the mark cache across a page allocation and its Fill
///     (`alloc_cache`): while marking the new block is black and every block
///     in use is kept; the Fill writes the new block's body only.

module GC.Spec.Top.CodePagesMark

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Spec.Pages.Inv
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Low
open GC.Spec.Top.ByteFacts
open GC.Spec.Top.ByteWrite
open GC.Spec.Top.PagesAlloc
open GC.Spec.Top.Run
module M = GC.Spec.Top.Heap
module R = GC.Spec.Top.Rep
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module U64 = FStar.UInt64
module Seq = FStar.Seq
module I = GC.Spec.AllocIface
module Ph = GC.Spec.Phase
module MP = GC.Spec.MarkPhase
module S = GC.Spec.MarkPhase.Slice
module MS = GC.Gen.MarkState
module BM = GC.Spec.Top.ByteMark
module SMk = GC.Spec.Top.StepMark
module RI = GC.Spec.Top.RInv
module CR = GC.Spec.Top.CodeRun
module CP = GC.Spec.Top.CodePages
module CF = GC.Spec.Top.CodeFF
module G = GC.Spec.Top.CodeFFGen
module FMk = GC.Spec.Top.CodeFFMark
module FF = GC.Spec.Top.FFFill
module Own = GC.Spec.Top.CodePagesOwn
module PM = GC.Spec.Top.PagesMinor
module PSw = GC.Spec.Top.PagesSweep
module CS = GC.Spec.Pages.Cycle.State
module PA = GC.Spec.Pages.Allocator
module PPI = GC.Spec.Pages.PromoteInst
module AT = GC.Spec.Pages.AllocTag
module SI = GC.Spec.SweepInv
module MBP = GC.Impl.MarkBoundedPrecondition
module MStart = GC.Gen.MarkPhase.Start
module IDs = FStar.IndefiniteDescription

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

let pc : comps = CP.pc

let bmark_pc (_: unit) : Lemma (pc.m == BM.bmark) = ()

/// ---------------------------------------------------------------------------
/// The run while marking
/// ---------------------------------------------------------------------------

/// While marking, the model view represents the code's heap and the marking
/// invariant holds of it with the scan.
let mark_pre (sty: style) (es: list event)
  : Lemma (requires CP.good sty es /\ T.Marking? (CP.xc es).ph)
          (ensures (let x = CP.xc es in FMk.pre (CP.hof x) (mj x) (scan_of x) x.snap x.allocd))
  = let x = CP.xc es in
    CP.components ();
    CR.rinv_cur pc sty msize ywords es;
    CR.point pc sty msize ywords es;
    hyps_of_ok pc x EHandover;
    vw_views x;
    SMk.minv_of x

/// The scan is none exactly when akhil's position is.
let scan_none_iff (sty: style) (es: list event)
  : Lemma (requires CP.good sty es /\ T.Marking? (CP.xc es).ph)
          (ensures (None? (scan_of (CP.xc es)) <==> (G.spof (scan_of (CP.xc es))).MP.cur == 0UL))
  = let x = CP.xc es in
    mark_pre sty es;
    FMk.scan_blk (CP.hof x) (mj x) (scan_of x) x.snap x.allocd

/// **What the mark slice asks of the heap, while marking**: the page
/// invariant while marking gives a well-formed heap whose walk covers it.
let slice_heap (sty: style) (es: list event)
  : Lemma (requires CP.good sty es /\ T.Marking? (CP.xc es).ph)
          (ensures (let g = CP.hof (CP.xc es) in
                    well_formed_heap g /\ heap_objects_dense g /\ Seq.length (objects zero_addr g) > 0))
  = let x = CP.xc es in
    CP.good_inv sty es;
    CS.mc_walk (CP.hof x) (CP.sof x).ps

/// ---------------------------------------------------------------------------
/// L8: the slice as an event
/// ---------------------------------------------------------------------------

/// The moves of akhil's slice from `es` to the heap `g2` and position `sp2`.
let slice_mvs (es: list event) (g2: heap) (sp2: MP.scan_pos) : GTot (list T.move) =
  let x = CP.xc es in
  if IDs.strong_excluded_middle (exists (mvs: list T.move). FMk.slice_ok (CP.hof x) (mj x) (scan_of x) mvs g2 sp2)
  then IDs.indefinite_description_ghost (list T.move) (fun mvs -> FMk.slice_ok (CP.hof x) (mj x) (scan_of x) mvs g2 sp2)
  else []

/// **A slice of akhil's mark is the event `ESlice` of its moves**, or no
/// event when it made none.
#push-options "--fuel 1 --z3rlimit 40"
let slice_cfg (sty: style) (es: list event) (g2: heap) (sp2: MP.scan_pos)
  : Lemma (requires CP.good sty es /\ T.Marking? (CP.xc es).ph /\ (CP.xc es).stopped == false /\
                    S.mark_steps (CP.hof (CP.xc es)) (G.spof (scan_of (CP.xc es))) g2 sp2)
          (ensures (let x = CP.xc es in
                    let mvs = slice_mvs es g2 sp2 in
                    (mvs == [] ==> g2 == CP.hof x /\ sp2 == G.spof (scan_of x)) /\
                    (Cons? mvs ==>
                       CR.allowed pc sty x (ESlice mvs) /\ CP.good sty (L.append es [ESlice mvs]) /\
                       (let x' = CP.xc (L.append es [ESlice mvs]) in
                        x' == step pc x (ESlice mvs) /\
                        CP.hof x' == g2 /\ G.spof (scan_of x') == sp2 /\ x'.ph == x.ph /\
                        CP.sof x' == CP.sof x /\ x'.w.cyng == x.w.cyng /\ x'.w.crem == x.w.crem /\
                        x'.w.croots == x.w.croots /\ x'.stopped == x.stopped))))
  = let x = CP.xc es in
    mark_pre sty es;
    FMk.steps_list (CP.hof x) (mj x) (scan_of x) x.snap x.allocd g2 sp2;
    let mvs = slice_mvs es g2 sp2 in
    assert (FMk.slice_ok (CP.hof x) (mj x) (scan_of x) mvs g2 sp2);
    bmark_pc ();
    match mvs with
    | [] -> ()
    | _ :: _ ->
      CP.allowed_gc sty es (ESlice mvs);
      CP.snoc sty es (ESlice mvs)
#pop-options

/// ---------------------------------------------------------------------------
/// The hand-over
/// ---------------------------------------------------------------------------

/// **When akhil's slice says marking is over**, the hand-over is enabled:
/// nothing grey, nothing being scanned.
let handover_ready (sty: style) (es: list event) (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos)
  : Lemma (requires CP.good sty es /\ T.Marking? (CP.xc es).ph /\ MS.cache_off st ov p /\
                    GC.Spec.Mark.noGreyObjects (CP.hof (CP.xc es)) /\ MS.scan_of p == G.spof (scan_of (CP.xc es)))
          (ensures T.mark_done (mj (CP.xc es)) /\ None? (scan_of (CP.xc es)))
  = let x = CP.xc es in
    mark_pre sty es;
    scan_none_iff sty es;
    FMk.no_grey_model (CP.hof x) (mj x)

/// ---------------------------------------------------------------------------
/// L7: the start
/// ---------------------------------------------------------------------------

/// A grey block is not free: on a page heap free means blue.
#push-options "--z3rlimit 40"
let grey_not_free (s: pst) (g: heap) (obj: obj_addr)
  : Lemma (requires Seq.mem obj (objects zero_addr g) /\ is_gray obj g)
          (ensures pos (maddr obj) + 8 < heap_size /\ obj_of (maddr obj) == obj /\ pfree s g (maddr obj) == false)
  = let o = maddr obj in
    obj_maddr g obj;
    abs_is_block g o;
    abs_blue g o;
    GC.Spec.Mark.colors_exclusive obj g
#pop-options

/// A grey block of a model heap the bytes represent is in use.
#push-options "--z3rlimit 40"
let grey_in_use (s: pst) (g: heap) (m: M.mheap) (obj: obj_addr)
  : Lemma (requires Seq.mem obj (objects zero_addr g) /\ is_gray obj g /\ R.heq m (cabs g))
          (ensures (let o = maddr obj in
                    M.is_block m o /\ M.col_of m o == M.Grey /\ T.in_use pa s g m o))
  = FMk.blk g obj;
    FMk.grey_iff g obj;
    grey_not_free s g obj;
    let o = maddr obj in
    assert (m.M.hd o == (cabs g).M.hd o)
#pop-options

/// Nothing grey on the walk, both ways of saying it.
let no_grey_of (g: heap)
  : Lemma (requires forall (obj: obj_addr). Seq.mem obj (objects zero_addr g) ==> ~(is_gray obj g))
          (ensures SI.no_gray_objects g /\ GC.Spec.Mark.noGreyObjects g)
  = SI.no_gray_intro g

/// **Idle, nothing is grey**: a block in use is not dark (the run
/// invariant), and one not in use is blue (free means blue on a page heap).
#push-options "--z3rlimit 40"
let idle_no_grey (sty: style) (es: list event)
  : Lemma (requires CP.good sty es /\ T.Idle? (CP.xc es).ph)
          (ensures SI.no_gray_objects (CP.hof (CP.xc es)) /\ GC.Spec.Mark.noGreyObjects (CP.hof (CP.xc es)))
  = let x = CP.xc es in
    let g = CP.hof x in
    CP.components ();
    CR.rinv_cur pc sty msize ywords es;
    vw_views x;
    reveal_opaque (`%RI.r_col) (RI.r_col #pc);
    assert (R.heq (mj x) (cabs g));
    assert (forall (o: nat). RI.iu x (mj x) o ==> not (M.dark (M.col_of (mj x) o)));
    let one (obj: obj_addr) : Lemma (Seq.mem obj (objects zero_addr g) ==> ~(is_gray obj g))
      = if Seq.mem obj (objects zero_addr g) && is_gray obj g then begin
          let o = maddr obj in
          grey_in_use (CP.sof x) g (mj x) obj;
          assert (RI.iu x (mj x) o)
        end in
    FStar.Classical.forall_intro one;
    no_grey_of g
#pop-options

/// The model's start words are valid roots for akhil's darkening.
#push-options "--z3rlimit 40"
let start_kept (sty: style) (es: list event) (u: U64.t) (t: nat)
  : Lemma (requires CP.good sty es /\ Seq.mem u (BM.start_ws (BM.cview (CP.xc es).w)) /\
                    M.resolve (cabs (CP.hof (CP.xc es))) (ptr_b u) == Some t)
          (ensures kept (CP.xc es) t)
  = let x = CP.xc es in
    let g = CP.hof x in
    let wc = BM.cview x.w in
    CP.components ();
    CR.point pc sty msize ywords es;
    vw_views x;
    BM.start_facts g wc;
    assert (BM.hits g (BM.start_ws wc) t);
    BM.yrepr_heq (vw x).M.yng x.w.cyng;
    BM.outside_heq wc (vw x) t;
    let r : M.reach (vw x) t = M.RBase t () in
    FStar.Classical.exists_intro (fun (_: M.reach (vw x) t) -> True) r
#pop-options

/// Kept is not blue: in use, so not free, and free means blue.
#push-options "--z3rlimit 40"
let kept_not_blue (x: config pc) (t: nat)
  : Lemma (requires kept x t /\ M.is_block (cabs (CP.hof x)) t)
          (ensures pos t + 8 < heap_size /\ ~(is_blue (obj_of t) (CP.hof x)))
  = let g = CP.hof x in
    assert (M.is_block (abs g) t);
    assert (in_use_c x t == true);
    assert (pfree (CP.sof x) g t == false);
    abs_blue g t
#pop-options

#push-options "--z3rlimit 40"
let start_word (sty: style) (es: list event) (u: U64.t)
  : Lemma (requires CP.good sty es /\ Seq.mem u (BM.start_ws (BM.cview (CP.xc es).w)))
          (ensures MBP.root_valid_for_darkening (CP.hof (CP.xc es)) u)
  = let x = CP.xc es in
    let g = CP.hof x in
    let wc = BM.cview x.w in
    CP.components ();
    CR.point pc sty msize ywords es;
    vw_views x;
    BM.start_facts g wc;
    let Some t = M.resolve (cabs g) (ptr_b u) in
    start_kept sty es u t;
    ptr_decode u;
    let b = ptr_b u in
    resolve_pos g b t;
    kept_not_blue x t;
    resolve_abs_of_cabs g b t;
    assert (no_infix_tags (cabs g));
    no_infix_of_model g;
    ptr_resolve g b t;
    assert (obj_of b == u);
    assert (resolve_object (u <: obj_addr) g == obj_of t)
#pop-options

/// **The start is akhil's root darkening** on any array with the members of
/// the model's start words: valid roots for it, and the event `EStart`.
#push-options "--z3rlimit 40"
let start_cfg (sty: style) (es: list event) (rs: Seq.seq U64.t)
  : Lemma (requires CP.good sty es /\ T.Idle? (CP.xc es).ph /\ (CP.xc es).stopped == false /\
                    (forall (u: U64.t). Seq.mem u rs <==> Seq.mem u (BM.start_ws (BM.cview (CP.xc es).w))))
          (ensures (let x = CP.xc es in
                    (forall (i: nat). i < Seq.length rs ==> MBP.root_valid_for_darkening (CP.hof x) (Seq.index rs i)) /\
                    CR.allowed pc sty x EStart /\ CP.good sty (L.append es [EStart]) /\
                    (let x' = CP.xc (L.append es [EStart]) in
                     x' == step pc x EStart /\
                     CP.hof x' == MStart.darkened (CP.hof x) rs /\ x'.ph == T.Marking /\ scan_of x' == None /\
                     CP.sof x' == CP.sof x /\ x'.w.cyng == x.w.cyng /\ x'.w.crem == x.w.crem /\
                     x'.w.croots == x.w.croots /\ x'.stopped == x.stopped)))
  = let x = CP.xc es in
    let g = CP.hof x in
    let ws = BM.start_ws (BM.cview x.w) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires (start_word sty es));
    let vi (i: nat) : Lemma (i < Seq.length rs ==> MBP.root_valid_for_darkening g (Seq.index rs i))
      = if i < Seq.length rs then BM.mem_of_index rs i in
    FStar.Classical.forall_intro vi;
    FMk.darkened_mem g ws rs;
    FMk.low_prefix g Seq.empty ws (Seq.length ws) (Seq.length ws + 1);
    bmark_pc ();
    CP.allowed_gc sty es EStart;
    CP.snoc sty es EStart
#pop-options

/// ---------------------------------------------------------------------------
/// The mark cache across an allocation and its Fill
/// ---------------------------------------------------------------------------

/// The Fill writes only the new block's body.
let fill_only (g': heap) (x: obj_addr) (m: nat) (vs: list M.value)
  : Lemma (requires pos m + 8 == U64.v x /\ U64.v x + 8 * L.length vs <= heap_size /\
                    U64.v (wosize_of_object x g') == L.length vs)
          (ensures FF.body_only g' (CP.fill_from g' m 0 vs) x)
  = let one (a: hp_addr)
      : Lemma (U64.v a < U64.v x \/ U64.v a >= U64.v x + U64.v (wosize_of_object x g') * 8 ==>
               read_word (CP.fill_from g' m 0 vs) a == read_word g' a)
      = if U64.v a < U64.v x || U64.v a >= U64.v x + U64.v (wosize_of_object x g') * 8
        then CF.fill_body g' m 0 vs a in
    FStar.Classical.forall_intro one

/// **`EAlloc` (allocation and Fill) keeps the cache**, at every phase.
#push-options "--z3rlimit 40"
let alloc_cache (sty: style) (es: list event) (sz: M.size_t) (tag: M.tag_t) (vs: list M.value)
    (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EAlloc sz tag vs) /\
                    MS.mark_cache_ok (CP.hof (CP.xc es)) (Own.pph (CP.xc es).ph) st ov p)
          (ensures (let x = CP.xc es in
                    let x' = step pc x (EAlloc sz tag vs) in
                    MS.mark_cache_ok (CP.hof x') (Own.pph x'.ph) st ov p /\ x'.ms == x.ms /\ x'.ph == x.ph))
  = let x = CP.xc es in
    let g = CP.hof x in
    let (g', st', o) = AT.alloc_tag (iph x.ph) g (CP.sof x).ps sz (tg tag) in
    if o = 0UL then CP.alloc_none sty es sz tag vs
    else begin
      CP.alloc_some sty es sz tag vs;
      let x' = step pc x (EAlloc sz tag vs) in
      if T.Marking? x.ph then begin
        CP.good_inv sty es;
        tg_v tag;
        PPI.mark_alloc_ok g (CP.sof x).ps sz (tg tag);
        let xo : obj_addr = o in
        FMk.keeps_of g g';
        FStar.Classical.forall_intro (FStar.Classical.move_requires (FMk.no_new_grey g g' xo));
        MS.mark_cache_keeps_blocks g g' st ov p;
        MS.mark_cache_marking g' st ov p;
        fill_only g' xo (maddr o) vs;
        FF.body_heads g' (CP.hof x') xo;
        FMk.cache_heads g' (CP.hof x') st ov p;
        MS.mark_cache_marking (CP.hof x') st ov p
      end
      else MS.mark_cache_off g (CP.hof x') (Own.pph x.ph) (Own.pph x.ph) st ov p
    end
#pop-options

/// **Outside marking the cache is off**, whatever the heap and the phase.
let off_cache (g g': heap) (ph ph': T.phase pprog) (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos)
  : Lemma (requires MS.mark_cache_ok g (Own.pph ph) st ov p /\ ~(T.Marking? ph) /\ ~(T.Marking? ph'))
          (ensures MS.mark_cache_ok g' (Own.pph ph') st ov p)
  = MS.mark_cache_off g g' (Own.pph ph) (Own.pph ph') st ov p
