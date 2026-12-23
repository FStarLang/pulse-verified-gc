/// ---------------------------------------------------------------------------
/// GC.Spec.Top.CodePagesOwn - the pages minor collection on the table with
/// repeats, as the model's step
/// ---------------------------------------------------------------------------
///
/// Design doc §18.15 (the pages marking).  The Pulse collection of pages
/// (`GC.Impl.Pages.Minor.minor_collect`) computes `Promote.collect` of the
/// phase's allocator on the roots the code builds (the program's young roots,
/// then the table's young words, repeats included: `CodePagesDup.rsd`), with
/// `ok` exactly when no allocation failed.  Here, at a configuration of the
/// pages code's run (`CodePages`):
///   - `own_pre`: what the collection asks, from the run invariant;
///   - `own_ok`: when no allocation failed on the code's roots, none failed
///     on the model's (`PromoteRepOk`, for any allocator), and the
///     collection's heap and page state are the model's `EMinor`;
///   - `own_roots`: the rewritten young roots, with the caller's major roots,
///     are the start's roots (`roots_after`);
///   - `own_cache`: akhil's mark cache across the collection: while marking
///     every block in use keeps its header and no grey object appears (the
///     copies are black); otherwise it is off;
///   - `own_empty`: on the empty nursery nothing is attempted, so no
///     allocation fails.

module GC.Spec.Top.CodePagesOwn

open FStar.Seq
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.RefTable
open GC.Spec.Pages.Inv
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Low
open GC.Spec.Top.ByteFacts
open GC.Spec.Top.PagesAlloc
open GC.Spec.Top.PagesReplay
open GC.Spec.Top.Run
module M = GC.Spec.Top.Heap
module R = GC.Spec.Top.Rep
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module U64 = FStar.UInt64
module Ph = GC.Spec.Phase
module P = GC.Spec.Pages.Promote
module PL = GC.Spec.Pages.Promote.Loop
module Fl = GC.Spec.Pages.Promote.Fail
module Gd = GC.Spec.Pages.Promote.Guard
module Fo = GC.Spec.Pages.Promote.Follow
module Col = GC.Spec.Pages.Promote.Collect
module PR = GC.Spec.Top.PromoteRun
module PU = GC.Spec.Top.PromoteUpdate
module Y = GC.Spec.Top.Young
module LV = GC.Spec.Top.PagesLive
module BM = GC.Spec.Top.ByteMark
module PM = GC.Spec.Top.PagesMinor
module D = GC.Spec.Top.PagesDone
module F = GC.Spec.Top.PagesFwd
module Rw = GC.Spec.Top.PagesRw
module CG = GC.Spec.Top.CodeGuard
module CR = GC.Spec.Top.CodeRun
module CP = GC.Spec.Top.CodePages
module CM = GC.Spec.Top.CodeMinor
module RI = GC.Spec.Top.RInv
module SM = GC.Spec.Top.StepMinor
module FMi = GC.Spec.Top.CodeFFMinor
module FOwn = GC.Spec.Top.CodeFFOwn
module Dup = GC.Spec.Top.CodeFFDup
module Gl = GC.Spec.Top.CodeFFGlue
module PD = GC.Spec.Top.CodePagesDup
module PRO = GC.Spec.Top.PromoteRepOk
module MS = GC.Gen.MarkState
module MM = GC.Spec.MarkPhase.Mutator
module Mark = GC.Spec.Mark
module GP = GC.Gen.Promote
module FM0 = GC.Spec.Top.FFWMinor0

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

let pc : comps = CP.pc

/// The phase, as akhil's mark cache reads it (only `Marking` matters).
let pph (ph: T.phase pprog) : Ph.gc_phase =
  match ph with
  | T.Idle -> Ph.Idle
  | T.Marking -> Ph.Marking
  | T.Sweeping _ -> Ph.Sweeping 0UL

/// The allocator of the collection, the code's roots, and the collection on
/// them.
let tl (x: config pc) : P.tal pstate = CM.mtal x
let rs (x: config pc) (tv: seq U64.t) (n: nat) : GTot (seq U64.t) = PD.rsd x tv n

let ocs (x: config pc) (tv: seq U64.t) (n: nat) : GTot (P.gstate pstate) =
  P.promote (tl x) x.w.cyng (CP.hof x) (CP.sof x).ps (rs x tv n)

let ores (x: config pc) (tv: seq U64.t) (n: nat) : GTot (P.gresult pstate) =
  P.collect (tl x) x.w.cyng (CP.hof x) (CP.sof x).ps (rs x tv n)

let ofailed (x: config pc) (tv: seq U64.t) (n: nat) : GTot bool =
  Fl.failed (tl x) x.w.cyng (CP.hof x) (CP.sof x).ps (rs x tv n)

/// The model's promotion.
let mcs (x: config pc) : GTot (P.gstate pstate) =
  P.promote (CM.mtal x) x.w.cyng (CP.hof x) (CP.sof x).ps (CM.mroots x)

/// ---------------------------------------------------------------------------
/// What the collection asks
/// ---------------------------------------------------------------------------

/// The model's start: the promotion's weak context, on the model's roots,
/// the nursery's guards where followed.
#push-options "--z3rlimit 40"
let start_facts (sty: style) (es: list event)
  : Lemma (requires CP.good sty es)
          (ensures (let x = CP.xc es in
                    let ms = x.w.cyng in
                    PL.ctx_w (tl x) ms (CP.hof x) /\ (tl x).P.inv (CP.hof x) (CP.sof x).ps /\
                    PL.cpre_w (tl x) ms (CP.hof x) (CP.sof x).ps (CM.mroots x) /\
                    Gd.fields_gd ms /\ Gd.roots_gd ms (CM.mroots x)))
  = let x = CP.xc es in
    CP.components ();
    CR.rinv_cur pc sty msize ywords es;
    CR.point pc sty msize ywords es;
    CP.gl_ok x;
    SM.minor_pre_of x;
    vw_views x;
    PM.ctx_start x.ph (CP.sof x) x.w (vw x);
    PM.views x.w (vw x);
    CM.yres x;
    CG.fields_gd_of (vw x).M.yng x.w.cyng;
    CG.roots_gd_of (BM.cview x.w) x.w.cyng
#pop-options

/// The code's roots have the members of the model's: followed safely, the
/// guards hold.
#push-options "--z3rlimit 40"
let rs_facts (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem)
          (ensures (let x = CP.xc es in
                    Fo.roots_follow x.w.cyng (rs x tv n) /\ Gd.roots_gd x.w.cyng (rs x tv n) /\
                    (forall (u: U64.t). Seq.mem u (rs x tv n) ==> Fo.follow_ok x.w.cyng u) /\
                    (forall (u: U64.t). Seq.mem u (rs x tv n) <==> Seq.mem u (CM.mroots x))))
  = let x = CP.xc es in
    let ms = x.w.cyng in
    start_facts sty es;
    FStar.Classical.forall_intro (PD.rsd_mem sty es tv n sl);
    FOwn.idx_to_mem (CM.mroots x) (Fo.follow_ok ms);
    FOwn.idx_to_mem (CM.mroots x) (Gd.gd_ok ms);
    FOwn.mem_to_idx (rs x tv n) (Fo.follow_ok ms);
    FOwn.mem_to_idx (rs x tv n) (Gd.gd_ok ms)
#pop-options

/// **What the collection asks, at every point of the code's run**: the
/// promotion's start read only where it follows, the guards at the scanned
/// fields and at the code's roots, the table sound and covering.
#push-options "--z3rlimit 40"
let own_pre (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem)
          (ensures (let x = CP.xc es in
                    let ms = x.w.cyng in
                    PL.cpre_w (tl x) ms (CP.hof x) (CP.sof x).ps (rs x tv n) /\
                    Gd.fields_gd ms /\ Gd.roots_gd ms (rs x tv n) /\
                    ref_table_sound_with (tl x).P.free (CP.hof x) tv n /\
                    ref_table_covers_with (tl x).P.free (CP.hof x) tv n /\
                    n <= Seq.length tv /\
                    (forall (k: nat). k < n ==> U64.v (Seq.index tv k) % 8 == 0 /\ U64.v (Seq.index tv k) < heap_size)))
  = start_facts sty es;
    eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl (CP.xc es).w.crem
    with begin
      rs_facts sty es tv n sl;
      PD.tbl_sound_d sty es tv n sl;
      PD.tbl_covers_d sty es tv n sl;
      FStar.Classical.forall_intro (FStar.Classical.move_requires (PD.tbl_addrs_d sty es tv n sl))
    end
#pop-options

/// ---------------------------------------------------------------------------
/// The collection, when no allocation failed
/// ---------------------------------------------------------------------------

/// **No allocation failed on the code's roots**: none failed on the model's,
/// and the promotion is the model's.
#push-options "--z3rlimit 40"
let own_promote (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem /\
                    ~(ofailed (CP.xc es) tv n))
          (ensures (let x = CP.xc es in
                    ocs x tv n == mcs x /\ ~(CM.mfailed x) /\
                    (ores x tv n).P.rmajor == (CM.mres x).P.rmajor /\ (ores x tv n).P.rst == (CM.mres x).P.rst /\
                    (forall (u: U64.t). Seq.mem u (rs x tv n) <==> Seq.mem u (CM.mroots x))))
  = let x = CP.xc es in
    let ms = x.w.cyng in
    start_facts sty es;
    eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl (CP.xc es).w.crem
    with begin
      rs_facts sty es tv n sl;
      let r = PD.rep_tbl sty es tv n sl in
      PRO.promote_rep_ok (tl x) ms (CP.hof x) (CP.sof x).ps (rs x tv n) (CM.mroots x) r
    end
#pop-options

/// **When no allocation failed, the collection is the model's `EMinor`**:
/// its heap and page state, the nursery reset, no remembered slot, the
/// phase and the mark state unchanged.
#push-options "--z3rlimit 40"
let own_ok (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem /\
                    ~(ofailed (CP.xc es) tv n) /\ (CP.xc es).stopped == false)
          (ensures (let x = CP.xc es in
                    let x' = CP.xc (L.append es [EMinor]) in
                    let r = ores x tv n in
                    CP.good sty (L.append es [EMinor]) /\ x' == step pc x EMinor /\ ~(CM.mfailed x) /\
                    CP.hof x' == r.P.rmajor /\ (CP.sof x').ps == r.P.rst /\
                    x'.w.cyng == minor_reset x.w.cyng /\ x'.w.crem == [] /\
                    x'.ph == x.ph /\ x'.ms == x.ms /\ x'.stopped == x.stopped /\ CM.rem_ok x'))
  = let x = CP.xc es in
    own_promote sty es tv n;
    CM.minor_cfg x;
    CP.allowed_gc sty es EMinor;
    CP.snoc sty es EMinor;
    CM.rem_nil (CP.xc (L.append es [EMinor]))
#pop-options

/// ---------------------------------------------------------------------------
/// The start's roots
/// ---------------------------------------------------------------------------

/// The caller's major roots: exactly the words of the major roots.
let mr_ok (es: list event) (mr: seq U64.t) : prop =
  forall (u: U64.t). Seq.mem u mr <==>
    (exists (a: nat). L.memP (M.VPtr (M.Major a)) (CP.xc es).w.croots /\ u == concv (M.VPtr (M.Major a)))

/// The number of the program's young roots.
let kof (es: list event) : GTot nat = Seq.length (LV.yroots (Y.ycabs (CP.xc es).w.cyng) (CP.xc es).w.croots)

/// **After the collection**: the rewritten young roots and the caller's
/// major roots have the members of the roots' major words.
let roots_after (es: list event) (mr rs2: seq U64.t) : prop =
  kof es <= Seq.length rs2 /\
  (mr_ok es mr ==>
     (forall (u: U64.t). Seq.mem u (Seq.append (Seq.slice rs2 0 (kof es)) mr) <==>
        Seq.mem u (BM.root_ws (cabs (CP.hof (CP.xc (L.append es [EMinor])))) (CP.xc (L.append es [EMinor])).w.croots)))

/// **`EMinor`'s roots**: the model's forwarding of the roots.
let minor_roots_cfg (x: config pc)
  : Lemma (requires CP.lo_ok x /\ ~(CM.mfailed x))
          (ensures (step pc x EMinor).w.croots ==
                   L.map (T.fwdv (Y.ycabs x.w.cyng) (F.fwd_of (D.cps_of x.ph (CP.sof x) x.w))) x.w.croots)
  = CP.gl_ok x

/// The `Done` case's start, at a configuration of the code's run whose
/// promotion failed no allocation.
#push-options "--z3rlimit 40"
let dpre_x (sty: style) (es: list event)
  : Lemma (requires CP.good sty es /\ ~(CM.mfailed (CP.xc es)))
          (ensures (let x = CP.xc es in
                    D.dpre x.ph (CP.sof x) x.w (vw x) /\ D.cs_of x.ph (CP.sof x) x.w == mcs x))
  = let x = CP.xc es in
    CP.components ();
    CR.rinv_cur pc sty msize ywords es;
    CP.gl_ok x;
    SM.minor_pre_of x;
    vw_views x;
    reveal_opaque (`%D.dpre) (D.dpre x.ph (CP.sof x) x.w (vw x))
#pop-options

/// The nursery's facts, from the `Done` case's start.
let ny_facts (sty: style) (es: list event)
  : Lemma (requires D.dpre (CP.xc es).ph (CP.sof (CP.xc es)) (CP.xc es).w (vw (CP.xc es)))
          (ensures (let y = Y.ycabs (CP.xc es).w.cyng in
                    Y.yrepr y (CP.xc es).w.cyng /\ M.young_ok y /\ y.M.size == ywords))
  = let x = CP.xc es in
    let cw = x.w in
    D.closure_intro x.ph (CP.sof x) cw (vw x);
    reveal_opaque (`%D.closure)
      (D.closure cw (D.cs_of x.ph (CP.sof x) cw) (LV.live (BM.cview cw) cw.T.cyng)
         (gl cw.T.cmaj (CP.sof x)) (CP.sof x).ps (ptal x.ph (CP.sof x)))

/// **A young root's rewritten word** is the word of its forwarded value.
#push-options "--z3rlimit 40"
let young_root_word (sty: style) (es: list event) (a o: nat)
  : Lemma (requires CP.good sty es /\
                    (let x = CP.xc es in
                     ~(CM.mfailed x) /\
                     L.memP (M.VPtr (M.Young a)) x.w.croots /\
                     M.resolve (Y.ycabs x.w.cyng) a == Some o /\ 8 * a + 16 <= minor_heap_size))
          (ensures (Y.msz ();
                    let x = CP.xc es in
                    let f = U64.uint_to_t (8 * a + 8) in
                    Seq.mem f (LV.yroots (Y.ycabs x.w.cyng) x.w.croots) /\
                    (exists (c: nat). F.fwd_of (D.cps_of x.ph (CP.sof x) x.w) o == Some c /\
                       GP.rewrite_root f (mcs x).P.fwd == concv (M.VPtr (M.Major (c + (a - o)))))))
  = let x = CP.xc es in
    let ms = x.w.cyng in
    let y = Y.ycabs ms in
    Y.msz ();
    let f = U64.uint_to_t (8 * a + 8) in
    dpre_x sty es;
    D.yroots_mem y x.w.croots a;
    Seq.lemma_mem_append (LV.yroots y x.w.croots) (LV.yrem (cabs (CP.hof x)) y x.w.crem);
    D.end_sok x.ph (CP.sof x) x.w (vw x);
    D.root_covered ms (mcs x) (CM.mroots x) f;
    LV.young_word a;
    CM.yng_heq sty es a;
    Rw.rw_live x.ph (CP.sof x) x.w (vw x) f a o;
    eliminate exists (c: nat). F.fwd_of (D.cps_of x.ph (CP.sof x) x.w) o == Some c /\
                               PU.rw (mcs x).P.fwd f == (mcs x).P.fwd f /\
                               absv ((mcs x).P.fwd f) == M.VPtr (M.Major (c + (a - o)))
    with FMi.concv_ptr ((mcs x).P.fwd f)
#pop-options

/// Every major root of a configuration of the code's run resolves.
#push-options "--z3rlimit 40"
let res_root_x (sty: style) (es: list event) (a: nat)
  : Lemma (requires CP.good sty es /\ L.memP (M.VPtr (M.Major a)) (CP.xc es).w.croots)
          (ensures Some? (M.resolve (cabs (CP.hof (CP.xc es))) a))
  = let x = CP.xc es in
    CP.components ();
    CR.rinv_cur pc sty msize ywords es;
    vw_views x;
    PM.views x.w (vw x);
    RI.res_root (vw x) (M.VPtr (M.Major a));
    CM.resolve_heq (vw x).M.maj (cabs (CP.hof x)) a
#pop-options

/// The configuration after `EMinor`, when no allocation failed.
#push-options "--z3rlimit 40"
let after_minor (sty: style) (es: list event)
  : Lemma (requires CP.good sty es /\ ~(CM.mfailed (CP.xc es)) /\ (CP.xc es).stopped == false)
          (ensures (let x = CP.xc es in
                    let x' = CP.xc (L.append es [EMinor]) in
                    CP.good sty (L.append es [EMinor]) /\
                    x'.w.croots == L.map (T.fwdv (Y.ycabs x.w.cyng) (F.fwd_of (D.cps_of x.ph (CP.sof x) x.w))) x.w.croots))
  = let x = CP.xc es in
    CM.minor_cfg x;
    minor_roots_cfg x;
    CP.allowed_gc sty es EMinor;
    CP.snoc sty es EMinor
#pop-options

/// A young root among the first `k`: its rewritten word is the word of a
/// major root after.
#push-options "--z3rlimit 40"
let young_after (sty: style) (es: list event) (i: nat)
  : Lemma (requires CP.good sty es /\
                    (let x = CP.xc es in
                     ~(CM.mfailed x) /\
                     i < Seq.length (LV.yroots (Y.ycabs x.w.cyng) x.w.croots)))
          (ensures (let x = CP.xc es in
                    let y = Y.ycabs x.w.cyng in
                    exists (a': nat).
                      L.memP (M.VPtr (M.Major a')) (L.map (T.fwdv y (F.fwd_of (D.cps_of x.ph (CP.sof x) x.w))) x.w.croots) /\
                      GP.rewrite_root (Seq.index (CM.mroots x) i) (mcs x).P.fwd == concv (M.VPtr (M.Major a'))))
  = let x = CP.xc es in
    let y = Y.ycabs x.w.cyng in
    let ys = LV.yroots y x.w.croots in
    let fm = F.fwd_of (D.cps_of x.ph (CP.sof x) x.w) in
    Seq.lemma_index_app1 ys (LV.yrem (cabs (CP.hof x)) y x.w.crem) i;
    let f = Seq.index ys i in
    BM.mem_of_index ys i;
    FMi.yroots_char y x.w.croots f;
    eliminate exists (a o: nat). L.memP (M.VPtr (M.Young a)) x.w.croots /\ M.resolve y a == Some o /\
                                8 * a + 16 <= minor_heap_size /\ U64.v f == 8 * a + 8
    with begin
      Y.msz ();
      U64.v_inj f (U64.uint_to_t (8 * a + 8));
      young_root_word sty es a o;
      eliminate exists (c: nat). fm o == Some c /\
                                 GP.rewrite_root f (mcs x).P.fwd == concv (M.VPtr (M.Major (c + (a - o))))
      with begin
        assert (T.fwdv y fm (M.VPtr (M.Young a)) == M.VPtr (M.Major (c + (a - o))));
        L.memP_map_intro (T.fwdv y fm) (M.VPtr (M.Young a)) x.w.croots
      end
    end
#pop-options

/// A major root after: one before, or a young root among the first `k`,
/// rewritten.
#push-options "--z3rlimit 40"
let major_after (sty: style) (es: list event) (a': nat)
  : Lemma (requires CP.good sty es /\
                    (let x = CP.xc es in
                     let y = Y.ycabs x.w.cyng in
                     ~(CM.mfailed x) /\
                     L.memP (M.VPtr (M.Major a')) (L.map (T.fwdv y (F.fwd_of (D.cps_of x.ph (CP.sof x) x.w))) x.w.croots)))
          (ensures (let x = CP.xc es in
                    L.memP (M.VPtr (M.Major a')) x.w.croots \/
                    (exists (i: nat). i < Seq.length (LV.yroots (Y.ycabs x.w.cyng) x.w.croots) /\
                       GP.rewrite_root (Seq.index (CM.mroots x) i) (mcs x).P.fwd == concv (M.VPtr (M.Major a')))))
  = let x = CP.xc es in
    let y = Y.ycabs x.w.cyng in
    let ys = LV.yroots y x.w.croots in
    let fm = F.fwd_of (D.cps_of x.ph (CP.sof x) x.w) in
    L.memP_map_elim (T.fwdv y fm) (M.VPtr (M.Major a')) x.w.croots;
    eliminate exists (v: M.value). L.memP v x.w.croots /\ T.fwdv y fm v == M.VPtr (M.Major a')
    with begin
      match v with
      | M.VPtr (M.Young a) ->
        let Some o = M.resolve y a in
        let Some c = fm o in
        dpre_x sty es;
        ny_facts sty es;
        D.res_bound y a o;
        young_root_word sty es a o;
        Y.msz ();
        let f = U64.uint_to_t (8 * a + 8) in
        let i = FStar.Seq.Properties.index_mem f ys in
        Seq.lemma_index_app1 ys (LV.yrem (cabs (CP.hof x)) y x.w.crem) i
      | _ -> ()
    end
#pop-options

/// **The start's roots, on the model's roots.**
#push-options "--z3rlimit 40"
let start_roots (sty: style) (es: list event) (mr: seq U64.t) (u: U64.t)
  : Lemma (requires CP.good sty es /\ ~(CM.mfailed (CP.xc es)) /\ mr_ok es mr /\ (CP.xc es).stopped == false)
          (ensures (let x = CP.xc es in
                    let x' = CP.xc (L.append es [EMinor]) in
                    let rs2 = GP.rewrite_roots (CM.mroots x) (mcs x).P.fwd in
                    let k = kof es in
                    CP.good sty (L.append es [EMinor]) /\ k <= Seq.length rs2 /\
                    (Seq.mem u (Seq.append (Seq.slice rs2 0 k) mr) <==>
                     Seq.mem u (BM.root_ws (cabs (CP.hof x')) x'.w.croots))))
  = let x = CP.xc es in
    let es' = L.append es [EMinor] in
    let x' = CP.xc es' in
    let y = Y.ycabs x.w.cyng in
    let ys = LV.yroots y x.w.croots in
    let k = Seq.length ys in
    let rs = CM.mroots x in
    let fwd = (mcs x).P.fwd in
    after_minor sty es;
    let rs2 = GP.rewrite_roots rs fwd in
    FMi.prefix_mem rs fwd k u;
    Seq.lemma_mem_append (Seq.slice rs2 0 k) mr;
    FMi.rws_mem (cabs (CP.hof x')) x'.w.croots u;
    let l2r () : Lemma (requires Seq.mem u (Seq.append (Seq.slice rs2 0 k) mr))
                       (ensures Seq.mem u (BM.root_ws (cabs (CP.hof x')) x'.w.croots))
      = if Seq.mem u (Seq.slice rs2 0 k) then begin
          eliminate exists (i: nat). i < k /\ u == GP.rewrite_root (Seq.index rs i) fwd
          with begin
            young_after sty es i;
            eliminate exists (a': nat). L.memP (M.VPtr (M.Major a')) x'.w.croots /\
                                        GP.rewrite_root (Seq.index rs i) fwd == concv (M.VPtr (M.Major a'))
            with res_root_x sty es' a'
          end
        end
        else begin
          eliminate exists (a: nat). L.memP (M.VPtr (M.Major a)) x.w.croots /\ u == concv (M.VPtr (M.Major a))
          with begin
            L.memP_map_intro (T.fwdv y (F.fwd_of (D.cps_of x.ph (CP.sof x) x.w))) (M.VPtr (M.Major a)) x.w.croots;
            res_root_x sty es' a
          end
        end in
    let r2l () : Lemma (requires Seq.mem u (BM.root_ws (cabs (CP.hof x')) x'.w.croots))
                       (ensures Seq.mem u (Seq.append (Seq.slice rs2 0 k) mr))
      = eliminate exists (a': nat). L.memP (M.VPtr (M.Major a')) x'.w.croots /\
                                    Some? (M.resolve (cabs (CP.hof x')) a') /\ u == concv (M.VPtr (M.Major a'))
        with major_after sty es a' in
    FStar.Classical.move_requires l2r ();
    FStar.Classical.move_requires r2l ()
#pop-options

/// **The rewritten code roots, with the caller's major roots, are the
/// start's roots.**
#push-options "--z3rlimit 40"
let own_roots (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (mr rs2: seq U64.t)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem /\
                    ~(ofailed (CP.xc es) tv n) /\ (CP.xc es).stopped == false /\
                    rs2 == GP.rewrite_roots (rs (CP.xc es) tv n) (ocs (CP.xc es) tv n).P.fwd)
          (ensures roots_after es mr rs2)
  = let x = CP.xc es in
    let r = rs x tv n in
    let rm = CM.mroots x in
    let k = kof es in
    let fwd = (mcs x).P.fwd in
    own_promote sty es tv n;
    eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl (CP.xc es).w.crem
    with begin
      PD.rsd_eq sty es tv n sl;
      assert (Seq.length r == k + Seq.length (CM.ypre_tbl (CP.hof x) tv n));
      let one (u: U64.t)
        : Lemma (requires mr_ok es mr)
                (ensures Seq.mem u (Seq.append (Seq.slice rs2 0 k) mr) <==>
                         Seq.mem u (BM.root_ws (cabs (CP.hof (CP.xc (L.append es [EMinor]))))
                                      (CP.xc (L.append es [EMinor])).w.croots))
        = start_roots sty es mr u;
          FMi.prefix_mem r fwd k u;
          FMi.prefix_mem rm fwd k u;
          FStar.Classical.forall_intro (FStar.Classical.move_requires (PD.prefix_same sty es tv n sl));
          Seq.lemma_mem_append (Seq.slice (GP.rewrite_roots r fwd) 0 k) mr;
          Seq.lemma_mem_append (Seq.slice (GP.rewrite_roots rm fwd) 0 k) mr in
      let all (_: squash (mr_ok es mr))
        : Lemma (forall (u: U64.t). Seq.mem u (Seq.append (Seq.slice rs2 0 k) mr) <==>
                   Seq.mem u (BM.root_ws (cabs (CP.hof (CP.xc (L.append es [EMinor]))))
                                (CP.xc (L.append es [EMinor])).w.croots))
        = FStar.Classical.forall_intro (FStar.Classical.move_requires one) in
      GP.rewrite_roots_length r fwd;
      FStar.Classical.impl_intro all
    end
#pop-options

/// ---------------------------------------------------------------------------
/// The mark cache across the collection
/// ---------------------------------------------------------------------------

/// While marking, the collection keeps every block in use with its header,
/// and its copies are black.
#push-options "--z3rlimit 40"
let marking_keeps (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (y: obj_addr)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem /\
                    T.Marking? (CP.xc es).ph)
          (ensures (let x = CP.xc es in
                    let g = CP.hof x in
                    let g' = (ores x tv n).P.rmajor in
                    (Seq.mem y (objects zero_addr g) /\ ~(is_blue y g) ==>
                       Seq.mem y (objects zero_addr g') /\ read_word g' (hd_address y) == read_word g (hd_address y)) /\
                    (MS.grey_obj g' y ==> MS.grey_obj g y)))
  = let x = CP.xc es in
    let g = CP.hof x in
    let g' = (ores x tv n).P.rmajor in
    own_pre sty es tv n;
    assert ((tl x).P.free == free_stw /\ (tl x).P.col y == GC.Lib.Header.Black);
    Col.collect_blocks_w (tl x) x.w.cyng g (CP.sof x).ps (rs x tv n) y;
    if Seq.mem y (objects zero_addr g') && is_gray y g' then begin
      Mark.colors_exclusive y g';
      is_gray_iff y g';
      if Seq.mem y (objects zero_addr g) && not (is_blue y g) then begin
        MM.header_kept_facts g g' y
      end
    end
#pop-options

/// **akhil's mark cache across the collection.**
#push-options "--z3rlimit 40"
let own_cache (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (st: seq obj_addr) (ov: bool)
    (p: MS.mark_pos)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem /\
                    MS.mark_cache_ok (CP.hof (CP.xc es)) (pph (CP.xc es).ph) st ov p)
          (ensures MS.mark_cache_ok (ores (CP.xc es) tv n).P.rmajor (pph (CP.xc es).ph) st ov p)
  = let x = CP.xc es in
    let g = CP.hof x in
    let g' = (ores x tv n).P.rmajor in
    if T.Marking? x.ph then begin
      assert (pph x.ph == Ph.Marking);
      MS.mark_cache_marking g st ov p;
      MS.mark_cache_marking g' st ov p;
      FStar.Classical.forall_intro (marking_keeps sty es tv n);
      FOwn.cache_kept g g' st ov p
    end
    else MS.mark_cache_off g g' (pph x.ph) (pph x.ph) st ov p
#pop-options

/// ---------------------------------------------------------------------------
/// The empty nursery
/// ---------------------------------------------------------------------------

/// **On the empty nursery the collection does not fail.**
let own_empty (x: config pc) (tv: seq U64.t) (n: nat)
  : Lemma (x.w.cyng == FM0.ms0 ==> ~(ofailed x tv n))
  = if FStar.IndefiniteDescription.strong_excluded_middle (x.w.cyng == FM0.ms0)
    then FOwn.failed0 (tl x) (CP.hof x) (CP.sof x).ps (rs x tv n)

/// ---------------------------------------------------------------------------
/// A failed allocation
/// ---------------------------------------------------------------------------

/// **The code's collection fails exactly when the model's does** (the
/// table's repeats change nothing either way, `PromoteRepOk`).
#push-options "--z3rlimit 40"
let own_failed (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem)
          (ensures ofailed (CP.xc es) tv n == CM.mfailed (CP.xc es))
  = let x = CP.xc es in
    let ms = x.w.cyng in
    start_facts sty es;
    eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl (CP.xc es).w.crem
    with begin
      rs_facts sty es tv n sl;
      let r = PD.rep_tbl sty es tv n sl in
      PRO.promote_rep_failed (tl x) ms (CP.hof x) (CP.sof x).ps (rs x tv n) (CM.mroots x) r
    end
#pop-options

/// **When an allocation failed, the model's `EMinor` is `OutOfRoom`**: the
/// run one event longer has stopped.
let own_stop (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem /\
                    ofailed (CP.xc es) tv n /\ (CP.xc es).stopped == false)
          (ensures CP.good sty (L.append es [EMinor]) /\ (CP.xc (L.append es [EMinor])).stopped == true)
  = let x = CP.xc es in
    own_failed sty es tv n;
    CM.minor_cfg x;
    CP.allowed_gc sty es EMinor;
    CP.snoc sty es EMinor
