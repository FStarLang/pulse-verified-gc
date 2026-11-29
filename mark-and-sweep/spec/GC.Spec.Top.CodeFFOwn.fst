/// ---------------------------------------------------------------------------
/// GC.Spec.Top.CodeFFOwn - our own first-fit minor collection, as the
/// first-fit model's step
/// ---------------------------------------------------------------------------
///
/// Design doc §18.14 (option (c) of §18.11).  The first-fit Pulse collection
/// of ours (`GC.Impl.FFMinor.minor_collect`: our Cheney loops, every copy
/// allocated by akhil's `promote_one`, then akhil's two update passes) is
/// exactly the model's `Promote.collect (FFPromote.fftal ph)` on the glue's
/// roots (the program's young roots, then the table's young words, repeats
/// included: `CodeFFDup.rsd`), and its `ok` is exactly "no allocation
/// failed" (`Promote.Fail.failed`).  It reads the nursery only where it
/// follows (`Loop.cpre_w`, the guards at the followed addresses), so akhil's
/// two nursery conditions are not asked.  Here, at a configuration of the
/// code's run (`CodeFF`):
///   - `own_pre`: what the collection asks, from the run invariant;
///   - `own_ok`: when no allocation failed, the collection's heap and
///     free-list head are the model's `EMinor`, its promotion ending in the
///     closure (the table's repeats change nothing, `FFRepeat.promote_rep_w`;
///     no failure gives the closure, `PromoteFail.promote_failed`);
///   - `own_roots`: the rewritten young roots, with the caller's major roots,
///     are the start's roots (`CodeFFGlue.roots_after`);
///   - `own_cache`: akhil's mark cache across the collection: while marking
///     every block in use keeps its header and no grey object appears (the
///     copies are black), so the cache stays (akhil's `cache_kept`, restated:
///     his is not exported); otherwise it is off.
///   - `own_empty`: on the empty nursery nothing is attempted, so no
///     allocation fails;
///   - `fl_of`: the free list is ascending, as akhil's `promote_one` asks.

module GC.Spec.Top.CodeFFOwn

open FStar.Seq
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.RefTable
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Low
open GC.Spec.Top.ByteFacts
open GC.Spec.Top.FFAlloc
open GC.Spec.Top.FFReplay
open GC.Spec.Top.Run
module M = GC.Spec.Top.Heap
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
module PF = GC.Spec.Top.PromoteFail
module Y = GC.Spec.Top.Young
module LV = GC.Spec.Top.PagesLive
module BM = GC.Spec.Top.ByteMark
module FM = GC.Spec.Top.FFMinor
module CG = GC.Spec.Top.CodeGuard
module CR = GC.Spec.Top.CodeRun
module CF = GC.Spec.Top.CodeFF
module CM = GC.Spec.Top.CodeMinor
module RI = GC.Spec.Top.RInv
module SM = GC.Spec.Top.StepMinor
module FFP = GC.Spec.Top.FFPromote
module FAO = GC.Spec.Top.FFAllocOk
module FMi = GC.Spec.Top.CodeFFMinor
module Dup = GC.Spec.Top.CodeFFDup
module Gl = GC.Spec.Top.CodeFFGlue
module Rp = GC.Spec.Top.FFRepeat
module MS = GC.Gen.MarkState
module MM = GC.Spec.MarkPhase.Mutator
module Mark = GC.Spec.Mark
module GP = GC.Gen.Promote

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// The allocator of the collection: first-fit at the configuration's phase.
let tl (x: config CF.fc) : P.tal U64.t = FFP.fftal x.ph

/// The glue's roots.
let rs (x: config CF.fc) (tv: seq U64.t) (n: nat) : GTot (seq U64.t) = Dup.rsd x tv n

/// The collection's promotion and result on the glue's roots.
let ocs (x: config CF.fc) (tv: seq U64.t) (n: nat) : GTot (P.gstate U64.t) =
  P.promote (tl x) x.w.cyng (CF.hof x) (CF.sof x).fp (rs x tv n)

let ores (x: config CF.fc) (tv: seq U64.t) (n: nat) : GTot (P.gresult U64.t) =
  P.collect (tl x) x.w.cyng (CF.hof x) (CF.sof x).fp (rs x tv n)

let ofailed (x: config CF.fc) (tv: seq U64.t) (n: nat) : GTot bool =
  Fl.failed (tl x) x.w.cyng (CF.hof x) (CF.sof x).fp (rs x tv n)

/// akhil's `promote_one` asks the free list ascending: the shape of the
/// phase (the promotion allocator's invariant) gives it.
let fl_of (ph: T.phase U64.t) (g: heap) (fp: U64.t)
  : Lemma (requires (FFP.fftal ph).P.inv g fp)
          (ensures GC.Spec.FreeList.Ascending.fl_ascending g fp)
  = assert (CF.shape_of ph g fp);
    GC.Spec.Top.CodeFFGen.major_with ph g fp;
    GC.Gen.HeapInvariant.major_shape_with_elim (gph ph) (FAO.ffree_of ph) g fp

/// ---------------------------------------------------------------------------
/// Index and membership
/// ---------------------------------------------------------------------------

/// A property of every member is one of every entry.
let mem_to_idx (s: seq U64.t) (p: U64.t -> prop)
  : Lemma (requires forall (u: U64.t). Seq.mem u s ==> p u)
          (ensures forall (i: nat). i < Seq.length s ==> p (Seq.index s i))
  = let one (i: nat) : Lemma (i < Seq.length s ==> p (Seq.index s i))
      = if i < Seq.length s then BM.mem_of_index s i in
    FStar.Classical.forall_intro one

/// A property of every entry is one of every member.
let idx_to_mem (s: seq U64.t) (p: U64.t -> prop)
  : Lemma (requires forall (i: nat). i < Seq.length s ==> p (Seq.index s i))
          (ensures forall (u: U64.t). Seq.mem u s ==> p u)
  = let one (u: U64.t) : Lemma (Seq.mem u s ==> p u)
      = if FStar.IndefiniteDescription.strong_excluded_middle (Seq.mem u s)
        then (let i = FStar.Seq.Properties.index_mem u s in ()) in
    FStar.Classical.forall_intro one

/// ---------------------------------------------------------------------------
/// What the collection asks
/// ---------------------------------------------------------------------------

/// The young pointers of a nursery the run represents resolve.
let yres (x: config CF.fc)
  : Lemma (requires RI.rinv x)
          (ensures (forall (o j b: nat). M.ptr_field (vw x).M.yng o j /\ M.field (vw x).M.yng o j == M.VPtr (M.Young b) ==>
                                        Some? (M.resolve (vw x).M.yng b)))
  = reveal_opaque (`%RI.r_res) RI.r_res

/// The model's start: the promotion's weak context, on the model's roots,
/// the nursery's guards where followed.
#push-options "--z3rlimit 40"
let start_facts (sty: style) (es: list event)
  : Lemma (requires CF.good sty es)
          (ensures (let x = CF.xc es in
                    let ms = x.w.cyng in
                    PL.ctx_w (tl x) ms (CF.hof x) /\
                    PL.cpre_w (tl x) ms (CF.hof x) (CF.sof x).fp (FMi.mroots x) /\
                    Gd.fields_gd ms /\ Gd.roots_gd ms (FMi.mroots x)))
  = let x = CF.xc es in
    CF.components ();
    CR.rinv_cur CF.fc sty msize ywords es;
    CF.gl_ok x;
    SM.minor_pre_of x;
    vw_views x;
    FM.ctx_start x.ph (CF.sof x) x.w (vw x);
    FM.views x.w (vw x);
    yres x;
    CG.fields_gd_of (vw x).M.yng x.w.cyng;
    CG.roots_gd_of (BM.cview x.w) x.w.cyng
#pop-options

/// The glue's roots have the members of the model's: followed safely, the
/// guards hold.
#push-options "--z3rlimit 40"
let rs_facts (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Dup.tbl_d tv n sl (CF.xc es).w.crem)
          (ensures (let x = CF.xc es in
                    Fo.roots_follow x.w.cyng (rs x tv n) /\ Gd.roots_gd x.w.cyng (rs x tv n) /\
                    (forall (u: U64.t). Seq.mem u (rs x tv n) <==> Seq.mem u (FMi.mroots x))))
  = let x = CF.xc es in
    let ms = x.w.cyng in
    start_facts sty es;
    FStar.Classical.forall_intro (Dup.rsd_mem sty es tv n sl);
    idx_to_mem (FMi.mroots x) (Fo.follow_ok ms);
    idx_to_mem (FMi.mroots x) (Gd.gd_ok ms);
    mem_to_idx (rs x tv n) (Fo.follow_ok ms);
    mem_to_idx (rs x tv n) (Gd.gd_ok ms)
#pop-options

/// **What our collection asks, at every point of the code's run**: the
/// promotion's start read only where it follows, the guards at the scanned
/// fields and at the glue's roots, the table sound and covering for
/// first-fit's definition of free.
#push-options "--z3rlimit 40"
let own_pre (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem)
          (ensures (let x = CF.xc es in
                    let ms = x.w.cyng in
                    PL.cpre_w (tl x) ms (CF.hof x) (CF.sof x).fp (rs x tv n) /\
                    Gd.fields_gd ms /\ Gd.roots_gd ms (rs x tv n) /\
                    ref_table_sound_with (tl x).P.free (CF.hof x) tv n /\
                    ref_table_covers_with (tl x).P.free (CF.hof x) tv n))
  = start_facts sty es;
    eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl (CF.xc es).w.crem
    with begin
      rs_facts sty es tv n sl;
      Dup.tbl_sound_d sty es tv n sl;
      Dup.tbl_covers_d sty es tv n sl
    end
#pop-options

/// ---------------------------------------------------------------------------
/// The collection, when no allocation failed
/// ---------------------------------------------------------------------------

/// The table's repeats change nothing: the promotion on the glue's roots is
/// the model's.
#push-options "--z3rlimit 40"
let own_promote (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem)
          (ensures (let x = CF.xc es in
                    ocs x tv n == FMi.mcs x /\
                    (forall (u: U64.t). Seq.mem u (rs x tv n) <==> Seq.mem u (FMi.mroots x))))
  = let x = CF.xc es in
    let ms = x.w.cyng in
    start_facts sty es;
    eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl (CF.xc es).w.crem
    with begin
      rs_facts sty es tv n sl;
      idx_to_mem (rs x tv n) (Fo.follow_ok ms);
      let r = Dup.rep_tbl sty es tv n sl in
      Rp.promote_rep_w x.ph ms (CF.hof x) (CF.sof x).fp (rs x tv n) (FMi.mroots x) r
    end
#pop-options

/// No allocation failed: every root of the glue's, and every field of every
/// queued object, is covered; so the model's promotion ends in the closure.
#push-options "--z3rlimit 40"
let own_closure (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem /\
                    ~(ofailed (CF.xc es) tv n))
          (ensures (let x = CF.xc es in FM.closure x.w.cyng (FMi.mcs x) (FMi.mroots x)))
  = let x = CF.xc es in
    let ms = x.w.cyng in
    let g = CF.hof x in
    let fp = (CF.sof x).fp in
    let r = rs x tv n in
    own_pre sty es tv n;
    own_promote sty es tv n;
    start_facts sty es;
    let live : U64.t -> prop = fun _ -> True in
    PF.promote_failed (tl x) ms live g fp r;
    let cs = ocs x tv n in
    idx_to_mem r (PR.covered ms cs);
    mem_to_idx (FMi.mroots x) (PR.covered ms cs)
#pop-options

/// **When no allocation failed, the collection is the model's `EMinor`**:
/// its heap and free-list head, the nursery reset, no remembered slot, the
/// phase and the mark state unchanged.
#push-options "--z3rlimit 40"
let own_ok (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem /\
                    ~(ofailed (CF.xc es) tv n))
          (ensures (let x = CF.xc es in
                    let x' = CF.xc (L.append es [EMinor]) in
                    let r = ores x tv n in
                    CF.good sty (L.append es [EMinor]) /\
                    FM.closure x.w.cyng (FMi.mcs x) (FMi.mroots x) /\
                    CF.hof x' == r.P.rmajor /\ (CF.sof x').fp == r.P.rst /\
                    x'.w.cyng == minor_reset x.w.cyng /\ x'.w.crem == [] /\
                    x'.ph == x.ph /\ x'.ms == x.ms /\ FMi.rem_ok x'))
  = let x = CF.xc es in
    own_promote sty es tv n;
    own_closure sty es tv n;
    CF.gl_ok x;
    FMi.minor_cfg x;
    FMi.minor_allowed sty es;
    CF.snoc sty es EMinor;
    FMi.rem_nil (CF.xc (L.append es [EMinor]))
#pop-options

/// ---------------------------------------------------------------------------
/// The start's roots
/// ---------------------------------------------------------------------------

/// **The rewritten young roots, with the caller's major roots, are the
/// start's roots** (`CodeFFGlue.roots_after`).
#push-options "--z3rlimit 40"
let own_roots (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (mr rs2: seq U64.t)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem /\
                    ~(ofailed (CF.xc es) tv n) /\
                    rs2 == GP.rewrite_roots (rs (CF.xc es) tv n) (ocs (CF.xc es) tv n).P.fwd)
          (ensures Gl.roots_after es mr rs2)
  = let x = CF.xc es in
    let r = rs x tv n in
    let rm = FMi.mroots x in
    let k = Gl.kof es in
    let fwd = (FMi.mcs x).P.fwd in
    own_promote sty es tv n;
    own_closure sty es tv n;
    eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl (CF.xc es).w.crem
    with begin
      Dup.rsd_eq sty es tv n sl;
      assert (Seq.length r == k + Seq.length (CM.ypre_tbl (CF.hof x) tv n));
      let one (u: U64.t)
        : Lemma (requires Gl.mr_ok es mr)
                (ensures Seq.mem u (Seq.append (Seq.slice rs2 0 k) mr) <==>
                         Seq.mem u (BM.root_ws (cabs (CF.hof (CF.xc (L.append es [EMinor]))))
                                      (CF.xc (L.append es [EMinor])).w.croots))
        = FMi.start_roots sty es mr u;
          FMi.prefix_mem r fwd k u;
          FMi.prefix_mem rm fwd k u;
          FStar.Classical.forall_intro (FStar.Classical.move_requires (Dup.prefix_same sty es tv n sl));
          Seq.lemma_mem_append (Seq.slice (GP.rewrite_roots r fwd) 0 k) mr;
          Seq.lemma_mem_append (Seq.slice (GP.rewrite_roots rm fwd) 0 k) mr in
      let all (_: squash (Gl.mr_ok es mr))
        : Lemma (forall (u: U64.t). Seq.mem u (Seq.append (Seq.slice rs2 0 k) mr) <==>
                   Seq.mem u (BM.root_ws (cabs (CF.hof (CF.xc (L.append es [EMinor]))))
                                (CF.xc (L.append es [EMinor])).w.croots))
        = FStar.Classical.forall_intro (FStar.Classical.move_requires one) in
      GP.rewrite_roots_length r fwd;
      FStar.Classical.impl_intro all
    end
#pop-options

/// ---------------------------------------------------------------------------
/// The mark cache across the collection
/// ---------------------------------------------------------------------------

/// akhil's `GC.Gen.MarkState.cache_kept`, restated (his is not exported):
/// the cache survives a change that keeps every block that is not free with
/// its header and makes no new grey object.
let cache_kept (g g': heap) (st: seq obj_addr) (ov: bool) (p: MS.mark_pos)
  : Lemma (requires MS.marking_cache g st ov p /\
                    (forall (y: obj_addr). Seq.mem y (objects zero_addr g) /\ ~(is_blue y g) ==>
                       Seq.mem y (objects zero_addr g') /\
                       read_word g' (hd_address y) == read_word g (hd_address y)) /\
                    (forall (y: obj_addr). MS.grey_obj g' y ==> MS.grey_obj g y))
          (ensures MS.marking_cache g' st ov p)
  = let keep (y: obj_addr)
      : Lemma (requires Seq.mem y (objects zero_addr g) /\ ~(is_blue y g))
              (ensures Seq.mem y (objects zero_addr g') /\
                       (is_white y g' <==> is_white y g) /\ (is_gray y g' <==> is_gray y g) /\
                       (is_blue y g' <==> is_blue y g) /\ is_no_scan y g' == is_no_scan y g /\
                       wosize_of_object y g' == wosize_of_object y g)
      = MM.header_kept_facts g g' y
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires keep);
    if p.MS.cur <> 0UL then begin
      let c : obj_addr = p.MS.cur in
      Mark.colors_exclusive c g;
      keep c
    end

/// While marking, the collection keeps every block in use with its header,
/// and its copies are black.
#push-options "--z3rlimit 40"
let marking_keeps (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (y: obj_addr)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem /\
                    T.Marking? (CF.xc es).ph)
          (ensures (let x = CF.xc es in
                    let g = CF.hof x in
                    let g' = (ores x tv n).P.rmajor in
                    (Seq.mem y (objects zero_addr g) /\ ~(is_blue y g) ==>
                       Seq.mem y (objects zero_addr g') /\ read_word g' (hd_address y) == read_word g (hd_address y)) /\
                    (MS.grey_obj g' y ==> MS.grey_obj g y)))
  = let x = CF.xc es in
    let g = CF.hof x in
    let g' = (ores x tv n).P.rmajor in
    own_pre sty es tv n;
    FMi.marking_collect x.w.cyng g (CF.sof x).fp (rs x tv n);
    Col.collect_blocks_w (tl x) x.w.cyng g (CF.sof x).fp (rs x tv n) y;
    if Seq.mem y (objects zero_addr g') && is_gray y g' then begin
      Mark.colors_exclusive y g';
      is_gray_iff y g';
      if Seq.mem y (objects zero_addr g) && not (is_blue y g) then begin
        MM.header_kept_facts g g' y
      end
    end
#pop-options

/// **akhil's mark cache across our collection.**
#push-options "--z3rlimit 40"
let own_cache (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (st: seq obj_addr) (ov: bool)
    (p: MS.mark_pos)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem /\
                    MS.mark_cache_ok (CF.hof (CF.xc es)) (gph (CF.xc es).ph) st ov p)
          (ensures MS.mark_cache_ok (ores (CF.xc es) tv n).P.rmajor (gph (CF.xc es).ph) st ov p)
  = let x = CF.xc es in
    let g = CF.hof x in
    let g' = (ores x tv n).P.rmajor in
    if T.Marking? x.ph then begin
      assert (gph x.ph == Ph.Marking);
      MS.mark_cache_marking g st ov p;
      MS.mark_cache_marking g' st ov p;
      FStar.Classical.forall_intro (marking_keeps sty es tv n);
      cache_kept g g' st ov p
    end
    else MS.mark_cache_off g g' (gph x.ph) (gph x.ph) st ov p
#pop-options

/// ---------------------------------------------------------------------------
/// The empty nursery
/// ---------------------------------------------------------------------------

module FM0 = GC.Spec.Top.FFWMinor0

/// On the empty nursery nothing is attempted, so no allocation fails.
#push-options "--fuel 1"
let rec fails_roots0 (#s: Type0) (a: P.tal s) (cs: P.gstate s) (roots: seq U64.t) (idx: nat)
  : Lemma (requires cs.P.fwd == GP.empty_forwarding)
          (ensures Fl.fails_roots a FM0.ms0 cs roots idx == false)
          (decreases (if idx >= Seq.length roots then 0 else Seq.length roots - idx))
  = if idx < Seq.length roots then begin
      FM0.ms0_empty (Seq.index roots idx);
      FM0.forward_one_id a cs (Seq.index roots idx);
      fails_roots0 a cs roots (idx + 1)
    end

let failed0 (#s: Type0) (a: P.tal s) (g: heap) (st: s) (roots: seq U64.t)
  : Lemma (Fl.failed a FM0.ms0 g st roots == false)
  = let cs0 : P.gstate s = { P.major = g; P.st = st; P.fwd = GP.empty_forwarding; P.queue = Seq.empty } in
    fails_roots0 a cs0 roots 0;
    FM0.forward_roots_id a cs0 roots 0
#pop-options

/// **On the empty nursery our collection does not fail.**
let own_empty (x: config CF.fc) (tv: seq U64.t) (n: nat)
  : Lemma (x.w.cyng == FM0.ms0 ==> ~(ofailed x tv n))
  = if FStar.IndefiniteDescription.strong_excluded_middle (x.w.cyng == FM0.ms0)
    then failed0 (tl x) (CF.hof x) (CF.sof x).fp (rs x tv n)
