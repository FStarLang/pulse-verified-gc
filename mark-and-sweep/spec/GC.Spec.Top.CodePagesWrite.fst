/// ---------------------------------------------------------------------------
/// GC.Spec.Top.CodePagesWrite - the program's writes on pages, as the code
/// performs them
/// ---------------------------------------------------------------------------
///
/// Design doc §18.15 (the pages marking).  The pages code performs the
/// barrier as first-fit's does (`CodeFFWrite`): read the old word; while
/// marking, and when the block is scannable, akhil's bounded darkening of it
/// (the flag raised when the stack is full); then the write
/// (`CodeFFWrite.code_heap`).  Proved, at a configuration of the pages
/// code's run (`CodePages`):
///   - `write_major`: for an allowed `EWrite (Major o) i v`, the longer run
///     is a run, its heap is the code's, nothing else of the configuration
///     changes but the remembered set; the mark cache is kept with the stack
///     and flag the code leaves.  The model's darkening is akhil's where his
///     barrier runs; a write into a block that is not scannable darkens
///     nothing in the model, so the code skips it;
///   - `write_young`: an allowed `EWrite (Young o) i v` is one word written
///     into the nursery, at a word offset inside it.

module GC.Spec.Top.CodePagesWrite

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Lib.Header
open GC.Gen.MinorHeap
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
module Seq = FStar.Seq
module Ph = GC.Spec.Phase
module P = GC.Spec.Pages.Promote
module MS = GC.Gen.MarkState
module SPM = GC.Spec.SweepPhase.Mutator
module BB = GC.Spec.Top.ByteBarrier
module CR = GC.Spec.Top.CodeRun
module CP = GC.Spec.Top.CodePages
module CM = GC.Spec.Top.CodeMinor
module PM = GC.Spec.Top.PagesMinor
module RI = GC.Spec.Top.RInv
module Y = GC.Spec.Top.Young
module FWr = GC.Spec.Top.CodeFFWrite
module Own = GC.Spec.Top.CodePagesOwn

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

let pc : comps = CP.pc

/// ---------------------------------------------------------------------------
/// The target block
/// ---------------------------------------------------------------------------

/// What an allowed major write gives of its block.
#push-options "--z3rlimit 40"
let target_live (sty: style) (es: list event) (o i: nat) (v: M.value)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EWrite (M.Major o) i v))
          (ensures (let x = CP.xc es in
                    M.is_block (cabs (CP.hof x)) o /\ i < M.wz_of (cabs (CP.hof x)) o /\
                    M.tag_of (cabs (CP.hof x)) o <> M.closure_tag /\
                    R.heq (mj x) (cabs (CP.hof x)) /\
                    T.live_target pa x.ph (CP.sof x) (CP.hof x) (mj x) o /\
                    pa.T.inv x.ph (CP.hof x) (CP.sof x)))
  = let x = CP.xc es in
    CP.components ();
    CR.rinv_cur pc sty msize ywords es;
    CR.point pc sty msize ywords es;
    vw_views x;
    RI.reach_kept x (vw x) o;
    RI.kept_live_target x (vw x) o
#pop-options

/// **The block written**: in use for the phase's allocator, not a closure,
/// the slot in its body; the heap well formed for the phase's free.
#push-options "--z3rlimit 40"
let target_facts (sty: style) (es: list event) (o i: nat) (v: M.value)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EWrite (M.Major o) i v))
          (ensures (let x = CP.xc es in
                    let g = CP.hof x in
                    let free = (CM.mtal x).P.free in
                    M.is_block (cabs g) o /\ i < M.wz_of (cabs g) o /\
                    pos o + 8 < heap_size /\ pos (o + 1 + i) < heap_size /\
                    U64.v (hp (o + 1 + i)) == U64.v (obj_of o) + 8 * i /\
                    Seq.mem (obj_of o) (objects zero_addr g) /\ in_use free g (obj_of o) /\
                    ~(is_blue (obj_of o) g) /\ ~(is_closure (obj_of o) g) /\
                    i < U64.v (wosize_of_object (obj_of o) g) /\
                    SPM.in_body g (obj_of o) (hp (o + 1 + i)) /\
                    (M.scannable (M.tag_of (cabs g) o) == scannable g (obj_of o)) /\
                    free_def_ok free /\ well_formed_heap_with free g /\
                    (T.Marking? x.ph ==> free == free_stw /\ well_formed_heap g)))
  = let x = CP.xc es in
    let g = CP.hof x in
    target_live sty es o i v;
    FWr.blk_facts g o i;
    CP.gl_ok x;
    PM.live_in_use x.ph (CP.sof x) g (mj x) o;
    PM.tal_start x.ph (CP.sof x) g;
    P.contract_wf (CM.mtal x) g (CP.sof x).ps;
    free_def_ok_elim (CM.mtal x).P.free
#pop-options

/// ---------------------------------------------------------------------------
/// The major write
/// ---------------------------------------------------------------------------

/// The step, on the code's terms.
#push-options "--z3rlimit 40"
let step_major (sty: style) (es: list event) (o i: nat) (v: M.value) (st: Seq.seq obj_addr) (cap: nat)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EWrite (M.Major o) i v))
          (ensures (let x = CP.xc es in
                    let g = CP.hof x in
                    pos (o + 1 + i) < heap_size /\
                    (let a = hp (o + 1 + i) in
                     let dk = T.Marking? x.ph && scannable g (obj_of o) in
                     let x1 = step pc x (EWrite (M.Major o) i v) in
                     CP.hof x1 == FWr.code_heap dk g st cap a (concv v) /\
                     CP.sof x1 == CP.sof x /\ x1.ph == x.ph /\ x1.ms == x.ms /\ x1.stopped == x.stopped /\
                     x1.w.cyng == x.w.cyng /\ x1.w.croots == x.w.croots /\
                     x1.w.crem == BB.remember g x.w.crem o i v /\ CP.lo_ok x1)))
  = let x = CP.xc es in
    let g = CP.hof x in
    target_facts sty es o i v;
    let marking = T.is_marking x.ph in
    FWr.low_bwrite marking g x.w.crem o i v;
    if T.Marking? x.ph then begin
      if scannable g (obj_of o) then FWr.darken_eq free_stw g o i st cap
      else FWr.darken_noscan g o i
    end
#pop-options

/// **An allowed `EWrite (Major o) i v`**: the longer run is a run whose heap
/// is the code's barrier's; only the heap and the remembered set change; the
/// mark cache is kept with the stack and flag the code leaves.
#push-options "--z3rlimit 40"
let write_major (sty: style) (es: list event) (o i: nat) (v: M.value)
  (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos) (cap: nat)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EWrite (M.Major o) i v) /\
                    MS.mark_cache_ok (CP.hof (CP.xc es)) (Own.pph (CP.xc es).ph) st ov p /\ Seq.length st <= cap)
          (ensures (let x = CP.xc es in
                    let g = CP.hof x in
                    pos o + 8 < heap_size /\ pos (o + 1 + i) < heap_size /\
                    (let a = hp (o + 1 + i) in
                     let dk = T.Marking? x.ph && scannable g (obj_of o) in
                     let es' = L.append es [EWrite (M.Major o) i v] in
                     let x' = CP.xc es' in
                     U64.v a == U64.v (obj_of o) + 8 * i /\
                     CP.good sty es' /\ x' == step pc x (EWrite (M.Major o) i v) /\
                     CP.hof x' == FWr.code_heap dk g st cap a (concv v) /\
                     CP.sof x' == CP.sof x /\ x'.ph == x.ph /\ x'.ms == x.ms /\ x'.stopped == x.stopped /\
                     x'.w.cyng == x.w.cyng /\ x'.w.croots == x.w.croots /\
                     x'.w.crem == BB.remember g x.w.crem o i v /\
                     MS.mark_cache_ok (CP.hof x') (Own.pph x.ph) (FWr.code_stack dk g st cap a)
                       (FWr.code_ov dk st ov cap) p)))
  = let x = CP.xc es in
    let g = CP.hof x in
    let e = EWrite (M.Major o) i v in
    target_facts sty es o i v;
    let a = hp (o + 1 + i) in
    let xo = obj_of o in
    step_major sty es o i v st cap;
    CP.snoc sty es e;
    if T.Marking? x.ph && scannable g xo then FWr.old_names free_stw g o i;
    FWr.cache_write (Own.pph x.ph) (scannable g xo) g xo a (concv v) st ov p cap
#pop-options

/// ---------------------------------------------------------------------------
/// The young write
/// ---------------------------------------------------------------------------

/// **An allowed `EWrite (Young o) i v`**: one word written into the
/// nursery, inside it; nothing else changes.
#push-options "--z3rlimit 40"
let write_young (sty: style) (es: list event) (o i: nat) (v: M.value)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EWrite (M.Young o) i v))
          (ensures (let x = CP.xc es in
                    let es' = L.append es [EWrite (M.Young o) i v] in
                    let x' = CP.xc es' in
                    Y.ok_pos (8 * (o + 1 + i)) /\ 8 * (o + 1 + i) + 8 <= U64.v x.w.cyng.bump /\
                    CP.good sty es' /\ x' == step pc x (EWrite (M.Young o) i v) /\
                    x'.w.cyng == ({ data = Y.mwrite x.w.cyng.data (8 * (o + 1 + i)) (concv v);
                                    bump = x.w.cyng.bump } <: minor_state) /\
                    CP.hof x' == CP.hof x /\ CP.sof x' == CP.sof x /\ x'.ph == x.ph /\ x'.ms == x.ms /\
                    x'.stopped == x.stopped /\
                    x'.w.croots == x.w.croots /\ x'.w.crem == x.w.crem))
  = let x = CP.xc es in
    let e = EWrite (M.Young o) i v in
    CP.components ();
    CR.rinv_cur pc sty msize ywords es;
    vw_views x;
    PM.views x.w (vw x);
    FWr.ypos (vw x).M.yng x.w.cyng o i;
    CP.snoc sty es e
#pop-options
