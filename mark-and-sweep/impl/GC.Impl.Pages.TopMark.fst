/// ---------------------------------------------------------------------------
/// GC.Impl.Pages.TopMark - the pages code with its mark, barrier and cycles,
/// as runs of the top-level specification
/// ---------------------------------------------------------------------------
///
/// Design doc §18.15 (the pages marking).  `crep3 c sty es`: the pages
/// code's state represents the configuration of the pages collector
/// `CodePages.pc` after the events `es`, a run of style `sty`:
///   - step 1's `Pages.Top.crep`: the heap, the page state, the phase code
///     and the sweep's cursor;
///   - akhil's mark cache (stack, overflow flag, the partly scanned object
///     and its next field, the rescan cursor; `MarkState.mark_cache_ok`) for
///     the heap at the phase, at the model's scan (`CodeFFGen.spof`), in
///     cells of our own (`mstate`: the same as akhil's `mark_state`, without
///     his generational record);
///   - the nursery (`is_minor`), and the remembered set as C's table, with
///     repeats (`CodeFFGlue.tbl_e`, as akhil's barrier fills it), every
///     remembered slot a scannable field of a kept block; the run not
///     stopped.
/// The wrappers, each ensuring the representation of the run one event
/// longer:
///   - `init3`: the start (when there is a page), an empty nursery and
///     table, the mark state off;
///   - `alloc3`: `EAlloc`, the page allocation of the phase and the Fill,
///     the Fill's young fields appended to the table;
///   - `yalloc3`, `ywrite3`: the nursery's allocation and writes;
///   - `write3`: `EWrite` into a major block, akhil's barrier as he builds
///     it: while marking a scannable block, the old value darkened
///     (`MarkBounded.check_and_darken_bounded`, the flag raised when the
///     stack is full), then the store; the slot appended when akhil's
///     barrier says to remember it;
///   - `write3s`: the same event given the slot's address, the block ghost
///     (docs/fix2-fix3-design.md, Fix 2, plan 2A+).  That the block is
///     scannable is a precondition; the table's room is asked only when the
///     slot is remembered.  Out of line in C: a write that remembers is
///     done by `write3s_slow`, one that only darkens by `write3s_mark`;
///   - `slice3`: akhil's mark slice (`MarkSlice.mark_slice`, on the page
///     heap) as one `ESlice` of its moves (none when it made none), then,
///     when it reports marking over, `EHandover` (the page sweep's start);
///   - `sweep3`: a step of the page sweep, `ESweep`, or `EEnd` when done;
///   - `roots3`, `read3`: the program's root events, ghost;
///   - `minor3`: `EMinor`, the pages collection on the program's young
///     roots then the table's young words (repeats included), the table
///     emptied; when an allocation failed, the model's `OutOfRoom` (the run
///     stops, `stopped3`);
///   - `start3`: `EMinor`, then `EStart`: akhil's root darkening
///     (`darken_roots_bounded`) of the rewritten young roots and the
///     caller's major roots onto the mark stack, and the phase code set to
///     marking.

module GC.Impl.Pages.TopMark

#lang-pulse

open Pulse.Lib.Pervasives
open GC.Spec.Base
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.Impl.MinorHeap
open GC.Impl.Heap
open GC.Impl.Stack
open GC.Impl.Pages.State
open GC.Spec.Pages.Params
open GC.Spec.Pages.Layout
open GC.Spec.Top.Run

module U64 = FStar.UInt64
module U8 = FStar.UInt8
module SZ = FStar.SizeT
module R = Pulse.Lib.Reference
module A = Pulse.Lib.Array
module Seq = FStar.Seq
module L = FStar.List.Tot
module SB = GC.Spec.Base
module SO = GC.Spec.Object
module M = GC.Spec.Top.Heap
module T = GC.Spec.Top.Iface
module W = GC.Spec.Top.Word
module Abs = GC.Spec.Top.Abs
module BF = GC.Spec.Top.ByteFacts
module PAl = GC.Spec.Top.PagesAlloc
module AT = GC.Spec.Pages.AllocTag
module CP = GC.Spec.Top.CodePages
module CR = GC.Spec.Top.CodeRun
module CM = GC.Spec.Top.CodeMinor
module Ph = GC.Spec.Phase
module MP = GC.Spec.MarkPhase
module MS = GC.Gen.MarkState
module MSI = GC.Gen.Impl.MarkSlice
module MSl = GC.Gen.MarkSlice
module S = GC.Spec.MarkPhase.Slice
module MB = GC.Impl.MarkBounded
module MStart = GC.Gen.MarkPhase.Start
module GI = GC.Gen.Incremental
module GBr = GC.Gen.Barrier
module Obj = GC.Impl.Object
module Hdr = GC.Lib.Header
module PT = GC.Impl.Pages.Top
module TM = GC.Impl.Pages.TopMinor
module Fw = GC.Impl.Pages.Forward
module IM = GC.Impl.Pages.Minor
module Y = GC.Spec.Top.Young
module LV = GC.Spec.Top.PagesLive
module BM = GC.Spec.Top.ByteMark
module FG = GC.Spec.Top.CodeFFGen
module FMk = GC.Spec.Top.CodeFFMark
module FWr = GC.Spec.Top.CodeFFWrite
module FMi = GC.Spec.Top.CodeFFMinor
module Dup = GC.Spec.Top.CodeFFDup
module Gl = GC.Spec.Top.CodeFFGlue
module PD = GC.Spec.Top.CodePagesDup
module Own = GC.Spec.Top.CodePagesOwn
module PMk = GC.Spec.Top.CodePagesMark
module PW = GC.Spec.Top.CodePagesWrite
module WT = GC.Spec.WriteTable
module FM0 = GC.Spec.Top.FFWMinor0
module GP = GC.Gen.Promote
module V = Pulse.Lib.Vec
module FA = GC.Gen.ForwardingArray
module AC2 = Pulse.Lib.Array.Core

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The representation
/// ---------------------------------------------------------------------------

/// The code's state: step 1's heap, page state, phase code and cursor; the
/// nursery; the table with its capacity and length; akhil's mark cells.
noeq type pcs = {
  heap: heap_t;
  t: pstate_t;
  pr: R.ref U8.t;
  cr: R.ref U64.t;
  mh: minor_heap_t;
  tb: A.array U64.t;
  tcap: SZ.t;
  tn: R.ref SZ.t;
  stk: gray_stack;
  ovr: R.ref bool;
  mcur: R.ref U64.t;
  mfld: R.ref U64.t;
  mrc: R.ref U64.t;
  mwr: R.ref U64.t;
}

/// akhil's mark cache, in our cells: sound for the heap `g` at the phase
/// `ph`, at the scan position `sp` (as his `GC.Gen.Impl.mark_state`).
let mstate (c: pcs) (g: SB.heap) (ph: Ph.gc_phase) (sp: MP.scan_pos) : slprop =
  exists* (st: Seq.seq obj_addr) (ov: bool) (cc f r mw: U64.t).
    is_gray_stack c.stk st ** R.pts_to c.ovr ov **
    R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw **
    pure (MS.mark_cache_ok g ph st ov (MSI.pos cc f r) /\ MS.scan_of (MSI.pos cc f r) == sp)

/// What the nursery and the table keep of the configuration.
let side3 (es: list event) (d: minor_heap) (b: U64.t) (tv: Seq.seq U64.t) (n: nat) : prop =
  let x = CP.xc es in
  Fw.mst d b == x.w.cyng /\ Gl.tbl_e tv n x.w.crem /\ CM.rem_ok x /\ x.stopped == false

/// The mark cache at a configuration.
let mof (c: pcs) (es: list event) : slprop =
  mstate c (CP.hof (CP.xc es)) (Own.pph (CP.xc es).ph) (FG.spof (scan_of (CP.xc es)))

/// **The code's state represents the configuration after `es`.**
let crep3 (c: pcs) (sty: style) (es: list event) : slprop =
  PT.crep c.heap c.t c.pr c.cr sty es ** mof c es **
  (exists* (d: minor_heap) (b: U64.t) (tv: Seq.seq U64.t) (n: SZ.t).
     is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n **
     pure (CP.good sty es /\ side3 es d b tv (SZ.v n) /\ Seq.length tv == SZ.v c.tcap))

/// ---------------------------------------------------------------------------
/// The mark state across a change
/// ---------------------------------------------------------------------------

/// Outside marking the mark state says nothing of the heap or the phase.
ghost fn ms_off (c: pcs) (g g': SB.heap) (ph ph': Ph.gc_phase) (sp: MP.scan_pos)
  requires mstate c g ph sp ** pure (~(Ph.Marking? ph) /\ ~(Ph.Marking? ph'))
  ensures mstate c g' ph' sp
{
  unfold mstate;
  with st ov cc f r mw. assert (is_gray_stack c.stk st ** R.pts_to c.ovr ov **
    R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw);
  MS.mark_cache_off g g' ph ph' st ov (MSI.pos cc f r);
  fold (mstate c g' ph' sp)
}

/// The mark state of a configuration whose heap, phase and mark state are
/// another's.
ghost fn mof_same (c: pcs) (es es': list event)
  requires mof c es **
           pure (CP.hof (CP.xc es') == CP.hof (CP.xc es) /\ (CP.xc es').ph == (CP.xc es).ph /\
                 (CP.xc es').ms == (CP.xc es).ms)
  ensures mof c es'
{
  unfold mof;
  rewrite (mstate c (CP.hof (CP.xc es)) (Own.pph (CP.xc es).ph) (FG.spof (scan_of (CP.xc es))))
       as (mstate c (CP.hof (CP.xc es')) (Own.pph (CP.xc es').ph) (FG.spof (scan_of (CP.xc es'))));
  fold (mof c es')
}

/// Outside marking, the mark state of one configuration is another's, when
/// neither scans.
ghost fn mof_off (c: pcs) (es es': list event)
  requires mof c es **
           pure (~(T.Marking? (CP.xc es).ph) /\ ~(T.Marking? (CP.xc es').ph) /\
                 FG.spof (scan_of (CP.xc es')) == FG.spof (scan_of (CP.xc es)))
  ensures mof c es'
{
  unfold mof;
  ms_off c (CP.hof (CP.xc es)) (CP.hof (CP.xc es')) (Own.pph (CP.xc es).ph) (Own.pph (CP.xc es').ph)
    (FG.spof (scan_of (CP.xc es)));
  rewrite (mstate c (CP.hof (CP.xc es')) (Own.pph (CP.xc es').ph) (FG.spof (scan_of (CP.xc es))))
       as (mstate c (CP.hof (CP.xc es')) (Own.pph (CP.xc es').ph) (FG.spof (scan_of (CP.xc es'))));
  fold (mof c es')
}

/// ---------------------------------------------------------------------------
/// The events that leave the nursery and the table
/// ---------------------------------------------------------------------------

/// The step keeps what the nursery and the table represent.
let leave3 (sty: style) (es: list event) (e: event) (d: minor_heap) (b: U64.t) (tv: Seq.seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ side3 es d b tv n /\ CR.allowed CP.pc sty (CP.xc es) e /\
                    PD.leaves3 e /\ ~(EYoungAlloc? e) /\ ~(EWrite? e) /\
                    CP.xc (L.append es [e]) == step CP.pc (CP.xc es) e)
          (ensures side3 (L.append es [e]) d b tv n)
  = PD.rem_leave3 sty es e

/// ---------------------------------------------------------------------------
/// The start
/// ---------------------------------------------------------------------------

#push-options "--fuel 1"
let init_side3 (sty: style) (tv: Seq.seq U64.t)
  : Lemma (requires n_pages > 0)
          (ensures CP.good sty [] /\ side3 [] (Seq.create minor_heap_size 0uy) 0UL tv 0 /\
                   (CP.xc []).ph == T.Idle /\ FG.spof (scan_of (CP.xc [])) == MP.scan_none)
  = TM.init_side sty tv;
    Gl.tbl_e_nil tv;
    CP.init_cfg sty
#pop-options

/// **The start**: when there is a page, the initial configuration, an
/// empty nursery and table; the mark state, set up off by the caller (stack
/// empty, flag down, no position), stays off.
fn init3 (c: pcs) (sty: erased style)
  requires is_heap c.heap 'g ** pages_raw c.t ** R.pts_to c.pr 'p0 ** R.pts_to c.cr 'c0 **
           is_minor c.mh 'd 'b ** A.pts_to c.tb 'tv ** R.pts_to c.tn 'n **
           mstate c 'g Ph.Idle MP.scan_none ** pure (Seq.length 'tv == SZ.v c.tcap)
  returns ok: bool
  ensures (if ok then crep3 c sty []
           else is_heap c.heap 'g ** pages_raw c.t ** R.pts_to c.pr 'p0 ** R.pts_to c.cr 'c0 **
                is_minor c.mh 'd 'b ** A.pts_to c.tb 'tv ** R.pts_to c.tn 'n **
                mstate c 'g Ph.Idle MP.scan_none)
{
  let ok = PT.init_top c.heap c.t c.pr c.cr sty;
  if ok {
    rewrite (if ok then PT.crep c.heap c.t c.pr c.cr sty []
             else is_heap c.heap 'g ** pages_raw c.t ** R.pts_to c.pr 'p0 ** R.pts_to c.cr 'c0)
         as (PT.crep c.heap c.t c.pr c.cr sty []);
    unfold PT.crep;
    with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
    fold (PT.crep c.heap c.t c.pr c.cr sty []);
    minor_heap_reset c.mh;
    c.tn := 0sz;
    init_side3 sty 'tv;
    ms_off c 'g (CP.hof (CP.xc [])) Ph.Idle (Own.pph (CP.xc []).ph) MP.scan_none;
    rewrite (mstate c (CP.hof (CP.xc [])) (Own.pph (CP.xc []).ph) MP.scan_none)
         as (mstate c (CP.hof (CP.xc [])) (Own.pph (CP.xc []).ph) (FG.spof (scan_of (CP.xc []))));
    fold (mof c []);
    fold (crep3 c sty []);
    rewrite (crep3 c sty [])
         as (if ok then crep3 c sty []
             else is_heap c.heap 'g ** pages_raw c.t ** R.pts_to c.pr 'p0 ** R.pts_to c.cr 'c0 **
                  is_minor c.mh 'd 'b ** A.pts_to c.tb 'tv ** R.pts_to c.tn 'n **
                  mstate c 'g Ph.Idle MP.scan_none);
    ok
  } else {
    rewrite (if ok then PT.crep c.heap c.t c.pr c.cr sty []
             else is_heap c.heap 'g ** pages_raw c.t ** R.pts_to c.pr 'p0 ** R.pts_to c.cr 'c0)
         as (is_heap c.heap 'g ** pages_raw c.t ** R.pts_to c.pr 'p0 ** R.pts_to c.cr 'c0);
    rewrite (is_heap c.heap 'g ** pages_raw c.t ** R.pts_to c.pr 'p0 ** R.pts_to c.cr 'c0 **
             is_minor c.mh 'd 'b ** A.pts_to c.tb 'tv ** R.pts_to c.tn 'n **
             mstate c 'g Ph.Idle MP.scan_none)
         as (if ok then crep3 c sty []
             else is_heap c.heap 'g ** pages_raw c.t ** R.pts_to c.pr 'p0 ** R.pts_to c.cr 'c0 **
                  is_minor c.mh 'd 'b ** A.pts_to c.tb 'tv ** R.pts_to c.tn 'n **
                  mstate c 'g Ph.Idle MP.scan_none);
    ok
  }
}

/// ---------------------------------------------------------------------------
/// The program's root events (ghost)
/// ---------------------------------------------------------------------------

/// **`ERoots`**: the program's roots, replaced.
ghost fn roots3 (c: pcs) (#sty: erased style) (#es: erased (list event)) (rs: list M.value)
  requires crep3 c sty es ** pure (CR.allowed CP.pc sty (CP.xc es) (ERoots rs))
  ensures crep3 c sty (L.append es [ERoots rs])
{
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  PT.roots_top c.heap c.t c.pr c.cr rs;
  unfold PT.crep;
  with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
  fold (PT.crep c.heap c.t c.pr c.cr sty (L.append es [ERoots rs]));
  leave3 sty es (ERoots rs) d b tv (SZ.v n);
  CP.roots_cfg (CP.xc es) rs;
  mof_same c es (L.append es [ERoots rs]);
  fold (crep3 c sty (L.append es [ERoots rs]))
}

/// **`ERead`** of a major block's field into a new root.
ghost fn read3 (c: pcs) (#sty: erased style) (#es: erased (list event)) (o i: nat)
  requires crep3 c sty es ** pure (CR.allowed CP.pc sty (CP.xc es) (ERead (M.Major o) i))
  ensures crep3 c sty (L.append es [ERead (M.Major o) i])
{
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  PT.read_top c.heap c.t c.pr c.cr o i;
  unfold PT.crep;
  with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
  fold (PT.crep c.heap c.t c.pr c.cr sty (L.append es [ERead (M.Major o) i]));
  leave3 sty es (ERead (M.Major o) i) d b tv (SZ.v n);
  CP.read_cfg (CP.xc es) o i;
  mof_same c es (L.append es [ERead (M.Major o) i]);
  fold (crep3 c sty (L.append es [ERead (M.Major o) i]))
}

/// ---------------------------------------------------------------------------
/// The sweep
/// ---------------------------------------------------------------------------

/// **A sweep step**: `ESweep`, or `EEnd` when the sweep is done.
fn sweep3 (c: pcs) (#sty: erased style) (#es: erased (list event))
  requires crep3 c sty es ** pure (T.Sweeping? (CP.xc es).ph)
  returns more: bool
  ensures crep3 c sty (L.append es [if more then ESweep else EEnd]) **
          pure (CP.xc (L.append es [if more then ESweep else EEnd]) == step CP.pc (CP.xc es) (if more then ESweep else EEnd))
{
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  let more = PT.sweep_step_top c.heap c.t c.pr c.cr;
  unfold PT.crep;
  with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
  fold (PT.crep c.heap c.t c.pr c.cr sty (L.append es [if more then ESweep else EEnd]));
  leave3 sty es (if more then ESweep else EEnd) d b tv (SZ.v n);
  mof_off c es (L.append es [if more then ESweep else EEnd]);
  fold (crep3 c sty (L.append es [if more then ESweep else EEnd]));
  more
}

/// ---------------------------------------------------------------------------
/// The mark slice
/// ---------------------------------------------------------------------------

/// The events of a slice that left the heap `g2` at the position `sp2`:
/// `ESlice` of its moves, none when it made no move.
let slice1 (es: list event) (g2: SB.heap) (sp2: MP.scan_pos) : GTot (list event) =
  let mvs = PMk.slice_mvs es g2 sp2 in
  if Cons? mvs then L.append es [ESlice mvs] else es

/// ... then, when it ended marking, the hand-over.
let slice_es (es: list event) (g2: SB.heap) (sp2: MP.scan_pos) (fin: bool) : GTot (list event) =
  if fin then L.append (slice1 es g2 sp2) [EHandover] else slice1 es g2 sp2

/// The configuration after the slice's events.
#push-options "--z3rlimit 40"
let slice_side (sty: style) (es: list event) (g2: SB.heap) (sp2: MP.scan_pos)
               (d: minor_heap) (b: U64.t) (tv: Seq.seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ side3 es d b tv n /\ T.Marking? (CP.xc es).ph /\
                    S.mark_steps (CP.hof (CP.xc es)) (FG.spof (scan_of (CP.xc es))) g2 sp2)
          (ensures (let es1 = slice1 es g2 sp2 in
                    let x1 = CP.xc es1 in
                    CP.good sty es1 /\ side3 es1 d b tv n /\ CP.hof x1 == g2 /\ FG.spof (scan_of x1) == sp2 /\
                    x1.ph == T.Marking /\ CP.sof x1 == CP.sof (CP.xc es)))
  = let mvs = PMk.slice_mvs es g2 sp2 in
    PMk.slice_cfg sty es g2 sp2;
    if Cons? mvs then leave3 sty es (ESlice mvs) d b tv n
#pop-options

/// The page state, phase and cursor of a configuration, under its name.
ghost fn crep_as (c: pcs) (sty: style) (es es': list event) (g: SB.heap)
  requires is_heap c.heap g ** pages_st c.t (CP.sof (CP.xc es)).ps ** R.pts_to c.pr (CP.phase_code (CP.xc es).ph) **
           R.pts_to c.cr 0UL **
           pure (CP.good sty es' /\ g == CP.hof (CP.xc es') /\ CP.sof (CP.xc es') == CP.sof (CP.xc es) /\
                 (CP.xc es').ph == (CP.xc es).ph /\ CP.cursor_of (CP.xc es).ph == 0)
  ensures PT.crep c.heap c.t c.pr c.cr sty es'
{
  rewrite (is_heap c.heap g) as (is_heap c.heap (CP.hof (CP.xc es')));
  rewrite (pages_st c.t (CP.sof (CP.xc es)).ps) as (pages_st c.t (CP.sof (CP.xc es')).ps);
  rewrite (R.pts_to c.pr (CP.phase_code (CP.xc es).ph)) as (R.pts_to c.pr (CP.phase_code (CP.xc es').ph));
  fold (PT.crep c.heap c.t c.pr c.cr sty es')
}

/// **A mark slice**: akhil's `mark_slice` with the budget on the page heap,
/// as the event `ESlice` of the moves it made (none when it made none);
/// when it reports marking over (nothing grey, the cache empty), the
/// hand-over to the page sweep (`EHandover`), and the result is true.
#push-options "--z3rlimit 40"
fn slice3 (c: pcs) (budget: U64.t) (#sty: erased style) (#es: erased (list event))
  requires crep3 c sty es ** pure (T.Marking? (CP.xc es).ph)
  returns fin: bool
  ensures (exists* (g2: SB.heap) (sp2: MP.scan_pos). crep3 c sty (slice_es es g2 sp2 fin) **
             pure (fin ==> T.Sweeping? (CP.xc (slice_es es g2 sp2 fin)).ph)) **
          pure (GI.unbounded (U64.v budget) ==> fin)
{
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  unfold mof;
  unfold mstate;
  with st ov cc f r mw. assert (is_gray_stack c.stk st ** R.pts_to c.ovr ov **
    R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw);
  PMk.slice_heap sty es;
  FMk.cache_marking (CP.hof (CP.xc es)) st ov (MSI.pos cc f r);
  unfold PT.crep;
  with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
  rewrite (is_heap c.heap (CP.hof x)) as (is_heap c.heap (CP.hof (CP.xc es)));
  rewrite (pages_st c.t (CP.sof x).ps) as (pages_st c.t (CP.sof (CP.xc es)).ps);
  rewrite (R.pts_to c.pr (CP.phase_code x.ph)) as (R.pts_to c.pr (CP.phase_code (CP.xc es).ph));
  let fin = MSI.mark_slice c.heap c.stk c.ovr c.mcur c.mfld c.mrc c.mwr budget;
  with s2 st2 ov2 c2 f2 r2 m2. assert (is_heap c.heap s2 ** is_gray_stack c.stk st2 **
    R.pts_to c.ovr ov2 ** R.pts_to c.mcur c2 ** R.pts_to c.mfld f2 ** R.pts_to c.mrc r2 ** R.pts_to c.mwr m2);
  let sp2 : erased MP.scan_pos = MS.scan_of (MSI.pos c2 f2 r2);
  slice_side sty es s2 sp2 d b tv (SZ.v n);
  FMk.cache_marking s2 st2 ov2 (MSI.pos c2 f2 r2);
  U64.v_inj cv 0UL;
  rewrite (R.pts_to c.cr cv) as (R.pts_to c.cr 0UL);
  crep_as c sty es (slice1 es s2 sp2) s2;
  if fin {
    PMk.handover_ready sty (slice1 es s2 sp2) st2 ov2 (MSI.pos c2 f2 r2);
    PT.handover_top c.heap c.t c.pr c.cr #sty #(hide (slice1 es s2 sp2));
    unfold PT.crep;
    with x2 cv2. assert (is_heap c.heap (CP.hof x2) ** R.pts_to c.cr cv2);
    fold (PT.crep c.heap c.t c.pr c.cr sty (L.append (slice1 es s2 sp2) [EHandover]));
    leave3 sty (slice1 es s2 sp2) EHandover d b tv (SZ.v n);
    FMk.handover_cache s2 0UL st2 ov2 (MSI.pos c2 f2 r2);
    fold (mstate c s2 (Ph.Sweeping 0UL) (FG.spof (scan_of (CP.xc (slice1 es s2 sp2)))));
    rewrite (mstate c s2 (Ph.Sweeping 0UL) (FG.spof (scan_of (CP.xc (slice1 es s2 sp2)))))
         as (mstate c (CP.hof (CP.xc (slice_es es s2 sp2 true))) (Own.pph (CP.xc (slice_es es s2 sp2 true)).ph)
               (FG.spof (scan_of (CP.xc (slice_es es s2 sp2 true)))));
    fold (mof c (slice_es es s2 sp2 true));
    rewrite (PT.crep c.heap c.t c.pr c.cr sty (L.append (slice1 es s2 sp2) [EHandover]))
         as (PT.crep c.heap c.t c.pr c.cr sty (slice_es es s2 sp2 true));
    fold (crep3 c sty (slice_es es s2 sp2 true));
    true
  } else {
    fold (mstate c s2 Ph.Marking sp2);
    rewrite (mstate c s2 Ph.Marking sp2)
         as (mstate c (CP.hof (CP.xc (slice_es es s2 sp2 false))) (Own.pph (CP.xc (slice_es es s2 sp2 false)).ph)
               (FG.spof (scan_of (CP.xc (slice_es es s2 sp2 false)))));
    fold (mof c (slice_es es s2 sp2 false));
    rewrite (PT.crep c.heap c.t c.pr c.cr sty (slice1 es s2 sp2))
         as (PT.crep c.heap c.t c.pr c.cr sty (slice_es es s2 sp2 false));
    fold (crep3 c sty (slice_es es s2 sp2 false));
    false
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// Allocation, its Fill, and the table
/// ---------------------------------------------------------------------------

/// The model allocator's result, on the code's allocation.
let pc_alloc_ok (x: config CP.pc) (sz: M.size_t) (tag: M.tag_t) : prop =
  let (_, _, o) = AT.alloc_tag (PAl.iph x.ph) (CP.hof x) (CP.sof x).ps sz (PAl.tg tag) in
  let (_, _, r) = (CP.pc.a).T.alloc x.ph x.w.cmaj x.ast sz tag in
  o =!= 0UL ==> r == T.Ok (BF.maddr o)

/// No field of the new block is remembered before its Fill: a remembered
/// slot's block is kept, so in use, and the new block was not.
#push-options "--z3rlimit 40"
let fill_fresh (sty: style) (es: list event) (sz: M.size_t) (tag: M.tag_t) (vs: list M.value)
  : Lemma (requires CP.good sty es /\ CR.allowed CP.pc sty (CP.xc es) (EAlloc sz tag vs) /\ CM.rem_ok (CP.xc es) /\
                    (let x = CP.xc es in
                     let (_, _, o) = AT.alloc_tag (PAl.iph x.ph) (CP.hof x) (CP.sof x).ps sz (PAl.tg tag) in o =!= 0UL))
          (ensures (let x = CP.xc es in
                    let (_, _, o) = AT.alloc_tag (PAl.iph x.ph) (CP.hof x) (CP.sof x).ps sz (PAl.tg tag) in
                    forall (j: nat). ~(L.memP (BF.maddr o, j) x.w.crem)))
  = let x = CP.xc es in
    let (g', _, o) = AT.alloc_tag (PAl.iph x.ph) (CP.hof x) (CP.sof x).ps sz (PAl.tg tag) in
    let m = BF.maddr o in
    let e = EAlloc sz tag vs in
    let x' = step CP.pc x e in
    CP.components ();
    CR.step_facts CP.pc sty W.msize W.ywords es e;
    CP.alloc_some sty es sz tag vs;
    CM.new_block sty es sz tag;
    CP.palloc_eq x sz tag;
    assert (pc_alloc_ok x sz tag);
    assert (in_use_c x m == false /\ kept x' m)
#pop-options

/// What the allocation does to the run, the nursery, the table and the mark
/// cache.
#push-options "--z3rlimit 40"
let alloc_side3 (sty: style) (es: list event) (wz: nat) (tag: nat) (vs: list M.value) (ws: Seq.seq U64.t)
    (d: minor_heap) (b: U64.t) (tv: Seq.seq U64.t) (n: nat)
    (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos)
  : Lemma (requires CP.good sty es /\ side3 es d b tv n /\ tag < 256 /\ wz >= 1 /\
                    CR.allowed CP.pc sty (CP.xc es) (EAlloc wz tag vs) /\
                    Seq.length ws == wz /\
                    (forall (i: nat). i < wz ==> Seq.index ws i == W.concv (L.index vs i)) /\
                    MS.mark_cache_ok (CP.hof (CP.xc es)) (Own.pph (CP.xc es).ph) st ov p)
          (ensures (let x = CP.xc es in
                    let (_, _, o) = AT.alloc_tag (PAl.iph x.ph) (CP.hof x) (CP.sof x).ps wz (PAl.tg tag) in
                    let es' = L.append es [EAlloc wz tag vs] in
                    let x' = CP.xc es' in
                    CP.good sty es' /\ x'.ph == x.ph /\ x'.ms == x.ms /\
                    MS.mark_cache_ok (CP.hof x') (Own.pph x'.ph) st ov p /\
                    (o == 0UL ==> side3 es' d b tv n) /\
                    (o =!= 0UL ==>
                       Abs.pos (BF.maddr o) + 8 == U64.v o /\ U64.v o + 8 * wz <= SB.heap_size /\
                       Fw.mst d b == x'.w.cyng /\ CM.rem_ok x' /\ x'.stopped == false /\
                       (forall (j: nat). ~(L.memP (BF.maddr o, j) x.w.crem)) /\
                       x'.w.crem == L.append x.w.crem (CM.ynew_s (BF.maddr o) (tag < 251) ws 0))))
  = let x = CP.xc es in
    let e = EAlloc wz tag vs in
    let (g', _, o) = AT.alloc_tag (PAl.iph x.ph) (CP.hof x) (CP.sof x).ps wz (PAl.tg tag) in
    PMk.alloc_cache sty es wz tag vs st ov p;
    if o = 0UL then begin
      CP.alloc_none sty es wz tag vs;
      CP.snoc sty es e
    end
    else begin
      CP.alloc_some sty es wz tag vs;
      CP.snoc sty es e;
      CM.alloc_rem sty es wz tag vs;
      CM.ynew_code g' (BF.maddr o) 0 vs ws;
      fill_fresh sty es wz tag vs
    end
#pop-options

/// An empty remembered set: the table is empty.
#push-options "--fuel 1"
let tbl_e_empty (tv: Seq.seq U64.t) (n: nat) (rem: list M.slot)
  : Lemma (requires Gl.tbl_e tv n rem) (ensures rem == [] ==> n == 0)
  = eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl rem
    with begin
      match sl with
      | [] -> ()
      | s :: _ -> Dup.tbl_d_mem tv n sl rem s
    end
#pop-options

/// **`EAlloc`**: when the table has room for the block's fields, the page
/// allocation of the phase and the Fill (step 1's `alloc_top`), then the
/// Fill's young fields of a scannable block appended to the table, in
/// order; returns the block's first-field address, or 0 when there is no
/// room in the heap (then the configuration does not change).  When the
/// table has no room, nothing is done and the result is 1 (no event; a
/// minor collection empties it): never when the remembered set is empty and
/// the block fits the table.
#push-options "--z3rlimit 40"
fn alloc3 (c: pcs) (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256}) (fs: A.array U64.t) (#p: perm)
  (#ws: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event)) (vs: erased (list M.value))
  requires crep3 c sty es ** A.pts_to fs #p ws **
           pure (Seq.length ws == U64.v wz /\ L.length vs == U64.v wz /\
                 (forall (i: nat). i < U64.v wz ==> Seq.index ws i == W.concv (L.index vs i)) /\
                 CR.allowed CP.pc sty (CP.xc es) (EAlloc (U64.v wz) (U64.v tag) vs))
  returns o: U64.t
  ensures A.pts_to fs #p ws **
          (if o = 1UL then crep3 c sty es else crep3 c sty (L.append es [EAlloc (U64.v wz) (U64.v tag) vs])) **
          pure ((o == 0UL ==> CP.xc (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]) == CP.xc es) /\
                ((CP.xc es).w.crem == [] /\ U64.v wz <= SZ.v c.tcap ==> o =!= 1UL) /\
                (o =!= 1UL ==>
                   (let x = CP.xc es in
                    let (_, _, o') = AT.alloc_tag (PAl.iph x.ph) (CP.hof x) (CP.sof x).ps (U64.v wz) (PAl.tg (U64.v tag)) in
                    o == o')))
{
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  let nv = !c.tn;
  Gl.tbl_e_len tv (SZ.v nv) (CP.xc es).w.crem;
  let wzs = SZ.uint64_to_sizet wz;
  if (SZ.lte wzs (SZ.sub c.tcap nv)) {
    unfold mof;
    unfold mstate;
    with st ov cc f r mw. assert (is_gray_stack c.stk st ** R.pts_to c.ovr ov **
      R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw);
    alloc_side3 sty es (U64.v wz) (U64.v tag) vs ws d b tv (SZ.v nv) st ov (MSI.pos cc f r);
    let o = PT.alloc_top c.heap c.t c.pr c.cr wz tag fs vs;
    fold (mstate c (CP.hof (CP.xc (L.append es [EAlloc (U64.v wz) (U64.v tag) vs])))
            (Own.pph (CP.xc (L.append es [EAlloc (U64.v wz) (U64.v tag) vs])).ph)
            (FG.spof (scan_of (CP.xc (L.append es [EAlloc (U64.v wz) (U64.v tag) vs])))));
    fold (mof c (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]));
    if (o = 0UL) {
      fold (crep3 c sty (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]));
      rewrite (crep3 c sty (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]))
           as (if 0UL = 1UL then crep3 c sty es else crep3 c sty (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]));
      0UL
    } else {
      let sc = U64.lt tag 251UL;
      let m : erased nat = BF.maddr o;
      assert (pure (Abs.pos m + 8 == U64.v o /\ U64.v o + 8 * U64.v wz <= SB.heap_size));
      Gl.fill_start (CP.xc es).w.crem tv (SZ.v nv) m sc ws;
      let mut k = 0UL;
      while (U64.lt !k wz)
        invariant exists* vk tvk nk.
          R.pts_to k vk ** A.pts_to c.tb tvk ** R.pts_to c.tn nk ** A.pts_to fs #p ws **
          pure (U64.v vk <= U64.v wz /\ Seq.length tvk == SZ.v c.tcap /\
                Abs.pos m + 8 == U64.v o /\ U64.v o + 8 * U64.v wz <= SB.heap_size /\
                SZ.v nk <= SZ.v nv + U64.v vk /\
                Gl.tbl_e tvk (SZ.v nk) (L.append (CP.xc es).w.crem (CM.ypre m sc ws (U64.v vk))))
        decreases (U64.v wz - U64.v !k)
      {
        let vk = !k;
        with tvk nk. assert (A.pts_to c.tb tvk ** R.pts_to c.tn nk);
        let w = fs.(SZ.uint64_to_sizet vk);
        if (sc && TM.young_u64 w) {
          let nk' = !c.tn;
          TM.slot_at o m (U64.v vk) (U64.v wz);
          let a = TM.field_addr o vk wz;
          U64.v_inj a (CM.slot_word (reveal m, U64.v vk));
          Gl.fill_step (CP.xc es).w.crem tvk (SZ.v nk') m sc ws (U64.v vk);
          c.tb.(nk') <- a;
          c.tn := SZ.add nk' 1sz;
          k := U64.add vk 1UL
        } else {
          Gl.fill_skip (CP.xc es).w.crem tvk (SZ.v nk) m sc ws (U64.v vk);
          k := U64.add vk 1UL
        }
      };
      with tvk nk. assert (A.pts_to c.tb tvk ** R.pts_to c.tn nk);
      Gl.fill_end (CP.xc es).w.crem tvk (SZ.v nk) m sc ws;
      fold (crep3 c sty (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]));
      rewrite (crep3 c sty (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]))
           as (if o = 1UL then crep3 c sty es else crep3 c sty (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]));
      o
    }
  } else {
    tbl_e_empty tv (SZ.v nv) (CP.xc es).w.crem;
    fold (crep3 c sty es);
    rewrite (crep3 c sty es)
         as (if 1UL = 1UL then crep3 c sty es else crep3 c sty (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]));
    1UL
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// The nursery's events
/// ---------------------------------------------------------------------------

/// What the young allocation does to the run.
#push-options "--z3rlimit 40"
let yalloc_side3 (sty: style) (es: list event) (wz: M.size_t) (tag: M.tag_t) (vs: list M.value)
                 (d: minor_heap) (b: U64.t) (tv: Seq.seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ side3 es d b tv n /\
                    style_ok sty (CP.xc es) (EYoungAlloc wz tag vs) /\ mutator_ok (CP.xc es) (EYoungAlloc wz tag vs) /\
                    wz <= max_young_wosize /\ U64.v b % 8 == 0 /\ U64.v b + 8 * (wz + 1) <= minor_heap_size)
          (ensures (Y.msz ();
                    let d1 = Y.mwrite d (U64.v b) (W.enc_hdr (Y.white_hdr wz tag)) in
                    let d2 = Y.write_fields d1 (U64.v b + 8) vs in
                    let b2 = U64.uint_to_t (U64.v b + 8 * (wz + 1)) in
                    let es' = L.append es [EYoungAlloc wz tag vs] in
                    CP.good sty es' /\ side3 es' d2 b2 tv n /\
                    CP.hof (CP.xc es') == CP.hof (CP.xc es) /\ CP.sof (CP.xc es') == CP.sof (CP.xc es) /\
                    (CP.xc es').ph == (CP.xc es).ph /\ (CP.xc es').ms == (CP.xc es).ms))
  = let x = CP.xc es in
    let e = EYoungAlloc wz tag vs in
    assert (Some? (Y.yalloc x.w.cyng wz tag vs));
    assert (CR.allowed CP.pc sty x e);
    CP.snoc sty es e;
    PD.rem_leave3 sty es e
#pop-options

/// **`EYoungAlloc`**: a white header at the bump, the fields after it, the
/// bump past them (as `Pages.TopMinor.yalloc2`).  Returns the object's
/// address, or 0 when the object is too big or the nursery has no room:
/// then no event.
#push-options "--z3rlimit 40"
fn yalloc3 (c: pcs) (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256}) (fs: A.array U64.t) (#p: perm)
  (#ws: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event)) (vs: erased (list M.value))
  requires crep3 c sty es ** A.pts_to fs #p ws **
           pure (Seq.length ws == U64.v wz /\ L.length vs == U64.v wz /\
                 (forall (i: nat). i < U64.v wz ==> Seq.index ws i == W.concv (L.index vs i)) /\
                 style_ok sty (CP.xc es) (EYoungAlloc (U64.v wz) (U64.v tag) vs) /\
                 mutator_ok (CP.xc es) (EYoungAlloc (U64.v wz) (U64.v tag) vs))
  returns o: U64.t
  ensures A.pts_to fs #p ws **
          (if o = 0UL then crep3 c sty es else crep3 c sty (L.append es [EYoungAlloc (U64.v wz) (U64.v tag) vs]))
{
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  unfold is_minor;
  let bv = !c.mh.bump_ref;
  fold (is_minor c.mh d b);
  if (U64.lte wz max_young_wosize_u64) {
  TM.room_arith bv wz;
  if (U64.lte (U64.add bv (U64.mul 8UL (U64.add wz 1UL))) minor_heap_size_u64) {
    Y.msz ();
    TM.hdr_eq wz tag;
    let hdr = Obj.makeHeader wz Hdr.White tag;
    TM.mwrite_eq d bv hdr;
    minor_write c.mh bv hdr;
    TM.yfill c.mh bv wz fs vs;
    with dk. assert (is_minor c.mh dk b);
    let b2 = U64.add bv (U64.mul 8UL (U64.add wz 1UL));
    TM.bump_next bv wz;
    unfold is_minor;
    c.mh.bump_ref := b2;
    fold (is_minor c.mh dk b2);
    yalloc_side3 sty es (U64.v wz) (U64.v tag) vs d b tv (SZ.v n);
    PT.young_top c.heap c.t c.pr c.cr (EYoungAlloc (U64.v wz) (U64.v tag) vs);
    mof_same c es (L.append es [EYoungAlloc (U64.v wz) (U64.v tag) vs]);
    fold (crep3 c sty (L.append es [EYoungAlloc (U64.v wz) (U64.v tag) vs]));
    let o = U64.add bv 8UL;
    rewrite (crep3 c sty (L.append es [EYoungAlloc (U64.v wz) (U64.v tag) vs]))
         as (if o = 0UL then crep3 c sty es else crep3 c sty (L.append es [EYoungAlloc (U64.v wz) (U64.v tag) vs]));
    o
  } else {
    fold (crep3 c sty es);
    rewrite (crep3 c sty es)
         as (if 0UL = 0UL then crep3 c sty es else crep3 c sty (L.append es [EYoungAlloc (U64.v wz) (U64.v tag) vs]));
    0UL
  }
  } else {
    fold (crep3 c sty es);
    rewrite (crep3 c sty es)
         as (if 0UL = 0UL then crep3 c sty es else crep3 c sty (L.append es [EYoungAlloc (U64.v wz) (U64.v tag) vs]));
    0UL
  }
}
#pop-options

/// **`EWrite` into a young block**: the word stored in the nursery, at the
/// field's offset `8 * (o + 1 + i)` (no barrier: 4.14's `Is_young` test in
/// C).
#push-options "--z3rlimit 40"
fn ywrite3 (c: pcs) (a: U64.t) (w: U64.t) (#sty: erased style) (#es: erased (list event))
  (o i: erased nat) (v: erased M.value)
  requires crep3 c sty es **
           pure (CR.allowed CP.pc sty (CP.xc es) (EWrite (M.Young o) i v) /\
                 U64.v a == 8 * (o + 1 + i) /\ w == W.concv v)
  ensures crep3 c sty (L.append es [EWrite (M.Young o) i v])
{
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  PW.write_young sty es o i v;
  PD.rem_leave3 sty es (EWrite (M.Young o) i v);
  TM.mwrite_eq d a w;
  minor_write c.mh a w;
  PT.young_top c.heap c.t c.pr c.cr (EWrite (M.Young o) i v);
  mof_same c es (L.append es [EWrite (M.Young o) i v]);
  fold (crep3 c sty (L.append es [EWrite (M.Young o) i v]))
}
#pop-options

/// ---------------------------------------------------------------------------
/// The barrier
/// ---------------------------------------------------------------------------

/// The code's tests are the model's: the block scannable, and marking.
let tag_scan (g: SB.heap) (obj: obj_addr) (h: U64.t)
  : Lemma (requires h == GC.Spec.Heap.read_word g (GC.Spec.Heap.hd_address obj))
          (ensures U64.lt (Obj.getTag h) 251UL <==> GC.Spec.Fields.scannable g obj)
  = SO.tag_of_object_spec obj g;
    SO.is_no_scan_spec obj g;
    Obj.getTag_eq h;
    SO.no_scan_tag_val ();
    assert (GC.Spec.Fields.scannable g obj == not (SO.is_no_scan obj g))

let marking_eq (ph: T.phase PAl.pprog) : Lemma ((CP.phase_code ph = 1uy) <==> T.Marking? ph) = ()

/// The heap, stack and flag the code leaves are the barrier's.
let after_darken (dk: bool) (g s1: SB.heap) (st st1: Seq.seq obj_addr) (ov ov1: bool) (cap: nat) (a: hp_addr) (w: U64.t)
  : Lemma (requires (dk ==> (s1, st1) == MB.check_and_darken_bounded_spec g st (GC.Spec.Heap.read_word g a) cap /\
                            ov1 == (ov || Seq.length st = cap)) /\
                    (not dk ==> s1 == g /\ st1 == st /\ ov1 == ov))
          (ensures GC.Spec.Heap.write_word s1 a w == FWr.code_heap dk g st cap a w /\
                   st1 == FWr.code_stack dk g st cap a /\ ov1 == FWr.code_ov dk st ov cap)
  = ()

/// The barrier's darkening, when `dk`: the overflow flag raised when the
/// stack is full, then akhil's bounded darkening of the old value.
fn darken_if (heap: heap_t) (stk: gray_stack) (ovr: R.ref bool) (dk: bool) (old: U64.t)
  (#s: erased SB.heap) (#st: erased (Seq.seq obj_addr)) (#ov: erased bool)
  requires is_heap heap s ** is_gray_stack stk st ** R.pts_to ovr ov ** pure (Seq.length st <= stack_capacity stk)
  ensures exists* s1 st1 ov1. is_heap heap s1 ** is_gray_stack stk st1 ** R.pts_to ovr ov1 **
          pure ((dk ==> (s1, st1) == MB.check_and_darken_bounded_spec s st old (stack_capacity stk) /\
                        ov1 == (reveal ov || Seq.length st = stack_capacity stk)) /\
                (not dk ==> s1 == reveal s /\ st1 == reveal st /\ ov1 == reveal ov))
{
  if dk {
    let full = is_full stk;
    let o = !ovr;
    ovr := (o || full);
    MB.check_and_darken_bounded heap stk old (hide (stack_capacity stk))
  } else {
    ()
  }
}

/// The slot appended to the table when `rc`.
fn push_if_rc (tb: A.array U64.t) (tn: R.ref SZ.t) (cap: SZ.t) (rc: bool) (a: U64.t)
  (#tv: erased (Seq.seq U64.t)) (#n: erased SZ.t)
  requires A.pts_to tb tv ** R.pts_to tn n ** pure (SZ.v n < SZ.v cap /\ Seq.length tv == SZ.v cap)
  ensures exists* tv' n'. A.pts_to tb tv' ** R.pts_to tn n' **
          pure (SZ.v n < Seq.length tv /\ Seq.length tv' == SZ.v cap /\
                (rc ==> tv' == Seq.upd tv (SZ.v n) a /\ SZ.v n' == SZ.v n + 1) /\
                (not rc ==> tv' == reveal tv /\ n' == reveal n))
{
  if rc {
    let nv = !tn;
    tb.(nv) <- a;
    tn := SZ.add nv 1sz
  } else {
    ()
  }
}

/// **`EWrite` into a major block** (`caml_modify`), as akhil builds his
/// barrier (`GC.Gen.Impl.Barrier.modify_at`): while marking a scannable
/// block, the old value darkened (the flag raised when the stack is full);
/// then the store; the slot appended to the table when the block is
/// scannable and akhil's barrier says to remember it (the new value young
/// and the old one not, `GB.modify_records`).  `obj` is the block's
/// first-field address.  When the table is full nothing is done and the
/// result is false (no event; a minor collection empties it).
#push-options "--z3rlimit 40"
fn write3r (cp: R.ref pcs) (obj: obj_addr) (i: U64.t) (w: U64.t) (#q: perm) (#c: erased pcs)
  (#sty: erased style) (#es: erased (list event))
  (o: erased nat) (v: erased M.value)
  requires R.pts_to cp #q c ** crep3 c sty es **
           pure (CR.allowed CP.pc sty (CP.xc es) (EWrite (M.Major o) (U64.v i) v) /\
                 U64.v obj == Abs.pos o + 8 /\ w == W.concv v)
  returns ok: bool
  ensures R.pts_to cp #q c **
          (if ok then crep3 c sty (L.append es [EWrite (M.Major o) (U64.v i) v]) else crep3 c sty es) **
          pure ((CP.xc es).w.crem == [] /\ SZ.v (reveal c).tcap > 0 ==> ok)
{
  let c = !cp;
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  let nv = !c.tn;
  Gl.tbl_e_len tv (SZ.v nv) (CP.xc es).w.crem;
  if (SZ.lt nv c.tcap) {
    unfold mof;
    unfold mstate;
    with st ov cc f r mw. assert (is_gray_stack c.stk st ** R.pts_to c.ovr ov **
      R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw);
    stack_facts c.stk;
    PW.write_major sty es o (U64.v i) v st ov (MSI.pos cc f r) (stack_capacity c.stk);
    PD.write_tbl sty es o (U64.v i) v tv (SZ.v nv);
    BF.obj_of_v o;
    U64.v_inj obj (Abs.obj_of o);
    let a : hp_addr = U64.add obj (U64.mul 8UL i);
    U64.v_inj a (Abs.hp (o + 1 + U64.v i));
    unfold PT.crep;
    with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
    rewrite (is_heap c.heap (CP.hof x)) as (is_heap c.heap (CP.hof (CP.xc es)));
    let h = read_word c.heap (GC.Spec.Heap.hd_address obj);
    tag_scan (CP.hof (CP.xc es)) obj h;
    let scn = U64.lt (Obj.getTag h) 251UL;
    let pcode = !c.pr;
    marking_eq x.ph;
    let marking = (pcode = 1uy);
    let old = read_word c.heap a;
    FMi.young_eq w;
    FMi.young_eq old;
    let rc = scn && TM.young_tr w && not (TM.young_tr old);
    darken_if c.heap c.stk c.ovr (marking && scn) old;
    with s1 st1 ov1. assert (is_heap c.heap s1 ** is_gray_stack c.stk st1 ** R.pts_to c.ovr ov1);
    after_darken (marking && scn) (CP.hof (CP.xc es)) s1 st st1 ov ov1 (stack_capacity c.stk) a w;
    write_word c.heap a w;
    push_if_rc c.tb c.tn c.tcap rc a;
    rewrite (is_heap c.heap (GC.Spec.Heap.write_word s1 a w))
         as (is_heap c.heap (CP.hof (CP.xc (L.append es [EWrite (M.Major o) (U64.v i) v]))));
    rewrite (pages_st c.t (CP.sof x).ps)
         as (pages_st c.t (CP.sof (CP.xc (L.append es [EWrite (M.Major o) (U64.v i) v]))).ps);
    rewrite (R.pts_to c.pr (CP.phase_code x.ph))
         as (R.pts_to c.pr (CP.phase_code (CP.xc (L.append es [EWrite (M.Major o) (U64.v i) v])).ph));
    fold (PT.crep c.heap c.t c.pr c.cr sty (L.append es [EWrite (M.Major o) (U64.v i) v]));
    fold (mstate c (CP.hof (CP.xc (L.append es [EWrite (M.Major o) (U64.v i) v])))
            (Own.pph (CP.xc (L.append es [EWrite (M.Major o) (U64.v i) v])).ph)
            (FG.spof (scan_of (CP.xc (L.append es [EWrite (M.Major o) (U64.v i) v])))));
    fold (mof c (L.append es [EWrite (M.Major o) (U64.v i) v]));
    fold (crep3 c sty (L.append es [EWrite (M.Major o) (U64.v i) v]));
    rewrite (crep3 c sty (L.append es [EWrite (M.Major o) (U64.v i) v]))
         as (if true then crep3 c sty (L.append es [EWrite (M.Major o) (U64.v i) v]) else crep3 c sty es);
    true
  } else {
    tbl_e_empty tv (SZ.v nv) (CP.xc es).w.crem;
    fold (crep3 c sty es);
    rewrite (crep3 c sty es)
         as (if false then crep3 c sty (L.append es [EWrite (M.Major o) (U64.v i) v]) else crep3 c sty es);
    false
  }
}
#pop-options

/// **`write3` with the state by value**: `write3r` on a cell holding it.
/// The runtime calls `write3r` with its state's address (a 160-byte record
/// is copied on every call otherwise, design doc §18.28).
fn write3 (c: pcs) (obj: obj_addr) (i: U64.t) (w: U64.t) (#sty: erased style) (#es: erased (list event))
  (o: erased nat) (v: erased M.value)
  requires crep3 c sty es **
           pure (CR.allowed CP.pc sty (CP.xc es) (EWrite (M.Major o) (U64.v i) v) /\
                 U64.v obj == Abs.pos o + 8 /\ w == W.concv v)
  returns ok: bool
  ensures (if ok then crep3 c sty (L.append es [EWrite (M.Major o) (U64.v i) v]) else crep3 c sty es) **
          pure ((CP.xc es).w.crem == [] /\ SZ.v c.tcap > 0 ==> ok)
{
  let mut cp = c;
  let ok = write3r cp obj i w o v;
  ok
}

/// ---------------------------------------------------------------------------
/// The barrier given the slot
/// ---------------------------------------------------------------------------

/// The configuration after a write, and what the code's pieces must be for
/// it: the heap `g'`, the stack and flag, the table.
let written3 (c: pcs) (sty: style) (es es': list event) (d: minor_heap) (b: U64.t) (g': SB.heap)
    (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos) (tv: Seq.seq U64.t) (n: nat) : prop =
  let x = CP.xc es in
  let x' = CP.xc es' in
  CP.good sty es' /\ g' == CP.hof x' /\ CP.sof x' == CP.sof x /\ x'.ph == x.ph /\ x'.ms == x.ms /\
  MS.mark_cache_ok g' (Own.pph x.ph) st ov p /\ MS.scan_of p == FG.spof (scan_of x) /\
  side3 es' d b tv n /\ Seq.length tv == SZ.v c.tcap

/// The pieces, after the write, are the representation of the longer run.
ghost fn write_done3 (c: pcs) (sty: style) (es es': list event) (#d: minor_heap) (#b: U64.t) (#g': SB.heap) (#cv: U64.t)
    (#st: Seq.seq obj_addr) (#ov: bool) (#cc #f #r #mw: U64.t) (#tv: Seq.seq U64.t) (#n: SZ.t)
  requires is_heap c.heap g' ** pages_st c.t (CP.sof (CP.xc es)).ps **
           R.pts_to c.pr (CP.phase_code (CP.xc es).ph) ** R.pts_to c.cr cv **
           is_gray_stack c.stk st ** R.pts_to c.ovr ov **
           R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw **
           is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n **
           pure (written3 c sty es es' d b g' st ov (MSI.pos cc f r) tv (SZ.v n) /\
                 U64.v cv == CP.cursor_of (CP.xc es).ph)
  ensures crep3 c sty es'
{
  rewrite (is_heap c.heap g') as (is_heap c.heap (CP.hof (CP.xc es')));
  rewrite (pages_st c.t (CP.sof (CP.xc es)).ps) as (pages_st c.t (CP.sof (CP.xc es')).ps);
  rewrite (R.pts_to c.pr (CP.phase_code (CP.xc es).ph)) as (R.pts_to c.pr (CP.phase_code (CP.xc es').ph));
  fold (PT.crep c.heap c.t c.pr c.cr sty es');
  fold (mstate c (CP.hof (CP.xc es')) (Own.pph (CP.xc es').ph) (FG.spof (scan_of (CP.xc es'))));
  fold (mof c es');
  fold (crep3 c sty es')
}

/// What `write3s` asks: the event allowed, the slot's address and the word,
/// and the block scannable (`Abs.pos o + 8 < heap_size` follows from
/// `allowed`; it makes `Abs.obj_of o` well typed).
let slot_ok3 (sty: style) (es: list event) (a: hp_addr) (w: U64.t) (o i: nat) (v: M.value) : prop =
  CR.allowed CP.pc sty (CP.xc es) (EWrite (M.Major o) i v) /\
  U64.v a == Abs.pos (o + 1 + i) /\ w == W.concv v /\
  Abs.pos o + 8 < heap_size /\ GC.Spec.Fields.scannable (CP.hof (CP.xc es)) (Abs.obj_of o)

/// The barrier remembers the slot.
let recs (g: SB.heap) (a: hp_addr) (w: U64.t) : GTot bool =
  W.is_young_w w && not (W.is_young_w (GC.Spec.Heap.read_word g a))

/// The write's facts at the slot (`CodePagesWrite.write_major`,
/// `WriteTable.write_tbl_any`): with `dk` marking, the heap, stack and flag
/// the barrier leaves, and the table with the slot appended when it is
/// remembered, unchanged otherwise.
#push-options "--z3rlimit 40"
let slot_write3 (c: pcs) (sty: style) (es: list event) (a: hp_addr) (w: U64.t) (o i: nat) (v: M.value)
    (d: minor_heap) (b: U64.t) (tv: Seq.seq U64.t) (n: nat)
    (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos) (cap: nat)
  : Lemma (requires CP.good sty es /\ side3 es d b tv n /\ Seq.length tv == SZ.v c.tcap /\ slot_ok3 sty es a w o i v /\
                    MS.mark_cache_ok (CP.hof (CP.xc es)) (Own.pph (CP.xc es).ph) st ov p /\
                    MS.scan_of p == FG.spof (scan_of (CP.xc es)) /\ Seq.length st <= cap)
          (ensures (let g = CP.hof (CP.xc es) in
                    let dk = T.Marking? (CP.xc es).ph in
                    let g' = FWr.code_heap dk g st cap a w in
                    let st' = FWr.code_stack dk g st cap a in
                    let ov' = FWr.code_ov dk st ov cap in
                    (recs g a w /\ n < Seq.length tv ==>
                      written3 c sty es (L.append es [EWrite (M.Major o) i v]) d b g' st' ov' p (Seq.upd tv n a) (n + 1)) /\
                    (not (recs g a w) ==> written3 c sty es (L.append es [EWrite (M.Major o) i v]) d b g' st' ov' p tv n)))
  = PW.write_major sty es o i v st ov p cap;
    WT.write_tbl_any sty es o i v tv n;
    U64.v_inj a (Abs.hp (o + 1 + i));
    FMi.young_eq w;
    FMi.young_eq (GC.Spec.Heap.read_word (CP.hof (CP.xc es)) a)
#pop-options

/// Whether marking is on, from the phase code.
inline_for_extraction noextract
fn is_marking (r: R.ref U8.t) (#ph: erased (T.phase PAl.pprog))
  requires R.pts_to r (CP.phase_code ph)
  returns m: bool
  ensures R.pts_to r (CP.phase_code ph) ** pure (m == T.Marking? ph)
{
  let pcode = !r;
  marking_eq ph;
  (pcode = 1uy)
}

/// The remembering test: the old value read only when the new one is young.
inline_for_extraction noextract
fn rec_test (heap: heap_t) (a: hp_addr) (w: U64.t) (#g: erased SB.heap)
  requires is_heap heap g
  returns rc: bool
  ensures is_heap heap g ** pure (rc == recs g a w)
{
  if (TM.young_tr w) {
    let old = read_word heap a;
    not (TM.young_tr old)
  } else {
    false
  }
}

#push-options "--z3rlimit 40"
/// **The whole write, given the slot**: while marking the old value
/// darkened, then the store, then the slot appended to the table when it is
/// remembered.  Only that last case needs room: when the table is full there,
/// nothing is done and the result is false.  `write3s` calls it for a write
/// that remembers; its contract does not ask that.
///
/// Kept out of line in C, as `GC.Impl.FFGen.writegs_slow` and for its
/// reason (docs/fix2-fix3-design.md, step 0b).
[@@FStar.Attributes.CPrologue "KRML_NOINLINE"]
fn write3s_slow (cp: R.ref pcs) (a: hp_addr) (w: U64.t) (#q: perm) (#c: erased pcs)
  (#sty: erased style) (#es: erased (list event))
  (o i: erased nat) (v: erased M.value)
  requires R.pts_to cp #q c ** crep3 c sty es ** pure (slot_ok3 sty es a w o i v)
  returns ok: bool
  ensures R.pts_to cp #q c ** (if ok then crep3 c sty (L.append es [EWrite (M.Major o) i v]) else crep3 c sty es) **
          pure ((CP.xc es).w.crem == [] /\ SZ.v (reveal c).tcap > 0 ==> ok)
{
  let c = !cp;
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  unfold PT.crep;
  with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
  rewrite (is_heap c.heap (CP.hof x)) as (is_heap c.heap (CP.hof (CP.xc es)));
  rewrite (pages_st c.t (CP.sof x).ps) as (pages_st c.t (CP.sof (CP.xc es)).ps);
  rewrite (R.pts_to c.pr (CP.phase_code x.ph)) as (R.pts_to c.pr (CP.phase_code (CP.xc es).ph));
  let rc = rec_test c.heap a w;
  let nv = !c.tn;
  if (rc && not (SZ.lt nv c.tcap)) {
    tbl_e_empty tv (SZ.v nv) (CP.xc es).w.crem;
    fold (PT.crep c.heap c.t c.pr c.cr sty es);
    fold (crep3 c sty es);
    rewrite (crep3 c sty es) as (if false then crep3 c sty (L.append es [EWrite (M.Major o) i v]) else crep3 c sty es);
    false
  } else {
    unfold mof;
    unfold mstate;
    with st ov cc f r mw. assert (is_gray_stack c.stk st ** R.pts_to c.ovr ov **
      R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw);
    stack_facts c.stk;
    slot_write3 c sty es a w o i v d b tv (SZ.v nv) st ov (MSI.pos cc f r) (stack_capacity c.stk);
    let marking = is_marking c.pr;
    let old = read_word c.heap a;
    darken_if c.heap c.stk c.ovr marking old;
    with s1 st1 ov1. assert (is_heap c.heap s1 ** is_gray_stack c.stk st1 ** R.pts_to c.ovr ov1);
    after_darken marking (CP.hof (CP.xc es)) s1 st st1 ov ov1 (stack_capacity c.stk) a w;
    write_word c.heap a w;
    if rc {
      c.tb.(nv) <- a;
      c.tn := SZ.add nv 1sz;
      write_done3 c sty es (L.append es [EWrite (M.Major o) i v]);
      rewrite (crep3 c sty (L.append es [EWrite (M.Major o) i v]))
           as (if true then crep3 c sty (L.append es [EWrite (M.Major o) i v]) else crep3 c sty es);
      true
    } else {
      write_done3 c sty es (L.append es [EWrite (M.Major o) i v]);
      rewrite (crep3 c sty (L.append es [EWrite (M.Major o) i v]))
           as (if true then crep3 c sty (L.append es [EWrite (M.Major o) i v]) else crep3 c sty es);
      true
    }
  }
}
#pop-options

/// **The write that darkens and does not remember**: marking is on, the old
/// value is darkened, then the store.  The table is neither read nor written,
/// so the write always succeeds, whatever the table's room.  This is most
/// writes while marking; `write3s_slow` would load the table's state and
/// repeat the tests `write3s` has made (Fix 4B).  Out of line in C, as
/// `write3s_slow`, so that the darkening's registers are not saved at the
/// writes made outside marking.  The same as `GC.Impl.FFGen.writegs_mark`.
#push-options "--z3rlimit 40"
[@@FStar.Attributes.CPrologue "KRML_NOINLINE"]
fn write3s_mark (cp: R.ref pcs) (a: hp_addr) (w: U64.t) (#q: perm) (#c: erased pcs)
  (#sty: erased style) (#es: erased (list event))
  (o i: erased nat) (v: erased M.value)
  requires R.pts_to cp #q c ** crep3 c sty es **
           pure (slot_ok3 sty es a w o i v /\ T.Marking? (CP.xc es).ph /\ not (recs (CP.hof (CP.xc es)) a w))
  ensures R.pts_to cp #q c ** crep3 c sty (L.append es [EWrite (M.Major o) i v])
{
  let c = !cp;
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  unfold PT.crep;
  with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
  rewrite (is_heap c.heap (CP.hof x)) as (is_heap c.heap (CP.hof (CP.xc es)));
  rewrite (pages_st c.t (CP.sof x).ps) as (pages_st c.t (CP.sof (CP.xc es)).ps);
  rewrite (R.pts_to c.pr (CP.phase_code x.ph)) as (R.pts_to c.pr (CP.phase_code (CP.xc es).ph));
  unfold mof;
  unfold mstate;
  with st ov cc f r mw. assert (is_gray_stack c.stk st ** R.pts_to c.ovr ov **
    R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw);
  stack_facts c.stk;
  slot_write3 c sty es a w o i v d b tv (SZ.v n) st ov (MSI.pos cc f r) (stack_capacity c.stk);
  let old = read_word c.heap a;
  darken_if c.heap c.stk c.ovr true old;
  with s1 st1 ov1. assert (is_heap c.heap s1 ** is_gray_stack c.stk st1 ** R.pts_to c.ovr ov1);
  after_darken true (CP.hof (CP.xc es)) s1 st st1 ov ov1 (stack_capacity c.stk) a w;
  write_word c.heap a w;
  write_done3 c sty es (L.append es [EWrite (M.Major o) i v])
}
#pop-options

/// **`EWrite` into a major block, given the slot** (docs/fix2-fix3-design.md,
/// Fix 2, plan 2A+): `write3r`'s event and post, but
///   - the block `o` and the field `i` are ghost, as in akhil's
///     `GC.Gen.Impl.Barrier.modify_field`: the runtime passes the slot's
///     address `a` and looks no block up;
///   - that the block is scannable is asked of the caller, where `write3r`
///     reads the block's tag;
///   - the table's room is asked only of a write that remembers its slot
///     (`WriteTable.write_tbl_any`), so false means that the slot must be
///     remembered and the table is full;
///   - whether the slot is remembered is tested first; a write that
///     remembers goes to `write3s_slow` and one that only darkens to
///     `write3s_mark`, both out of line, before anything is written.
/// The same as `GC.Impl.FFGen.writegs` for first-fit.
#push-options "--z3rlimit 40"
fn write3s (cp: R.ref pcs) (a: hp_addr) (w: U64.t) (#q: perm) (#c: erased pcs)
  (#sty: erased style) (#es: erased (list event))
  (o i: erased nat) (v: erased M.value)
  requires R.pts_to cp #q c ** crep3 c sty es **
           pure (CR.allowed CP.pc sty (CP.xc es) (EWrite (M.Major o) i v) /\
                 U64.v a == Abs.pos (o + 1 + i) /\ w == W.concv v /\
                 Abs.pos o + 8 < heap_size /\ GC.Spec.Fields.scannable (CP.hof (CP.xc es)) (Abs.obj_of o))
  returns ok: bool
  ensures R.pts_to cp #q c **
          (if ok then crep3 c sty (L.append es [EWrite (M.Major o) i v]) else crep3 c sty es) **
          pure ((CP.xc es).w.crem == [] /\ SZ.v (reveal c).tcap > 0 ==> ok)
{
  let c = !cp;
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  unfold PT.crep;
  with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
  rewrite (is_heap c.heap (CP.hof x)) as (is_heap c.heap (CP.hof (CP.xc es)));
  rewrite (pages_st c.t (CP.sof x).ps) as (pages_st c.t (CP.sof (CP.xc es)).ps);
  rewrite (R.pts_to c.pr (CP.phase_code x.ph)) as (R.pts_to c.pr (CP.phase_code (CP.xc es).ph));
  let rc = rec_test c.heap a w;
  if rc {
    fold (PT.crep c.heap c.t c.pr c.cr sty es);
    fold (crep3 c sty es);
    write3s_slow cp a w o i v
  } else {
    let marking = is_marking c.pr;
    if marking {
      fold (PT.crep c.heap c.t c.pr c.cr sty es);
      fold (crep3 c sty es);
      write3s_mark cp a w o i v;
      rewrite (crep3 c sty (L.append es [EWrite (M.Major o) i v]))
           as (if true then crep3 c sty (L.append es [EWrite (M.Major o) i v]) else crep3 c sty es);
      true
    } else {
      unfold mof;
      unfold mstate;
      with st ov cc f r mw. assert (is_gray_stack c.stk st ** R.pts_to c.ovr ov **
        R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw);
      stack_facts c.stk;
      slot_write3 c sty es a w o i v d b tv (SZ.v n) st ov (MSI.pos cc f r) (stack_capacity c.stk);
      write_word c.heap a w;
      write_done3 c sty es (L.append es [EWrite (M.Major o) i v]);
      rewrite (crep3 c sty (L.append es [EWrite (M.Major o) i v]))
           as (if true then crep3 c sty (L.append es [EWrite (M.Major o) i v]) else crep3 c sty es);
      true
    }
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// The minor collection
/// ---------------------------------------------------------------------------

/// **The run stopped**: a minor collection's allocation failed, which is
/// the model's `OutOfRoom` (the table's repeats change nothing,
/// `CodePagesOwn.own_failed`).  The state is the code's; the run is one of
/// `pc` whose last configuration has stopped, so no further event is
/// allowed.
let stopped3 (c: pcs) (sty: style) (es: list event) : slprop =
  exists* (g: SB.heap) (st: GC.Spec.Pages.Inv.pstate) (ph: U8.t) (cv: U64.t) (d: minor_heap) (b: U64.t)
          (tv: Seq.seq U64.t) (n: SZ.t) (gph: Ph.gc_phase) (sp: MP.scan_pos).
    is_heap c.heap g ** pages_st c.t st ** R.pts_to c.pr ph ** R.pts_to c.cr cv **
    is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n ** mstate c g gph sp **
    pure (CP.good sty es /\ (CP.xc es).stopped == true)

/// **The collection on the code's roots**: the program's young roots `yv`
/// (given by the caller, in the model's order), then the young words of the
/// table's slots (`CodePagesDup.rsd`), the pages collection of the phase
/// (`GC.Impl.Pages.Minor.minor_collect`).  When no allocation failed,
/// `EMinor`, the table emptied; otherwise `EMinor` is the model's
/// `OutOfRoom` and the run stops (`stopped3`).  Returns the rewritten roots
/// (`roots_after`: with the caller's major roots `mr`, the members of the
/// roots' major words after the collection), in a vector the caller frees;
/// the success flag in `okr`.  The roots are gathered in one pass over the
/// table, with the queue as scratch space (`TopMinor.gather_roots`, design
/// doc §18.28).
#push-options "--z3rlimit 40"
fn minor_run3 (c: pcs) (fa q yr: A.array U64.t) (k0: SZ.t)
  (okr: R.ref bool) (#p: perm) (#yv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  (mr: erased (Seq.seq U64.t))
  requires crep3 c sty es ** A.pts_to fa 'fv ** A.pts_to q 'qv ** A.pts_to yr #p yv ** R.pts_to okr 'ok0 **
           pure (Seq.length 'fv == FA.fwd_array_size /\ Seq.length 'qv == FA.queue_size /\
                 Seq.length yv == SZ.v k0 /\
                 yv == LV.yroots (Y.ycabs (CP.xc es).w.cyng) (CP.xc es).w.croots /\
                 SZ.fits (SZ.v k0 + SZ.v c.tcap))
  returns rv: V.vec U64.t
  ensures exists* fv' qv' rs2 ok.
            A.pts_to fa fv' ** A.pts_to q qv' ** A.pts_to yr #p yv ** R.pts_to okr ok ** V.pts_to rv rs2 **
            (if ok then crep3 c sty (L.append es [EMinor]) else stopped3 c sty (L.append es [EMinor])) **
            pure (V.is_full_vec rv /\ ((CP.xc es).w.cyng == FM0.ms0 ==> ok) /\
                  (ok ==> Own.roots_after es mr rs2 /\
                          CP.xc (L.append es [EMinor]) == step CP.pc (CP.xc es) EMinor /\
                          (CP.xc (L.append es [EMinor])).ph == (CP.xc es).ph /\
                          (CP.xc (L.append es [EMinor])).w.cyng == minor_reset (CP.xc es).w.cyng /\
                          (CP.xc (L.append es [EMinor])).w.crem == []))
{
  unfold crep3;
  with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
  unfold mof;
  unfold mstate;
  with st ov cc f r mw. assert (is_gray_stack c.stk st ** R.pts_to c.ovr ov **
    R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw);
  Own.own_pre sty es tv (SZ.v n);
  CM.at_phase_of (CP.xc es).ph (CP.sof (CP.xc es));
  TM.zero_fwd fa;
  let nv = !c.tn;
  unfold PT.crep;
  with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
  rewrite (is_heap c.heap (CP.hof x)) as (is_heap c.heap (CP.hof (CP.xc es)));
  rewrite (pages_st c.t (CP.sof x).ps) as (pages_st c.t (CP.sof (CP.xc es)).ps);
  SZ.fits_lte (SZ.v k0 + SZ.v nv) (SZ.v k0 + SZ.v c.tcap);
  let mut lr = 0sz;
  let rv = TM.gather_roots c.heap c.tb nv yr k0 q lr;
  let len = !lr;
  V.to_array_pts_to rv;
  let ra = V.vec_to_array rv;
  rewrite (A.pts_to (V.vec_to_array rv) (Seq.append yv (CM.ypre_tbl (CP.hof (CP.xc es)) tv (SZ.v nv))))
       as (A.pts_to ra (Seq.append yv (CM.ypre_tbl (CP.hof (CP.xc es)) tv (SZ.v nv))));
  assert (pure (Seq.append yv (CM.ypre_tbl (CP.hof (CP.xc es)) tv (SZ.v nv)) == PD.rsd (CP.xc es) tv (SZ.v n)));
  let phc = !c.pr;
  CP.marking_code x.ph;
  let ok = IM.minor_collect c.mh c.heap c.t (phc = 1uy) ra len fa q c.tb nv
             #(CM.mtal (CP.xc es)) #(PAl.iph (CP.xc es).ph);
  with d2 b2 s2 st2 rs2. assert (is_minor c.mh d2 b2 ** is_heap c.heap s2 ** pages_st c.t st2 ** A.pts_to ra rs2);
  Own.own_cache sty es tv (SZ.v n) st ov (MSI.pos cc f r);
  Own.own_empty (CP.xc es) tv (SZ.v n);
  rewrite (A.pts_to ra rs2) as (A.pts_to (V.vec_to_array rv) rs2);
  V.to_vec_pts_to rv;
  okr := ok;
  if ok {
    Own.own_ok sty es tv (SZ.v n);
    Own.own_roots sty es tv (SZ.v n) mr rs2;
    c.tn := 0sz;
    Gl.tbl_e_nil tv;
    rewrite (is_heap c.heap s2) as (is_heap c.heap (CP.hof (CP.xc (L.append es [EMinor]))));
    rewrite (pages_st c.t st2) as (pages_st c.t (CP.sof (CP.xc (L.append es [EMinor]))).ps);
    rewrite (R.pts_to c.pr (CP.phase_code x.ph)) as (R.pts_to c.pr (CP.phase_code (CP.xc (L.append es [EMinor])).ph));
    fold (PT.crep c.heap c.t c.pr c.cr sty (L.append es [EMinor]));
    fold (mstate c (CP.hof (CP.xc (L.append es [EMinor]))) (Own.pph (CP.xc (L.append es [EMinor])).ph)
            (FG.spof (scan_of (CP.xc (L.append es [EMinor])))));
    fold (mof c (L.append es [EMinor]));
    fold (crep3 c sty (L.append es [EMinor]));
    rewrite (crep3 c sty (L.append es [EMinor]))
         as (if ok then crep3 c sty (L.append es [EMinor]) else stopped3 c sty (L.append es [EMinor]));
    rv
  } else {
    Own.own_stop sty es tv (SZ.v n);
    fold (mstate c s2 (Own.pph (CP.xc es).ph) (FG.spof (scan_of (CP.xc es))));
    fold (stopped3 c sty (L.append es [EMinor]));
    rewrite (stopped3 c sty (L.append es [EMinor]))
         as (if ok then crep3 c sty (L.append es [EMinor]) else stopped3 c sty (L.append es [EMinor]));
    rv
  }
}
#pop-options

/// **`EMinor`**: the collection on the program's young roots `yv` and the
/// table's slots, the table emptied.  Returns false when an allocation of
/// the collection failed (never on the empty nursery): the model's
/// `OutOfRoom`, and the run has stopped.  The forwarding array and the
/// queue are scratch space.
fn minor3 (c: pcs) (fa q yr: A.array U64.t) (k0: SZ.t)
  (#p: perm) (#yv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  requires crep3 c sty es ** A.pts_to fa 'fv ** A.pts_to q 'qv ** A.pts_to yr #p yv **
           pure (Seq.length 'fv == FA.fwd_array_size /\ Seq.length 'qv == FA.queue_size /\
                 Seq.length yv == SZ.v k0 /\
                 yv == LV.yroots (Y.ycabs (CP.xc es).w.cyng) (CP.xc es).w.croots /\
                 SZ.fits (SZ.v k0 + SZ.v c.tcap))
  returns ok: bool
  ensures (exists* fv' qv'. A.pts_to fa fv' ** A.pts_to q qv') ** A.pts_to yr #p yv **
          (if ok then crep3 c sty (L.append es [EMinor]) else stopped3 c sty (L.append es [EMinor])) **
          pure ((CP.xc es).w.cyng == FM0.ms0 ==> ok)
{
  let mut okr = false;
  let rv = minor_run3 c fa q yr k0 okr (hide Seq.empty);
  V.free rv;
  let ok = !okr;
  ok
}

/// ---------------------------------------------------------------------------
/// The start of a cycle
/// ---------------------------------------------------------------------------

/// The darkening array is the rewritten young roots, then the major ones.
let dark_eq (rs2 mr dv: Seq.seq U64.t) (k: nat)
  : Lemma (requires k <= Seq.length rs2 /\ Seq.length dv == k + Seq.length mr /\
                    (forall (j: nat). j < k ==> Seq.index dv j == Seq.index rs2 j) /\
                    (forall (j: nat). j < Seq.length mr ==> Seq.index dv (k + j) == Seq.index mr j))
          (ensures dv == Seq.append (Seq.slice rs2 0 k) mr)
  = assert (Seq.equal dv (Seq.append (Seq.slice rs2 0 k) mr))

/// The start's facts, after the collection: the darkening array has the
/// members of the model's start words (the nursery is empty), the run one
/// event longer is the model's `EStart`, and akhil's root darkening is its
/// heap.
#push-options "--z3rlimit 40"
let start_side (sty: style) (es: list event) (mr rs2 dv: Seq.seq U64.t) (d: minor_heap) (b: U64.t)
    (tv: Seq.seq U64.t) (n: nat)
  : Lemma (requires CP.good sty (L.append es [EMinor]) /\ side3 (L.append es [EMinor]) d b tv n /\
                    Own.roots_after es mr rs2 /\ Own.mr_ok es mr /\
                    T.Idle? (CP.xc (L.append es [EMinor])).ph /\
                    (CP.xc (L.append es [EMinor])).w.cyng == minor_reset (CP.xc es).w.cyng /\
                    (CP.xc (L.append es [EMinor])).w.crem == [] /\
                    dv == Seq.append (Seq.slice rs2 0 (Own.kof es)) mr)
          (ensures (let es1 = L.append es [EMinor] in
                    let es2 = L.append es1 [EStart] in
                    let x1 = CP.xc es1 in
                    let x2 = CP.xc es2 in
                    (forall (i: nat). i < Seq.length dv ==> GC.Impl.MarkBoundedPrecondition.root_valid_for_darkening (CP.hof x1) (Seq.index dv i)) /\
                    GC.Spec.SweepInv.no_gray_objects (CP.hof x1) /\ GC.Spec.Fields.well_formed_heap (CP.hof x1) /\
                    Own.pph x1.ph == Ph.Idle /\ FG.spof (scan_of x1) == MP.scan_none /\
                    CP.good sty es2 /\ side3 es2 d b tv n /\
                    CP.hof x2 == MStart.darkened (CP.hof x1) dv /\ x2.ph == T.Marking /\
                    FG.spof (scan_of x2) == MP.scan_none /\ CP.sof x2 == CP.sof x1))
  = let es1 = L.append es [EMinor] in
    let x1 = CP.xc es1 in
    PMk.idle_no_grey sty es1;
    CP.good_inv sty es1;
    let nursery_empty (o: nat) : Lemma (~(M.is_block (Y.ycabs x1.w.cyng) o))
      = FMk.empty_young x1.w.cyng o in
    FStar.Classical.forall_intro nursery_empty;
    CP.components ();
    CR.rinv_cur CP.pc sty W.msize W.ywords es1;
    vw_views x1;
    reveal_opaque (`%GC.Spec.Top.RInv.r_col) (GC.Spec.Top.RInv.r_col #CP.pc);
    GC.Spec.Top.PagesMinor.views x1.w (vw x1);
    let mem (u: U64.t) : Lemma (Seq.mem u dv <==> Seq.mem u (BM.start_ws (BM.cview x1.w)))
      = FMk.start_ws_roots (CP.hof x1) (BM.cview x1.w) u in
    FStar.Classical.forall_intro mem;
    PMk.start_cfg sty es1 dv;
    PD.rem_start sty es1
#pop-options

/// Copy `len` words of `src` into `dst` from `off`.
fn copy_into (src dst: A.array U64.t) (off len: SZ.t) (#ps: perm) (#sv: erased (Seq.seq U64.t))
  (#dv0: erased (Seq.seq U64.t))
  requires A.pts_to src #ps sv ** A.pts_to dst dv0 **
           pure (SZ.v len <= Seq.length sv /\ SZ.v off + SZ.v len <= Seq.length dv0 /\ SZ.fits (SZ.v off + SZ.v len))
  ensures exists* dv. A.pts_to src #ps sv ** A.pts_to dst dv **
          pure (SZ.v len <= Seq.length sv /\ SZ.v off + SZ.v len <= Seq.length dv0 /\
                Seq.length dv == Seq.length dv0 /\
                (forall (j: nat). j < SZ.v off ==> Seq.index dv j == Seq.index dv0 j) /\
                (forall (j: nat). j < SZ.v len ==> Seq.index dv (SZ.v off + j) == Seq.index sv j))
{
  let mut i = 0sz;
  while (SZ.lt !i len)
    invariant exists* vi dv.
      R.pts_to i vi ** A.pts_to src #ps sv ** A.pts_to dst dv **
      pure (SZ.v vi <= SZ.v len /\ SZ.fits (SZ.v off + SZ.v len) /\ SZ.v len <= Seq.length sv /\ SZ.v off + SZ.v len <= Seq.length dv0 /\
            Seq.length dv == Seq.length dv0 /\
            (forall (j: nat). j < SZ.v off ==> Seq.index dv j == Seq.index dv0 j) /\
            (forall (j: nat). j < SZ.v vi ==> Seq.index dv (SZ.v off + j) == Seq.index sv j))
    decreases (SZ.v len - SZ.v !i)
  {
    let vi = !i;
    let w = src.(vi);
    SZ.fits_lte (SZ.v off + SZ.v vi) (SZ.v off + SZ.v len);
    dst.(SZ.add off vi) <- w;
    i := SZ.add vi 1sz
  }
}

/// akhil's root darkening onto the mark stack, from the cache off: the
/// stack ends with the darkened roots, the flag raised if it is full, the
/// position at no object.
#push-options "--z3rlimit 40"
fn darken_start (c: pcs) (da: A.array U64.t) (dlen: SZ.t) (#g: erased SB.heap) (#dav: erased (Seq.seq U64.t))
  requires is_heap c.heap g ** A.pts_to da dav ** mstate c g Ph.Idle MP.scan_none **
           pure (SZ.v dlen == Seq.length dav /\ GC.Spec.Fields.well_formed_heap g /\
                 GC.Spec.SweepInv.no_gray_objects g /\
                 (forall (i: nat). i < Seq.length dav ==> GC.Impl.MarkBoundedPrecondition.root_valid_for_darkening g (Seq.index dav i)))
  ensures is_heap c.heap (MStart.darkened g dav) ** A.pts_to da dav **
          mstate c (MStart.darkened g dav) Ph.Marking MP.scan_none
{
  unfold mstate;
  with st ov cc f r mw. assert (is_gray_stack c.stk st ** R.pts_to c.ovr ov **
    R.pts_to c.mcur cc ** R.pts_to c.mfld f ** R.pts_to c.mrc r ** R.pts_to c.mwr mw);
  MS.mark_cache_not_marking g Ph.Idle st ov (MSI.pos cc f r);
  stack_facts c.stk;
  Seq.lemma_empty st;
  MSl.mark_cache_start g dav (stack_capacity c.stk);
  MB.darken_roots_bounded c.heap c.stk da dlen (stack_capacity c.stk);
  with s2 st2 rs2. assert (is_heap c.heap s2 ** is_gray_stack c.stk st2 ** A.pts_to da rs2);
  let full = is_full c.stk;
  c.ovr := full;
  c.mfld := 1UL;
  c.mwr := 0UL;
  MS.mark_cache_marking s2 st2 full (MSI.pos 0UL 1UL 0UL);
  MSl.darken_roots_heap g Seq.empty Seq.empty dav (stack_capacity c.stk) (Seq.length dav + 1);
  rewrite (is_heap c.heap s2) as (is_heap c.heap (MStart.darkened g dav));
  rewrite (A.pts_to da rs2) as (A.pts_to da dav);
  rewrite (R.pts_to c.mcur cc) as (R.pts_to c.mcur 0UL);
  rewrite (R.pts_to c.mrc r) as (R.pts_to c.mrc 0UL);
  fold (mstate c (MStart.darkened g dav) Ph.Marking MP.scan_none)
}
#pop-options

/// **`EStart`, after a minor collection** (the user's plan, as first-fit's
/// `startg`): `EMinor` as `minor3`, which empties the nursery and the
/// remembered set; then akhil's root darkening of the roots' major words --
/// the rewritten young roots (the first `k0` of the collection's roots) and
/// the caller's major roots `mrv` (any order, repeats allowed: `mr_ok`) --
/// onto the mark stack, and the phase code set to marking.  Idle only.
/// Returns false when an allocation of the collection failed (never on the
/// empty nursery): the model's `OutOfRoom`, and the run has stopped.
#push-options "--z3rlimit 40"
fn start3 (c: pcs) (fa q yr: A.array U64.t) (k0: SZ.t) (mra: A.array U64.t) (km: SZ.t)
  (#p #pm: perm) (#yv #mrv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  requires crep3 c sty es ** A.pts_to fa 'fv ** A.pts_to q 'qv ** A.pts_to yr #p yv ** A.pts_to mra #pm mrv **
           pure (Seq.length 'fv == FA.fwd_array_size /\ Seq.length 'qv == FA.queue_size /\
                 Seq.length yv == SZ.v k0 /\
                 yv == LV.yroots (Y.ycabs (CP.xc es).w.cyng) (CP.xc es).w.croots /\
                 SZ.fits (SZ.v k0 + SZ.v c.tcap) /\ SZ.fits (SZ.v k0 + SZ.v km) /\
                 Seq.length mrv == SZ.v km /\ Own.mr_ok es mrv /\ T.Idle? (CP.xc es).ph)
  returns ok: bool
  ensures (exists* fv' qv'. A.pts_to fa fv' ** A.pts_to q qv') ** A.pts_to yr #p yv ** A.pts_to mra #pm mrv **
          (if ok then crep3 c sty (L.append (L.append es [EMinor]) [EStart]) else stopped3 c sty (L.append es [EMinor])) **
          pure (((CP.xc es).w.cyng == FM0.ms0 ==> ok) /\
                (ok ==> T.Marking? (CP.xc (L.append (L.append es [EMinor]) [EStart])).ph))
{
  let mut okr = false;
  let rv = minor_run3 c fa q yr k0 okr mrv;
  with rs2 okv. assert (V.pts_to rv rs2 ** R.pts_to okr okv);
  let ok = !okr;
  if ok {
    rewrite (if okv then crep3 c sty (L.append es [EMinor]) else stopped3 c sty (L.append es [EMinor]))
         as (crep3 c sty (L.append es [EMinor]));
    let dlen = SZ.add k0 km;
    let dv = V.alloc 0UL dlen;
    V.to_array_pts_to dv;
    let da = V.vec_to_array dv;
    rewrite (A.pts_to (V.vec_to_array dv) (Seq.create (SZ.v dlen) 0UL)) as (A.pts_to da (Seq.create (SZ.v dlen) 0UL));
    V.to_array_pts_to rv;
    copy_into (V.vec_to_array rv) da 0sz k0;
    copy_into mra da k0 km;
    with dav. assert (A.pts_to da dav);
    dark_eq rs2 mrv dav (SZ.v k0);
    unfold crep3;
    with d b tv n. assert (is_minor c.mh d b ** A.pts_to c.tb tv ** R.pts_to c.tn n);
    start_side sty es mrv rs2 dav d b tv (SZ.v n);
    unfold mof;
    rewrite (mstate c (CP.hof (CP.xc (L.append es [EMinor]))) (Own.pph (CP.xc (L.append es [EMinor])).ph)
               (FG.spof (scan_of (CP.xc (L.append es [EMinor])))))
         as (mstate c (CP.hof (CP.xc (L.append es [EMinor]))) Ph.Idle MP.scan_none);
    unfold PT.crep;
    with x cv. assert (is_heap c.heap (CP.hof x) ** R.pts_to c.cr cv);
    rewrite (is_heap c.heap (CP.hof x)) as (is_heap c.heap (CP.hof (CP.xc (L.append es [EMinor]))));
    darken_start c da dlen;
    c.pr := 1uy;
    rewrite (is_heap c.heap (MStart.darkened (CP.hof (CP.xc (L.append es [EMinor]))) dav))
         as (is_heap c.heap (CP.hof (CP.xc (L.append (L.append es [EMinor]) [EStart]))));
    rewrite (pages_st c.t (CP.sof x).ps)
         as (pages_st c.t (CP.sof (CP.xc (L.append (L.append es [EMinor]) [EStart]))).ps);
    rewrite (R.pts_to c.pr 1uy)
         as (R.pts_to c.pr (CP.phase_code (CP.xc (L.append (L.append es [EMinor]) [EStart])).ph));
    fold (PT.crep c.heap c.t c.pr c.cr sty (L.append (L.append es [EMinor]) [EStart]));
    rewrite (mstate c (MStart.darkened (CP.hof (CP.xc (L.append es [EMinor]))) dav) Ph.Marking MP.scan_none)
         as (mstate c (CP.hof (CP.xc (L.append (L.append es [EMinor]) [EStart])))
               (Own.pph (CP.xc (L.append (L.append es [EMinor]) [EStart])).ph)
               (FG.spof (scan_of (CP.xc (L.append (L.append es [EMinor]) [EStart])))));
    fold (mof c (L.append (L.append es [EMinor]) [EStart]));
    fold (crep3 c sty (L.append (L.append es [EMinor]) [EStart]));
    rewrite (A.pts_to da dav) as (A.pts_to (V.vec_to_array dv) dav);
    V.to_vec_pts_to dv;
    V.free dv;
    V.to_vec_pts_to rv;
    V.free rv;
    rewrite (crep3 c sty (L.append (L.append es [EMinor]) [EStart]))
         as (if ok then crep3 c sty (L.append (L.append es [EMinor]) [EStart]) else stopped3 c sty (L.append es [EMinor]));
    ok
  } else {
    V.free rv;
    rewrite (if okv then crep3 c sty (L.append es [EMinor]) else stopped3 c sty (L.append es [EMinor]))
         as (if ok then crep3 c sty (L.append (L.append es [EMinor]) [EStart]) else stopped3 c sty (L.append es [EMinor]));
    ok
  }
}
#pop-options
