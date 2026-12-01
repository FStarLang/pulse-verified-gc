/// ---------------------------------------------------------------------------
/// GC.Impl.CodeEnd - the end theorems, at the code's state
/// ---------------------------------------------------------------------------
///
/// Design doc §18, plan step 3.  Each wrapper of the Pulse code ensures its
/// representation of the run one event longer, from the start
/// (`Pages.Top.init_top`, `Pages.TopMinor.init2`, `FFTop.initf`,
/// `FFGen.initg`).  So whatever sequence of wrapper calls the code makes,
/// its state represents a run `es` of the collector, and at that state the
/// end theorems hold of `es` (`CodeEnd.end_ok`: it is a run, `gc_correct`'s
/// conclusions, T1, T2).  Here, for each representation, including the
/// states in which a minor collection reported a failed promotion and the
/// run ended (`stopped2`, `stoppedg`).
///
/// The wrappers' preconditions that the representation does not give are
/// the trusted part (design doc §18.5, §18.13, §18.14): the program's
/// obligations at each event (`CodeRun.allowed`), the C bridge's roots (the
/// young roots in the model's order, `startg`'s major roots) and the Fill's
/// words.  Nothing of the nursery is asked beyond the run (§18.14).

module GC.Impl.CodeEnd

#lang-pulse

open Pulse.Lib.Pervasives
open GC.Spec.Top.Run

module W = GC.Spec.Top.Word
module CP = GC.Spec.Top.CodePages
module CF = GC.Spec.Top.CodeFF
module CE = GC.Spec.Top.CodeEnd
module PT = GC.Impl.Pages.Top
module TM = GC.Impl.Pages.TopMinor
module PK = GC.Impl.Pages.TopMark
module FT = GC.Impl.FFTop
module FG = GC.Impl.FFGen

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// Pages
/// ---------------------------------------------------------------------------

/// **The pages allocator and sweep** (`GC.Impl.Pages.Top`).
ghost fn pages_end (heap: GC.Impl.Heap.heap_t) (t: GC.Impl.Pages.State.pstate_t)
  (pr: ref FStar.UInt8.t) (cr: ref FStar.UInt64.t) (#sty: erased style) (#es: erased (list event))
  requires PT.crep heap t pr cr sty es
  ensures PT.crep heap t pr cr sty es ** pure (CE.end_ok CP.pc sty W.msize W.ywords es)
{
  unfold PT.crep;
  CE.pages_end sty es;
  fold (PT.crep heap t pr cr sty es)
}

/// **The pages code with its nursery** (`GC.Impl.Pages.TopMinor`).
ghost fn pages_minor_end (c: TM.cstate) (#sty: erased style) (#es: erased (list event))
  requires TM.crep2 c sty es
  ensures TM.crep2 c sty es ** pure (CE.end_ok CP.pc sty W.msize W.ywords es)
{
  unfold TM.crep2;
  CE.pages_end sty es;
  fold (TM.crep2 c sty es)
}

/// **The pages run ended** at a failed promotion.
ghost fn pages_stopped_end (c: TM.cstate) (#sty: erased style) (#es: erased (list event))
  requires TM.stopped2 c sty es
  ensures TM.stopped2 c sty es ** pure (CE.end_ok CP.pc sty W.msize W.ywords es)
{
  unfold TM.stopped2;
  CE.pages_end sty es;
  fold (TM.stopped2 c sty es)
}

/// **The pages code with its mark, barrier and cycles**
/// (`GC.Impl.Pages.TopMark`): allocation, the barrier, the mark, the sweep,
/// the minor collection and the start.
ghost fn pages_mark_end (c: PK.pcs) (#sty: erased style) (#es: erased (list event))
  requires PK.crep3 c sty es
  ensures PK.crep3 c sty es ** pure (CE.end_ok CP.pc sty W.msize W.ywords es)
{
  unfold PK.crep3;
  unfold PT.crep;
  CE.pages_end sty es;
  fold (PT.crep c.PK.heap c.PK.t c.PK.pr c.PK.cr sty es);
  fold (PK.crep3 c sty es)
}

/// **The pages run stopped** at a failed allocation of a minor collection:
/// the model's `OutOfRoom`.
ghost fn pages_mark_stopped_end (c: PK.pcs) (#sty: erased style) (#es: erased (list event))
  requires PK.stopped3 c sty es
  ensures PK.stopped3 c sty es ** pure (CE.end_ok CP.pc sty W.msize W.ywords es)
{
  unfold PK.stopped3;
  CE.pages_end sty es;
  fold (PK.stopped3 c sty es)
}

/// ---------------------------------------------------------------------------
/// First-fit
/// ---------------------------------------------------------------------------

/// **The first-fit allocator and sweep** (`GC.Impl.FFTop`).
ghost fn ff_end (heap: GC.Impl.Heap.heap_t) (fp_ref: ref FStar.UInt64.t)
  (phase: ref GC.Impl.Allocator.phase_state) (#sty: erased style) (#es: erased (list event))
  requires FT.crepf heap fp_ref phase sty es
  ensures FT.crepf heap fp_ref phase sty es ** pure (CE.end_ok CF.fc sty W.msize W.ywords es)
{
  unfold FT.crepf;
  CE.ff_end sty es;
  fold (FT.crepf heap fp_ref phase sty es)
}

/// **The first-fit generational code** (`GC.Impl.FFGen`): allocation, the
/// barrier, the mark, the sweep, the minor collection and the start.
ghost fn ff_gen_end (c: FG.gcs) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es
  ensures FG.crepg c sty es ** pure (CE.end_ok CF.fc sty W.msize W.ywords es)
{
  unfold FG.crepg;
  CE.ff_end sty es;
  fold (FG.crepg c sty es)
}

/// **The first-fit run stopped** at a failed allocation of a minor
/// collection: the run ends with that `EMinor`, the model's `OutOfRoom`.
ghost fn ff_stopped_end (c: FG.gcs) (#sty: erased style) (#es: erased (list event))
  requires FG.stoppedg c sty es
  ensures FG.stoppedg c sty es ** pure (CE.end_ok CF.fc sty W.msize W.ywords es)
{
  unfold FG.stoppedg;
  GC.Spec.Top.FFStop.stopped_end sty es;
  fold (FG.stoppedg c sty es)
}
