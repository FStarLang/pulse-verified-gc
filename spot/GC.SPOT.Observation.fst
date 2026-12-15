/// ---------------------------------------------------------------------------
/// GC.SPOT.Observation - the trace of a concrete run
/// ---------------------------------------------------------------------------
///
/// Non-vacuity of `GC.Gen.Run.Observation`: on the concrete program and run
/// of `GC.SPOT.MutatorRun` (two nursery allocations, a nursery write of the
/// int 1, `3UL`, into field 0 of the second object, and a read of it back),
/// the real trace is the one-element list holding the written int -- the
/// read returns what was written, abstracted to the ideal value
/// `Word 3UL`.  The program records that result in its read; the real trace
/// follows by `observational_equivalence`.

module GC.SPOT.Observation

open FStar.Seq
open FStar.List.Tot
open GC.Gen.Run.Step
open GC.Gen.Run.Observation

module I = GC.Model.Ideal
module MR = GC.SPOT.MutatorRun

/// The program's trace: one read, recording the written int.
let program_trace (_: unit) : Lemma (results MR.ps4 == [I.FValue (I.Word 3UL)]) =
  assert_norm (results MR.ps4 == [I.FValue (I.Word 3UL)])

/// **The real trace of the concrete run** is that one-element list.
let real_trace (_: unit) : Lemma (real_obs (MR.rn4 ()) == [I.FValue (I.Word 3UL)]) =
  MR.wf_ps4 ();
  MR.executes_4 ();
  observational_equivalence (MR.rn4 ()) MR.ps4;
  program_trace ()
