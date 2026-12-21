module GC.Gen.Run.Invariant

open GC.Gen.Run.Step
open GC.Gen.Run.History
open GC.Gen.Run.Invariant.Defs

/// The per-step lemmas are proved in `GC.Gen.Run.Invariant.*`; the general
/// step lemma, the induction over a run, and the run forms of losslessness
/// are proved from them.

let initial_run_invariant _ = GC.Gen.Run.Invariant.Initial.initial_run_invariant ()

/// A nursery allocation: `GC.Gen.Run.Invariant.Write`; a major one:
/// `GC.Gen.Run.Invariant.MajorAlloc`.
let alloc_keeps_run_invariant r h site tag size init b r' =
  match site with
  | InNursery -> GC.Gen.Run.Invariant.Write.nursery_alloc_keeps r h tag size init b r'
  | InMajor -> GC.Gen.Run.Invariant.MajorAlloc.major_alloc_keeps r h tag size init b r'

/// A write (the barrier, a raw no-scan store, a nursery store):
/// `GC.Gen.Run.Invariant.Write`.
let write_keeps_run_invariant r h b i v r' =
  GC.Gen.Run.Invariant.Write.write_keeps r h b i v r'

let minor_keeps_run_invariant r h roots r' = GC.Gen.Run.Invariant.Minor.minor_keeps r h roots r'

let start_keeps_run_invariant r h roots r' = GC.Gen.Run.Invariant.Collector.start_keeps r h roots r'

let slice_keeps_run_invariant r h budget r' =
  match r.phase, r'.phase with
  | GC.Spec.Phase.Idle, _ -> GC.Gen.Run.Invariant.Collector.slice_keeps_idle r h budget r'
  | GC.Spec.Phase.Marking, GC.Spec.Phase.Marking -> GC.Gen.Run.Invariant.Collector.slice_keeps_marking r h budget r'
  | GC.Spec.Phase.Marking, GC.Spec.Phase.Sweeping _ -> GC.Gen.Run.Invariant.Collector.slice_keeps_handover r h budget r'
  | GC.Spec.Phase.Sweeping _, _ -> GC.Gen.Run.Invariant.SweepSlice.slice_keeps_sweeping r h budget r'
  | GC.Spec.Phase.Marking, GC.Spec.Phase.Idle -> ()  // a mark slice never ends idle

let step_keeps_run_invariant r h e r' =
  match e with
  | Alloc site tag size init b -> alloc_keeps_run_invariant r h site tag size init b r'
  | Write b i v -> write_keeps_run_invariant r h b i v r'
  | Read _ _ _ | SetRoots _ -> ()
  | Minor roots -> minor_keeps_run_invariant r h roots r'
  | StartCycle roots -> start_keeps_run_invariant r h roots r'
  | Slice budget -> slice_keeps_run_invariant r h budget r'

#push-options "--fuel 1 --ifuel 1"
let along_step (h0: cycle_history) (#r0: real_state) (#es: list event) (#r1: real_state) (rn: run r0 es r1)
  : Lemma (match rn with
           | Done _ -> True
           | Step #_ #_ #r1' rn' e r2 _ ->
               history_along h0 rn == update_history (history_along h0 rn') r1' e r2 /\
               (stores_in_kept_along h0 rn <==>
                stores_in_kept_along h0 rn' /\ stores_in_kept r1' (history_along h0 rn') e))
  = ()
#pop-options

let rec run_invariant_along h0 #r0 #es #r1 rn =
  along_step h0 rn;
  match rn with
  | Done _ -> ()
  | Step #_ #_ #r1' rn' e r2 _ ->
      run_invariant_along h0 rn';
      step_keeps_run_invariant r1' (history_along h0 rn') e r2

let alloc_phase_major_alloc_step r tag size init =
  GC.Gen.Run.Invariant.Allocator.alloc_phase_step r tag size init

let idle_lossless r h = GC.Gen.Run.Invariant.Collector.idle_lossless_with r h

let idle_survives r h = GC.Gen.Run.Invariant.Collector.idle_survives r h

let cycle_lossless #es #r rn =
  initial_run_invariant ();
  run_invariant_along (initial_history ()) rn;
  idle_lossless r (history_of_run rn)

let cycle_survives #es #r rn =
  initial_run_invariant ();
  run_invariant_along (initial_history ()) rn;
  idle_survives r (history_of_run rn)
