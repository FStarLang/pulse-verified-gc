/// ---------------------------------------------------------------------------
/// GC.Spec.Top.CodeEnd - the end theorems at the code's runs
/// ---------------------------------------------------------------------------
///
/// Design doc §18, plan step 3.  The Pulse wrappers keep, as ghost state, the
/// events they have performed (`es`), and their representation says `es` is
/// a run of the collector (`CodePages.good`, `CodeFF.good`: `run_ok` of the
/// pages collector `pc`, of the first-fit collector `fc`, at the heap's and
/// the nursery's sizes).  So the three end theorems, proved for every run of
/// any components meeting the contracts, hold of the code's runs:
///   - `gc_correct` (`Correct.gc_correct_ok`): the run's conclusions, (0)-(6);
///   - T1 (`T1.t1_form`): the collector is invisible to the program, and each
///     cycle has a stop-the-world replay;
///   - T2 (`T2.t2_ok`): each cycle frees what a stop-the-world collection at
///     its start frees.
/// `end_ok` is the three at one run; `pages_end` and `ff_end` give it for
/// the code's runs (the components' contracts: `PagesComps`, `FFComps`).
///
/// What the theorems rest on that is not proved (design doc §18.5, §18.13):
/// the wrappers' preconditions that the representation does not give, which
/// the caller (the C bridge, the program) supplies.  The first-fit
/// nursery's two conditions are named here (`ff_nursery_trusted`), as the
/// first-fit minor and start wrappers ask them.

module GC.Spec.Top.CodeEnd

open GC.Spec.Top.Heap
open GC.Spec.Top.Iface
open GC.Spec.Top.Run
open GC.Spec.Top.Transp
open GC.Spec.Top.Stw
module L = FStar.List.Tot
module W = GC.Spec.Top.Word
module CP = GC.Spec.Top.CodePages
module CF = GC.Spec.Top.CodeFF
module GMH = GC.Gen.MinorHeap

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The statement
/// ---------------------------------------------------------------------------

/// **The end theorems at one run** `es` of `c`, in the style `sty`, at the
/// sizes `n`, `ny`: it is a run; `gc_correct`'s conclusions; T1 (when no
/// allocation failed, a reference program it is transparent to, and for
/// each cycle a stop-the-world replay); T2 (for each cycle, a stop-the-world
/// run freeing the same).
let end_ok (c: comps) (sty: style) (n ny: nat) (es: list event) : prop =
  run_ok c sty n ny es /\
  conclusions c n ny es /\
  (no_fail c n ny es ==>
     (exists (prog: list revent) (io: nat -> renaming).
        transparent c n ny es prog io /\
        (names_reachable prog ==>
           (forall (s j: nat). is_cycle es s j ==> stw_replay c sty n ny es s prog)))) /\
  (forall (s j: nat). is_cycle es s j ==>
     (exists (es': list event). stw_run es s es' /\ run_ok c sty n ny es' /\ stw_equiv c n ny es s j es'))

/// For any components meeting the contracts, at every run.
let end_of_run (c: comps) (sty: style) (n ny: nat) (es: list event)
  : Lemma (requires components_ok c /\ run_ok c sty n ny es) (ensures end_ok c sty n ny es)
  = GC.Spec.Top.Correct.gc_correct_ok c sty;
    assert (conclusions c n ny es);
    GC.Spec.Top.T1.t1_form c sty;
    GC.Spec.Top.T2.t2_ok c sty;
    assert (t2 c sty)

/// ---------------------------------------------------------------------------
/// The code's runs
/// ---------------------------------------------------------------------------

/// **Pages**: every run the pages wrappers keep (`GC.Impl.Pages.Top`,
/// `GC.Impl.Pages.TopMinor`).
let pages_end (sty: style) (es: list event)
  : Lemma (requires CP.good sty es) (ensures end_ok CP.pc sty W.msize W.ywords es)
  = CP.components ();
    end_of_run CP.pc sty W.msize W.ywords es

/// **First-fit**: every run the first-fit wrappers keep (`GC.Impl.FFTop`,
/// `GC.Impl.FFGen`).
let ff_end (sty: style) (es: list event)
  : Lemma (requires CF.good sty es) (ensures end_ok CF.fc sty W.msize W.ywords es)
  = CF.components ();
    end_of_run CF.fc sty W.msize W.ywords es

/// ---------------------------------------------------------------------------
/// The trusted nursery conditions
/// ---------------------------------------------------------------------------

/// **Trusted** (design doc §18.5): akhil's conditions on every word of the
/// nursery, which the first-fit minor and start wrappers
/// (`GC.Impl.FFGen.minorg`, `startg`) ask of the caller; the model's runs do
/// not give them (a field may hold an integer reading as a header).
let ff_nursery_trusted (ms: GMH.minor_state) : prop =
  GMH.minor_guards_complete ms /\ GMH.minor_infix_wf ms
