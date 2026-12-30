/// ---------------------------------------------------------------------------
/// PacingSteadyStw - Theorem 1 (steady state, stop-the-world), for reading
/// ---------------------------------------------------------------------------
///
/// NOT in the build.  The theorem is PROVED in GC.Spec.Pacing.Steady
/// (`steady_bound`; mark-and-sweep/spec), with the definitions; this file
/// restates it, and says where each hypothesis comes from.  They hold
/// together: GC.Spec.Pacing.Witness is a run that meets those of
/// `steady_bound_local` and reaches the bound, to the word.
/// The derivation is docs/pacing-theorem-draft.md, section 5.4.
///
/// In words.  Live data is `lv` words at every collection, from some cycle
/// on.  Then each collection frees the words allocated since the one before
/// (GC.Spec.Pacing.Balance, `steady_balance`), and from the end of the first
/// such cycle the words in use are at most
///
///     lv * (1 + k * x) + e
///
///     x = o / 100                                  (o = space_overhead)
///     k = (10 + 4x) / (15 + 3x)                    (0.796 at o = 120)
///     e = (D * (1 + x) + 3 * N * (1 + 0.6x)) / (1 + 0.2x)
///
/// N: the nursery, in words.  D: the largest direct allocation, in words,
/// header included.  All sizes count headers.
///
/// The three nurseries of `e` are not assumed.  `trigger_rule` says that
/// since the last test that did not fire, the bridge allocated directly at
/// most a nursery, and ran at most two minor collections that promote.  That
/// each promotes at most a nursery is proved (GC.Spec.Pacing.Nursery), and so
/// is the sum (`quiet_words`).

module PacingSteadyStw

open GC.Spec.Top.Run
open GC.Spec.Pacing.Words
open GC.Spec.Pacing.Balance
open GC.Spec.Pacing.Steady
module L = FStar.List.Tot
module A = GC.Spec.Pacing.Arith

/// w <= k * x * lv + e, times 300 * (500 + o).
let within (o nn d lv w: nat) : prop =
  300 * (500 + o) * w <=
    o * (1000 + 4 * o) * lv + 1500 * d * (100 + o) + 900 * nn * (500 + 3 * o)

/// used <= lv * (1 + k * x) + e.
let used_bound (o nn d lv used: nat) : prop =
  used <= lv \/ (used > lv /\ within o nn d lv (used - lv))

/// `o`: space_overhead; `ny`: the nursery; `s0..j0`: the first steady cycle.
let steady_stw (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d: nat)
  : Lemma
    (requires
      (* PROVED per collector.  First-fit: GC.Spec.Top.FFComps; pages:
         GC.Spec.Top.PagesComps. *)
      components_ok c /\

      (* ASSUMED: a legal run, the program meeting its obligations, as in
         gc_correct. *)
      run_ok c Sequential n ny es /\

      (* ASSUMED, by reading do_full_gc_stw: no minor collection in a cycle. *)
      stw_shape es /\

      (* ASSUMED, on the program: Theorem 1's own hypothesis, and D. *)
      is_cycle es s0 j0 /\ steady c n ny es s0 lv /\ direct_max es s0 d /\

      (* ASSUMED: the bridge follows its pacing rules, read by hand off
         stw_slice, do_minor_gc, verified_allocate and do_full_gc_stw
         (alloc_gen.c, which is not verified). *)
      paced c n ny es s0 o /\

      (* ASSUMED: the first steady cycle frees no more than a steady one.  By
         hand, it holds when live data never fell before s0. *)
      within o ny d lv (freed_words c n ny es s0 j0))
    (ensures
      forall (i: nat). j0 < i /\ i <= L.length es ==>
        used_bound o ny d lv (used_words (at c n ny es i)))
  = steady_bound c n ny es s0 j0 lv o d;
    FStar.Classical.forall_intro (A.used_bound_split o ny d lv)
