/// ---------------------------------------------------------------------------
/// PacingSteadyStw - Theorem 1 (steady state), stop-the-world: definitions
/// and statement only
/// ---------------------------------------------------------------------------
///
/// NOT in the build, and nothing here is proved: every definition is a `prop`
/// or a number, and `steady_stw` is a proposition, not a lemma.
/// The derivation is docs/pacing-theorem-draft.md, section 5.4.
///
/// In words.  Live data is `lv` words at every collection, from some cycle
/// on.  So the words allocated between two collections are the words that die
/// between them, and each collection frees them.  Then, from the end of the
/// first such cycle, the words in use are at most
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
/// `AG` below is generational/ocaml-integration/verified_gc/alloc_gen.c.

module PacingSteadyStw

open GC.Spec.Top.Heap
open GC.Spec.Top.Rep
open GC.Spec.Top.Iface
open GC.Spec.Top.Run
module L = FStar.List.Tot

/// ---------------------------------------------------------------------------
/// Words, as numbers (Top has only the sets)
/// ---------------------------------------------------------------------------

/// The words of block `o`, header included.
let words_of (h: mheap) (o: nat) : nat = wz_of h o + 1

/// Used words: the blocks in use.
let used_words (#c: comps) (x: config c) : GTot nat =
  sum (mj x).size (fun (o: nat) -> if in_use_c x o then words_of (mj x) o else 0)

/// Live words: the major blocks reachable from the program's roots and from
/// the nursery.
let live_words (#c: comps) (x: config c) : GTot nat =
  sum (mj x).size (fun (o: nat) ->
    if is_block (mj x) o && FStar.IndefiniteDescription.strong_excluded_middle (reachable (wv x) o)
    then words_of (mj x) o else 0)

/// Words that event `i` brings into use (EAlloc, or EMinor's copies).
let new_words (c: comps) (n ny: nat) (es: list event) (i: nat) : GTot nat =
  let x = at c n ny es i in
  let x' = at c n ny es (i + 1) in
  sum (mj x').size (fun (o: nat) ->
    if in_use_c x' o && not (in_use_c x o) then words_of (mj x') o else 0)

/// Words allocated by the events a .. b-1, direct or promoted.
let rec alloc_words (c: comps) (n ny: nat) (es: list event) (a b: nat) : GTot nat (decreases b) =
  if b <= a then 0 else new_words c n ny es (b - 1) + alloc_words c n ny es a (b - 1)

/// Words the cycle s..j frees.
let freed_words_in (c: comps) (n ny: nat) (es: list event) (s j: nat) : GTot nat =
  let x0 = at c n ny es s in
  sum (mj x0).size (fun (o: nat) ->
    if FStar.IndefiniteDescription.strong_excluded_middle (freed_in c n ny es s j o)
    then words_of (mj x0) o else 0)

/// ---------------------------------------------------------------------------
/// The shape of a stop-the-world run
/// ---------------------------------------------------------------------------

/// A cycle runs with nothing in between.  `Sequential` forbids the
/// program's events in a cycle, but not EMinor, which is not one of them.
let stw_shape (es: list event) : prop =
  forall (s j t: nat). is_cycle es s j /\ s < t /\ t < j ==>
    ~(is_mutator_event (ev es t)) /\ ~(ev es t == EMinor)

/// Every cycle that starts also ends in the run.
let cycles_complete (es: list event) : prop =
  forall (s: nat). s < L.length es /\ ev es s == EStart ==> (exists (j: nat). is_cycle es s j)

/// No cycle starts in the events a .. b-1.
let no_start (es: list event) (a b: nat) : prop =
  forall (t: nat). a <= t /\ t < b /\ t < L.length es ==> ~(ev es t == EStart)

/// ---------------------------------------------------------------------------
/// Steady
/// ---------------------------------------------------------------------------

/// Live words stay at `lv`: they are `lv` whenever a collection starts, from
/// the cycle that starts at `s0` on.  Between collections nothing is said.
let steady (c: comps) (n ny: nat) (es: list event) (s0 lv: nat) : prop =
  forall (s: nat). s0 <= s /\ s < L.length es /\ ev es s == EStart ==>
    live_words (at c n ny es s) == lv

/// What `steady` means: the words allocated between two consecutive
/// collections are the words the second one frees.  A CONSEQUENCE, to be
/// proved, not a hypothesis: after the first cycle exactly its `lv` live
/// words are in use, the allocations add `alloc_words`, and the second cycle
/// brings the heap back to `lv`.
let steady_balance (c: comps) (n ny: nat) (es: list event) (s0: nat) : prop =
  forall (s1 j1 s2 j2: nat).
    s0 <= s1 /\ is_cycle es s1 j1 /\ is_cycle es s2 j2 /\ j1 < s2 /\ no_start es (j1 + 1) s2 ==>
    alloc_words c n ny es (j1 + 1) s2 == freed_words_in c n ny es s2 j2

/// ---------------------------------------------------------------------------
/// Paced (stop-the-world)
/// ---------------------------------------------------------------------------

/// The trigger has not fired.  `a` words were allocated since the last
/// collection, which left `lv` words and freed `f`.
///
/// AG stw_slice does not fire when   P < 0.4 * lv / MW + 0.6 * min(U,H) / H.
/// With P >= 1.5 * (a - d) / FM, FM = H*x/(1+x), MW = H/(1+x), H cancels:
///     a - d < (4/15) * x * lv + 0.4 * U * o / (100 + o)
/// and U <= lv + a + f.  This is that, times 375 * (100 + o).
/// `d`: the block whose allocation ran the last collection is in no P.
let not_fired (o d lv f a: nat) : prop =
  375 * (100 + o) * a <= 375 * (100 + o) * d + o * (100 + o) * lv + 150 * o * (lv + a + f)

/// Paced: at every point `i` between a cycle's end and the next start, there
/// was a point `t` where the trigger had not fired, and at most three
/// nurseries of words were allocated since:
///   - direct allocations not yet summed                         (< nn)
///   - the minor collection whose slice fires                    (<= nn)
///   - the collection's own minor collection                     (<= nn)
let paced_stw (c: comps) (n ny: nat) (es: list event) (s0 o nn d: nat) : prop =
  forall (s1 j1 i: nat).
    s0 <= s1 /\ is_cycle es s1 j1 /\ j1 < i /\ i <= L.length es /\ no_start es (j1 + 1) i ==>
    (exists (t: nat). j1 + 1 <= t /\ t <= i /\
       alloc_words c n ny es t i <= 3 * nn /\
       not_fired o d (live_words (at c n ny es s1)) (freed_words_in c n ny es s1 j1)
                 (alloc_words c n ny es (j1 + 1) t))

/// ---------------------------------------------------------------------------
/// The bound
/// ---------------------------------------------------------------------------

/// w <= k * x * lv + e, times 300 * (500 + o):
///     k * x = o * (1000 + 4o) / (300 * (500 + o))
///     e     = (5 * d * (100 + o) + 3 * nn * (500 + 3o)) / (500 + o)
let within (o nn d lv w: nat) : prop =
  300 * (500 + o) * w <=
    o * (1000 + 4 * o) * lv + 1500 * d * (100 + o) + 900 * nn * (500 + 3 * o)

/// used <= lv * (1 + k * x) + e.
let used_bound (o nn d lv used: nat) : prop =
  used <= lv \/ (used > lv /\ within o nn d lv (used - lv))

/// ---------------------------------------------------------------------------
/// The statement
/// ---------------------------------------------------------------------------

let steady_stw (c: comps) : prop =
  forall (n ny: nat) (es: list event) (s0 j0 lv o nn d: nat).
    (* PROVED ELSEWHERE, per collector: the contracts.  First-fit:
       GC.Spec.Top.FFComps; pages: GC.Spec.Top.PagesComps. *)
    components_ok c /\

    (* ASSUMED: a legal run, the program meeting its obligations (trusted, as
       in gc_correct).  With components_ok it gives `conclusions`, PROVED in
       GC.Spec.Top.Correct (gc_correct_ok). *)
    run_ok c Sequential n ny es /\

    (* ASSUMED: nothing runs inside a cycle, and every cycle ends.  By
       reading the code: do_full_gc_stw promotes first, then runs the whole
       cycle (AG:2901).  The bridge is not verified. *)
    stw_shape es /\ cycles_complete es /\

    (* DEFINITION: s0..j0 is the first steady cycle. *)
    is_cycle es s0 j0 /\

    (* ASSUMED, on the program: Theorem 1's own hypothesis. *)
    steady c n ny es s0 lv /\

    (* ASSUMED: space_overhead is positive (the bridge reads 0 as 1,
       AG model_pf). *)
    o >= 1 /\

    (* ASSUMED: the bridge follows its pacing rules.  Derived by hand from
       stw_slice, do_minor_gc, verified_allocate and do_full_gc_stw; the
       bridge is C and not verified.  nn bounds a promotion and the unsummed
       direct words; d bounds a direct block. *)
    paced_stw c n ny es s0 o nn d /\

    (* ASSUMED: the first steady cycle frees no more than a steady one.
       Needed: the trigger counts the last collection's garbage in U.  By
       hand, it holds when live data never fell before s0.  After a fall the
       excess shrinks by 0.4x / (1 + 0.6x) at each cycle instead. *)
    within o nn d lv (freed_words_in c n ny es s0 j0)
    ==>
    (* CONCLUSION: at every point after the first cycle. *)
    (forall (i: nat). j0 < i /\ i <= L.length es ==>
       used_bound o nn d lv (used_words (at c n ny es i)))
