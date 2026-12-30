/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.Steady - Theorem 1 (steady state, stop-the-world), on runs
/// ---------------------------------------------------------------------------
///
/// `steady_bound`: from the end of the first steady cycle, at every point of
/// the run, inside a later cycle included,
///
///     used <= lv * (1 + k*x) + e          (`used_bound`, GC.Spec.Pacing.Arith)
///
/// with the nursery `ny` and the largest direct allocation `d` in `e`.  The
/// words the cycles free form a sequence to which `Arith.steady_cycles`
/// applies: `steady_balance` makes each what was allocated before the cycle,
/// and the trigger rule bounds that.
///
/// The pacing is a HYPOTHESIS (`trigger_rule`, `room_rule`): the rules of the
/// bridge, generational/ocaml-integration/verified_gc/alloc_gen.c, which is C
/// and is not verified.  They were read off the code by hand.

module GC.Spec.Pacing.Steady

open GC.Spec.Top.Heap
open GC.Spec.Top.Rep
open GC.Spec.Top.Iface
open GC.Spec.Top.Run
open GC.Spec.Pacing.Sum
open GC.Spec.Pacing.Words
open GC.Spec.Pacing.Balance
module L = FStar.List.Tot
module ML = FStar.Math.Lemmas
module A = GC.Spec.Pacing.Arith
module N = GC.Spec.Pacing.Nursery

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// Pacing (hypotheses)
/// ---------------------------------------------------------------------------

/// Words allocated directly by the events a .. b-1.
let rec direct_words (c: comps) (n ny: nat) (es: list event) (a b: nat) : GTot nat (decreases b) =
  if b <= a then 0
  else (if b - 1 < L.length es && EAlloc? (ev es (b - 1)) then alloc_at c n ny es (b - 1) else 0) +
       direct_words c n ny es a (b - 1)

/// Minor collections among the events a .. b-1 that promote something.
let rec promotions (c: comps) (n ny: nat) (es: list event) (a b: nat) : GTot nat (decreases b) =
  if b <= a then 0
  else (if b - 1 < L.length es && EMinor? (ev es (b - 1)) && alloc_at c n ny es (b - 1) > 0 then 1 else 0) +
       promotions c n ny es a (b - 1)

/// The words of a direct allocation made right after the cycle that ends at
/// `j`.  If that allocation ran the collection, its words are in no P.
let runner (c: comps) (n ny: nat) (es: list event) (j: nat) : GTot nat =
  if j + 1 < L.length es && EAlloc? (ev es (j + 1)) then alloc_at c n ny es (j + 1) else 0

/// At point `i`, with no collection since the cycle `s1..j1`, `t` is a point
/// where the trigger had not fired (stw_slice; `A.not_fired`, with U at most
/// live + allocated + freed).  Since `t` the bridge has
///   - allocated directly less than a nursery: at a nursery it tests again
///     (verified_allocate);
///   - promoted at most twice: the minor collection whose test fires
///     (do_minor_gc), and the collection's own (do_full_gc_stw).  Pages mode
///     runs a second one there, on the empty nursery: it promotes nothing.
let quiet_since (c: comps) (n ny: nat) (es: list event) (o s1 j1 i t: nat) : prop =
  let lv = live_words (at c n ny es s1) in
  let f = freed_words c n ny es s1 j1 in
  let a = alloc_words c n ny es (j1 + 1) t in
  j1 + 1 <= t /\ t <= i /\
  A.not_fired o (runner c n ny es j1) lv (lv + a + f) a /\
  direct_words c n ny es t i <= ny /\ promotions c n ny es t i <= 2

/// **The trigger rule**, from the cycle that starts at `s0` on.  It speaks of
/// every point with no collection since the last, not only of the points
/// where the next one starts, so that it says something after the run's last
/// cycle.  A collection may always come earlier.
let trigger_rule (c: comps) (n ny: nat) (es: list event) (s0 o: nat) : prop =
  forall (s1 j1 i: nat).
    s0 <= s1 /\ is_cycle es s1 j1 /\ j1 < i /\ i <= L.length es /\ no_start es (j1 + 1) i ==>
    (exists (t: nat). quiet_since c n ny es o s1 j1 i t)

/// The minor collection at `t` is a collection's own: only minor collections
/// between it and the next start (or the end of the run).
let own_minor (es: list event) (t: nat) : prop =
  exists (s: nat). t < s /\ s <= L.length es /\ (s < L.length es ==> ev es s == EStart) /\
    (forall (u: nat). t <= u /\ u < s ==> ev es u == EMinor)

/// **The room rule** (do_minor_gc, verified_allocate): a minor collection
/// runs only if two promotions fit, this one and a whole nursery; a direct
/// allocation only if its block and one nursery fit.  Not checked again right
/// after a collection.  It only makes collections come earlier: no proof here
/// uses it.
let room_rule (c: comps) (n ny: nat) (es: list event) (s0: nat) : prop =
  forall (s1 j1 t: nat).
    s0 <= s1 /\ is_cycle es s1 j1 /\ j1 < t /\ t < L.length es /\ no_start es (j1 + 1) t ==>
    (let used = live_words (at c n ny es s1) + alloc_words c n ny es (j1 + 1) t in
     match ev es t with
     | EMinor -> own_minor es t \/ used + young_words (wv (at c n ny es t)).yng + ny <= n
     | EAlloc sz _ _ -> t == j1 + 1 \/ used + (sz + 1) + ny <= n
     | _ -> True)

/// **Paced**: both rules.
let paced (c: comps) (n ny: nat) (es: list event) (s0 o: nat) : prop =
  trigger_rule c n ny es s0 o /\ room_rule c n ny es s0

/// The program's direct allocations, headers included, are at most `d`.
let direct_max (es: list event) (s0 d: nat) : prop =
  forall (i: nat). s0 <= i /\ i < L.length es /\ EAlloc? (ev es i) ==> EAlloc?.sz (ev es i) + 1 <= d

/// ---------------------------------------------------------------------------
/// The words allocated since a point: at most three nurseries
/// ---------------------------------------------------------------------------

let alloc_split1 (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es /\ Idle? (at c n ny es i).ph)
          (ensures alloc_at c n ny es i <=
                     (if EAlloc? (ev es i) then alloc_at c n ny es i else 0) +
                     (if EMinor? (ev es i) && alloc_at c n ny es i > 0 then ny else 0))
  = stw_facts c n ny es;
    match ev es i with
    | EAlloc _ _ _ -> ()
    | EMinor -> N.minor_alloc c Sequential n ny es i
    | _ -> other_alloc c n ny es i

/// Allocated words are direct words and at most a nursery per promotion.
let rec alloc_split (c: comps) (n ny: nat) (es: list event) (a t i: nat)
  : Lemma (requires stw_pre c n ny es /\ a <= t /\ t <= i /\ i <= L.length es /\
                    Idle? (at c n ny es a).ph /\ no_start es a i)
          (ensures alloc_words c n ny es t i <=
                     direct_words c n ny es t i + promotions c n ny es t i * ny)
          (decreases i)
  = if t < i then begin
      alloc_split c n ny es a t (i - 1);
      between c n ny es a (i - 1);
      alloc_split1 c n ny es (i - 1);
      ML.distributivity_add_left (promotions c n ny es t (i - 1)) 1 ny
    end

let rec alloc_append (c: comps) (n ny: nat) (es: list event) (a t i: nat)
  : Lemma (requires a <= t /\ t <= i)
          (ensures alloc_words c n ny es a i ==
                     alloc_words c n ny es a t + alloc_words c n ny es t i)
          (decreases i)
  = if t < i then alloc_append c n ny es a t (i - 1)

/// ---------------------------------------------------------------------------
/// From the trigger rule to `Arith.paced_cycle`
/// ---------------------------------------------------------------------------

let not_fired_mono (o d d' lv u a: nat)
  : Lemma (requires A.not_fired o d lv u a /\ d <= d') (ensures A.not_fired o d' lv u a)
  = ML.lemma_mult_le_left (375 * (100 + o)) d d'

let paced_intro (o nn d lv f a m: nat)
  : Lemma (requires m <= 3 * nn /\ A.not_fired o d lv (lv + a + f) a)
          (ensures A.paced_cycle o nn d lv f (a + m))
  = introduce exists (a' m' u: nat).
        a + m == a' + m' /\ m' <= 3 * nn /\ u <= lv + a' + f /\ A.not_fired o d lv u a'
    with a m (lv + a + f)
    and ()

let runner_le (c: comps) (n ny: nat) (es: list event) (s0 d s1 j1: nat)
  : Lemma (requires stw_pre c n ny es /\ direct_max es s0 d /\ s0 <= s1 /\ is_cycle es s1 j1)
          (ensures runner c n ny es j1 <= d)
  = if j1 + 1 < L.length es && EAlloc? (ev es (j1 + 1)) then direct_alloc c n ny es (j1 + 1)

/// Since the last test that did not fire: at most three nurseries.
let quiet_words (c: comps) (n ny: nat) (es: list event) (a t i: nat)
  : Lemma (requires stw_pre c n ny es /\ a <= t /\ t <= i /\ i <= L.length es /\
                    Idle? (at c n ny es a).ph /\ no_start es a i /\
                    direct_words c n ny es t i <= ny /\ promotions c n ny es t i <= 2)
          (ensures alloc_words c n ny es t i <= 3 * ny)
  = alloc_split c n ny es a t i;
    ML.lemma_mult_le_right ny (promotions c n ny es t i) 2

let quiet_paced (c: comps) (n ny: nat) (es: list event) (o d s1 j1 i t: nat)
  : Lemma (requires stw_pre c n ny es /\ quiet_since c n ny es o s1 j1 i t /\ i <= L.length es /\
                    Idle? (at c n ny es (j1 + 1)).ph /\ no_start es (j1 + 1) i /\
                    runner c n ny es j1 <= d)
          (ensures A.paced_cycle o ny d (live_words (at c n ny es s1)) (freed_words c n ny es s1 j1)
                                 (alloc_words c n ny es (j1 + 1) i))
  = let lv = live_words (at c n ny es s1) in
    let f = freed_words c n ny es s1 j1 in
    let a = alloc_words c n ny es (j1 + 1) t in
    alloc_append c n ny es (j1 + 1) t i;
    quiet_words c n ny es (j1 + 1) t i;
    not_fired_mono o (runner c n ny es j1) d lv (lv + a + f) a;
    paced_intro o ny d lv f a (alloc_words c n ny es t i)

/// **The words allocated since a steady cycle are one paced cycle.**
let since_paced (c: comps) (n ny: nat) (es: list event) (s0 lv o d s1 j1 i: nat)
  : Lemma (requires stw_pre c n ny es /\ steady c n ny es s0 lv /\ trigger_rule c n ny es s0 o /\
                    direct_max es s0 d /\ s0 <= s1 /\ is_cycle es s1 j1 /\ j1 < i /\ i <= L.length es /\
                    no_start es (j1 + 1) i)
          (ensures A.paced_cycle o ny d lv (freed_words c n ny es s1 j1)
                                 (alloc_words c n ny es (j1 + 1) i))
  = cycle_facts es s1 j1;
    cycle_used c n ny es s1 j1;
    runner_le c n ny es s0 d s1 j1;
    eliminate exists (t: nat). quiet_since c n ny es o s1 j1 i t
    with quiet_paced c n ny es o d s1 j1 i t

/// ---------------------------------------------------------------------------
/// The sequence of freed words
/// ---------------------------------------------------------------------------

/// `w` is the last of a sequence `Arith.steady_cycles` speaks of.
let reached_by (o nn d lv: nat) (freed: nat -> nat) (k w: nat) : prop =
  A.within o nn d lv (freed 0) /\ A.paced_cycles o nn d lv freed k /\ freed k == w

let reached (o nn d lv w: nat) : prop =
  exists (freed: nat -> nat) (k: nat). reached_by o nn d lv freed k w

let reached_first (o nn d lv w: nat)
  : Lemma (requires A.within o nn d lv w) (ensures reached o nn d lv w)
  = let freed (_: nat) : nat = w in
    assert (reached_by o nn d lv freed 0 w)

/// `freed` up to `k`, then `w`.
let snoc (freed: nat -> nat) (k w i: nat) : nat = if i <= k then freed i else w

let reached_next (o nn d lv f w: nat)
  : Lemma (requires reached o nn d lv f /\ A.paced_cycle o nn d lv f w) (ensures reached o nn d lv w)
  = eliminate exists (freed: nat -> nat) (k: nat). reached_by o nn d lv freed k f
    with begin
      let freed' = snoc freed k w in
      let aux (i: nat)
        : Lemma (requires i < k + 1) (ensures A.paced_cycle o nn d lv (freed' i) (freed' (i + 1)))
        = if i < k then assert (A.paced_cycle o nn d lv (freed i) (freed (i + 1))) in
      FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
      assert (reached_by o nn d lv freed' (k + 1) w)
    end

/// **`Arith.steady_cycles`**, at the last of the sequence.
let reached_bound (o nn d lv w: nat)
  : Lemma (requires reached o nn d lv w)
          (ensures A.within o nn d lv w /\ A.used_bound o nn d lv (lv + w))
  = eliminate exists (freed: nat -> nat) (k: nat). reached_by o nn d lv freed k w
    with A.steady_cycles o nn d lv freed k

/// ---------------------------------------------------------------------------
/// Along the run
/// ---------------------------------------------------------------------------

/// The hypotheses of the theorem (sealed).
[@@"opaque_to_smt"]
let hyps (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d: nat) : prop =
  stw_pre c n ny es /\ is_cycle es s0 j0 /\ steady c n ny es s0 lv /\
  trigger_rule c n ny es s0 o /\ direct_max es s0 d /\
  A.within o ny d lv (freed_words c n ny es s0 j0)

/// `s1..j1` is a steady cycle whose freed words the sequence reaches, and no
/// cycle starts between it and `i`.
let after (c: comps) (n ny: nat) (es: list event) (s0 lv o d s1 j1 i: nat) : prop =
  s0 <= s1 /\ is_cycle es s1 j1 /\ j1 < i /\ no_start es (j1 + 1) i /\
  reached o ny d lv (freed_words c n ny es s1 j1)

/// The cycle that starts at `s`, after such a cycle, has not ended before `i`.
let within_cyc (c: comps) (n ny: nat) (es: list event) (s0 lv o d s1 j1 s i: nat) : prop =
  after c n ny es s0 lv o d s1 j1 s /\ s < i /\ s < L.length es /\ ev es s == EStart /\
  no_start es (s + 1) i /\ no_end es (s + 1) i

/// Point `i` is after a steady cycle, or inside the next one.
let idle_pt (c: comps) (n ny: nat) (es: list event) (s0 lv o d i: nat) : prop =
  exists (s1 j1: nat). after c n ny es s0 lv o d s1 j1 i
let cyc_pt (c: comps) (n ny: nat) (es: list event) (s0 lv o d i: nat) : prop =
  exists (s1 j1 s: nat). within_cyc c n ny es s0 lv o d s1 j1 s i
let placed (c: comps) (n ny: nat) (es: list event) (s0 lv o d i: nat) : prop =
  idle_pt c n ny es s0 lv o d i \/ cyc_pt c n ny es s0 lv o d i

/// After a cycle: the words allocated since are the sequence's next.
let after_next (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d s1 j1 i: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d /\ after c n ny es s0 lv o d s1 j1 i /\ i <= L.length es)
          (ensures reached o ny d lv (alloc_words c n ny es (j1 + 1) i) /\
                   used_words (at c n ny es i) == lv + alloc_words c n ny es (j1 + 1) i /\
                   Idle? (at c n ny es i).ph)
  = reveal_opaque (`%hyps) hyps;
    since_paced c n ny es s0 lv o d s1 j1 i;
    reached_next o ny d lv (freed_words c n ny es s1 j1) (alloc_words c n ny es (j1 + 1) i);
    steady_since c n ny es s0 lv s1 j1 i

/// A cycle that ends is the next one: `steady_balance`.
let cycle_next (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d s1 j1 s i: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d /\ after c n ny es s0 lv o d s1 j1 s /\ is_cycle es s i)
          (ensures after c n ny es s0 lv o d s i (i + 1))
  = cycle_facts es s i;
    after_next c n ny es s0 j0 lv o d s1 j1 s;
    reveal_opaque (`%hyps) hyps;
    steady_balance c n ny es s0 lv s1 j1 s i

let is_cycle_intro (es: list event) (s i: nat)
  : Lemma (requires s < i /\ i < L.length es /\ ev es s == EStart /\ ev es i == EEnd /\
                    no_start es (s + 1) i /\ no_end es (s + 1) i)
          (ensures is_cycle es s i)
  = ()

let idle_next (c: comps) (n ny: nat) (es: list event) (s0 lv o d s1 j1 i: nat)
  : Lemma (requires after c n ny es s0 lv o d s1 j1 i /\ i < L.length es)
          (ensures placed c n ny es s0 lv o d (i + 1))
  = if holds (ev es i == EStart) then assert (within_cyc c n ny es s0 lv o d s1 j1 i (i + 1))
    else assert (after c n ny es s0 lv o d s1 j1 (i + 1))

/// One more event, neither a start nor an end.
let range_next (es: list event) (a i: nat)
  : Lemma (requires i < L.length es /\ no_start es a i /\ no_end es a i /\
                    ~(ev es i == EStart) /\ ~(ev es i == EEnd))
          (ensures no_start es a (i + 1) /\ no_end es a (i + 1))
  = ()

let cyc_event (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d s i: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d /\ s < i /\ i < L.length es /\ ev es s == EStart /\
                    no_end es (s + 1) i)
          (ensures ~(ev es i == EStart))
  = reveal_opaque (`%hyps) hyps;
    inside c n ny es s i;
    inside_event c n ny es s i

let cyc_next (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d s1 j1 s i: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d /\ within_cyc c n ny es s0 lv o d s1 j1 s i /\
                    i < L.length es)
          (ensures placed c n ny es s0 lv o d (i + 1))
  = if holds (ev es i == EEnd) then begin
      is_cycle_intro es s i;
      cycle_next c n ny es s0 j0 lv o d s1 j1 s i
    end else begin
      cyc_event c n ny es s0 j0 lv o d s i;
      range_next es (s + 1) i;
      assert (within_cyc c n ny es s0 lv o d s1 j1 s (i + 1))
    end

let placed_step (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d i: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d /\ i < L.length es /\ placed c n ny es s0 lv o d i)
          (ensures placed c n ny es s0 lv o d (i + 1))
  = if holds (idle_pt c n ny es s0 lv o d i) then
      eliminate exists (s1 j1: nat). after c n ny es s0 lv o d s1 j1 i
      with idle_next c n ny es s0 lv o d s1 j1 i
    else
      eliminate exists (s1 j1 s: nat). within_cyc c n ny es s0 lv o d s1 j1 s i
      with cyc_next c n ny es s0 j0 lv o d s1 j1 s i

let placed_first (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d) (ensures placed c n ny es s0 lv o d (j0 + 1))
  = reveal_opaque (`%hyps) hyps;
    reached_first o ny d lv (freed_words c n ny es s0 j0);
    assert (after c n ny es s0 lv o d s0 j0 (j0 + 1))

let rec placed_at (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d i: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d /\ j0 < i /\ i <= L.length es)
          (ensures placed c n ny es s0 lv o d i) (decreases i)
  = if i = j0 + 1 then placed_first c n ny es s0 j0 lv o d
    else begin
      placed_at c n ny es s0 j0 lv o d (i - 1);
      placed_step c n ny es s0 j0 lv o d (i - 1)
    end

let used_bound_mono (o nn d lv u u': nat)
  : Lemma (requires A.used_bound o nn d lv u /\ u' <= u) (ensures A.used_bound o nn d lv u')
  = ML.lemma_mult_le_left (300 * (500 + o)) u' u

let after_bound (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d s1 j1 i: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d /\ after c n ny es s0 lv o d s1 j1 i /\ i <= L.length es)
          (ensures A.used_bound o ny d lv (used_words (at c n ny es i)))
  = after_next c n ny es s0 j0 lv o d s1 j1 i;
    reached_bound o ny d lv (alloc_words c n ny es (j1 + 1) i)

let within_bound (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d s1 j1 s i: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d /\ within_cyc c n ny es s0 lv o d s1 j1 s i /\
                    i <= L.length es)
          (ensures A.used_bound o ny d lv (used_words (at c n ny es i)))
  = after_bound c n ny es s0 j0 lv o d s1 j1 s;
    reveal_opaque (`%hyps) hyps;
    inside_used c n ny es s i;
    used_bound_mono o ny d lv (used_words (at c n ny es s)) (used_words (at c n ny es i))

/// Every point after the first steady cycle.
let bound_at (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d i: nat)
  : Lemma (requires hyps c n ny es s0 j0 lv o d /\ j0 < i /\ i <= L.length es)
          (ensures A.used_bound o ny d lv (used_words (at c n ny es i)))
  = placed_at c n ny es s0 j0 lv o d i;
    if holds (idle_pt c n ny es s0 lv o d i) then
      eliminate exists (s1 j1: nat). after c n ny es s0 lv o d s1 j1 i
      with after_bound c n ny es s0 j0 lv o d s1 j1 i
    else
      eliminate exists (s1 j1 s: nat). within_cyc c n ny es s0 lv o d s1 j1 s i
      with within_bound c n ny es s0 j0 lv o d s1 j1 s i

/// ---------------------------------------------------------------------------
/// The theorem
/// ---------------------------------------------------------------------------

/// The bound at every point after event `j0`.
let bounded_after (c: comps) (n ny: nat) (es: list event) (j0 lv o d: nat) : prop =
  forall (i: nat). j0 < i /\ i <= L.length es ==>
    A.used_bound o ny d lv (used_words (at c n ny es i))

/// **Theorem 1**, with the contracts only at the steps taken: what a concrete
/// run can discharge, as in `gc_correct_local`.
let steady_bound_local (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d: nat)
  : Lemma (requires
             (* the collector: proved per collector, or checked on a run *)
             faithful c.r /\ run_hyps c n ny es /\
             (* the run: allowed, and stop-the-world *)
             run_ok c Sequential n ny es /\ stw_shape es /\
             (* the program: steady from the cycle s0..j0 on, direct
                allocations of at most d words *)
             is_cycle es s0 j0 /\ steady c n ny es s0 lv /\ direct_max es s0 d /\
             (* the bridge *)
             trigger_rule c n ny es s0 o /\
             (* the first steady cycle frees at most k*x*lv + e *)
             A.within o ny d lv (freed_words c n ny es s0 j0))
          (ensures bounded_after c n ny es j0 lv o d)
  = stw_pre_local c n ny es;
    reveal_opaque (`%hyps) hyps;
    FStar.Classical.forall_intro
      (FStar.Classical.move_requires (bound_at c n ny es s0 j0 lv o d))

/// **Theorem 1**, for components that meet their contracts, and `paced`.
let steady_bound (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d: nat)
  : Lemma (requires components_ok c /\ run_ok c Sequential n ny es /\ stw_shape es /\
                    is_cycle es s0 j0 /\ steady c n ny es s0 lv /\ direct_max es s0 d /\
                    paced c n ny es s0 o /\
                    A.within o ny d lv (freed_words c n ny es s0 j0))
          (ensures bounded_after c n ny es j0 lv o d)
  = GC.Spec.Top.RunFacts.run_hyps_of_ok c n ny es;
    steady_bound_local c n ny es s0 j0 lv o d
