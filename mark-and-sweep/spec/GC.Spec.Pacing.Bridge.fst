/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.Bridge - a bridge that calls the trigger's four functions
/// in order, and obeys them, satisfies `trigger_rule`
/// ---------------------------------------------------------------------------
///
/// docs/pacing-trigger-design.md, section 3.  `bridge_at` folds the
/// transitions of GC.Spec.Pacing.Trigger over a stop-the-world run;
/// `calls_ok` says the calls were made in order and obeyed.
///
///   bridge_trigger      `calls_ok` gives `trigger_rule` from `s0` on, if the
///                       calls from `s0` on read the same `o`
///   bridge_bound        so Theorem 1 (`steady_bound_local`) holds with
///                       `calls_ok` in place of `trigger_rule`
///   direct_exact        a direct allocation that succeeds brings in exactly
///                       its block, `sz + 1` words
///
/// Hypotheses that are not proved here:
///   calls_made          the C calls the four functions at the right places,
///                       with the right word counts, and obeys their answers
///   marks_live          the mark counter, when a cycle ends, is at most the
///                       words live at its start.  `counter_live` derives it
///                       from `mark_counter`, which states what the mark's
///                       code has to provide (section 5.3).

module GC.Spec.Pacing.Bridge

open GC.Spec.Top.Heap
open GC.Spec.Top.Rep
open GC.Spec.Top.Iface
open GC.Spec.Top.Run
open GC.Spec.Pacing.Sum
open GC.Spec.Pacing.Words
open GC.Spec.Pacing.Balance
open GC.Spec.Pacing.Steady
module L = FStar.List.Tot
module C = FStar.Classical
module ML = FStar.Math.Lemmas
module A = GC.Spec.Pacing.Arith
module T = GC.Spec.Pacing.Trigger
module N = GC.Spec.Pacing.Nursery
module P = GC.Spec.Top.Point
module Cy = GC.Spec.Top.Cycle
module RI = GC.Spec.Top.RInv

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The bridge's calls along a run
/// ---------------------------------------------------------------------------

/// What the list of events does not show.
noeq type choices = {
  own:    nat -> bool;   (* this EMinor belongs to a full collection *)
  ran:    nat -> bool;   (* this EAlloc ran the collection just before it *)
  advice: nat -> bool;   (* the float test's answer *)
  pf:     nat -> nat;    (* the clamped `o` that the call at this event reads *)
  marked: nat -> nat     (* the mark counter just before this event *)
}

/// The direct allocation at `x` succeeds.
let direct_ok (#c: comps) (x: config c) (e: event) : GTot bool =
  match e with
  | EAlloc sz tag _ -> (let (_, _, r) = c.a.alloc x.ph x.w.cmaj x.ast sz tag in Ok? r)
  | _ -> false

/// Words promoted by a collection's own minor collections, before event `i`
/// and since the last collection.
let rec own_words (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat) : GTot nat (decreases i) =
  if i = 0 || i > L.length es then 0
  else match ev es (i - 1) with
    | EMinor -> own_words c n ny es ch (i - 1) + (if ch.own (i - 1) then alloc_at c n ny es (i - 1) else 0)
    | EEnd -> 0
    | _ -> own_words c n ny es ch (i - 1)

/// The calls at event `i`, in state `s`.  A direct allocation that ran the
/// collection is not tested again.
let bridge_next (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat{i < L.length es}) (s: T.pst)
  : GTot T.pst
  = match ev es i with
    | EMinor -> if ch.own i then s else T.after_minor_s (ch.pf i) s (alloc_at c n ny es i) (ch.advice i)
    | EAlloc sz _ _ ->
      let s' = if ch.ran i then s else snd (T.before_direct_s (ch.pf i) ny s (sz + 1)) in
      if direct_ok (at c n ny es i) (ev es i) then T.after_direct_s s' (sz + 1) else s'
    | EEnd -> T.after_full_s s (own_words c n ny es ch i) (ch.marked i)
    | _ -> s

/// The trigger's state before event `i`.
let rec bridge_at (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat) : GTot T.pst (decreases i) =
  if i = 0 || i > L.length es then T.zero_s
  else bridge_next c n ny es ch (i - 1) (bridge_at c n ny es ch (i - 1))

/// The answers are obeyed at event `i`.
let call_ok (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat{i < L.length es}) : prop =
  let s = bridge_at c n ny es ch i in
  match ev es i with
  | EMinor -> if ch.own i then own_minor es i else s.T.due == false
  | EAlloc sz _ _ ->
    if ch.ran i then i > 0 /\ ev es (i - 1) == EEnd
    else ~(fst (T.before_direct_s (ch.pf i) ny s (sz + 1)) == T.Collect)
  | _ -> True

/// **The calls are made in order and obeyed** (trusted: it is the C).
let calls_made (c: comps) (n ny: nat) (es: list event) (ch: choices) : prop =
  forall (i: nat). i < L.length es ==> call_ok c n ny es ch i

/// **The mark counter counts no more than the live words** (`counter_live`).
let marks_live (c: comps) (n ny: nat) (es: list event) (ch: choices) : prop =
  forall (s i: nat). is_cycle es s i ==> ch.marked i <= live_words (at c n ny es s)

let calls_ok (c: comps) (n ny: nat) (es: list event) (ch: choices) : prop =
  calls_made c n ny es ch /\ marks_live c n ny es ch

/// ---------------------------------------------------------------------------
/// The words of one allocation
/// ---------------------------------------------------------------------------

let rec sum_ge (n: nat) (f: nat -> GTot nat) (c: nat)
  : Lemma (requires c < n) (ensures f c <= sum n f) (decreases n)
  = if c < n - 1 then sum_ge (n - 1) f c

/// The new block's own term.
let direct_term (#c: comps) (x: config c) (sz: size_t) (tag: tag_t) (vs: list value) (x': config c) (o: nat)
  : Lemma (requires alloc_step x sz tag vs x' /\
                    (let (_, _, r) = c.a.alloc x.ph x.w.cmaj x.ast sz tag in r == Ok o))
          (ensures o < (mj x').size /\ new_at x x' o == sz + 1)
  = ()

/// **A direct allocation that succeeds brings in exactly its block**, from
/// clause (2); one that fails brings in nothing.
let direct_exact (#c: comps) (x: config c) (sz: size_t) (tag: tag_t) (vs: list value) (x': config c)
  : Lemma (requires alloc_step x sz tag vs x')
          (ensures new_words x x' == (if direct_ok x (EAlloc sz tag vs) then sz + 1 else 0))
  = let (_, _, r) = c.a.alloc x.ph x.w.cmaj x.ast sz tag in
    match r with
    | NoRoom -> sum_zero (mj x').size (new_at x x')
    | Ok o ->
      new_direct x sz tag vs x';
      direct_term x sz tag vs x' o;
      sum_ge (mj x').size (new_at x x') o

/// The same, on a run.
let alloc_exact (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es /\ EAlloc? (ev es i))
          (ensures alloc_at c n ny es i ==
                     (if direct_ok (at c n ny es i) (ev es i) then EAlloc?.sz (ev es i) + 1 else 0))
  = stw_facts c n ny es;
    Cy.step_i c Sequential n ny es i;
    match ev es i with
    | EAlloc sz tag vs -> direct_exact (at c n ny es i) sz tag vs (at c n ny es (i + 1))

/// A reset nursery has no blocks.
let empty_young (#c: comps) (x: config c) (y: c.yt) (m: mheap)
  : Lemma (requires faithful c.r /\ has_view x /\ x.w.cyng == c.r.yreset y /\ c.r.yrepr m y)
          (ensures young_words (vw x).yng == 0)
  = vw_views x;
    assert (yreset_ok c.r y);
    assert (c.r.yrepr (empty_heap m.size) (c.r.yreset y));
    assert (forall (o: nat). o < (vw x).yng.size ==> block_at (vw x).yng o == 0);
    sum_zero (vw x).yng.size (block_at (vw x).yng)

/// A minor collection empties the nursery, or stops the run.
let minor_empties (#c: comps) (x x': config c)
  : Lemma (requires faithful c.r /\ has_view x /\ has_view x' /\ x' == step c x EMinor)
          (ensures x'.stopped == true \/ young_words (vw x').yng == 0)
  = vw_views x;
    match c.n.collect x.ph x.ast x.w with
    | OutOfRoom -> ()
    | Done _ _ _ _ -> empty_young x' x.w.cyng (vw x).yng

/// On a run: the nursery is empty after a minor collection ...
let emptied_at (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i + 1 < L.length es /\ ev es i == EMinor)
          (ensures young_words (vw (at c n ny es (i + 1))).yng == 0)
  = stw_facts c n ny es;
    P.rinv_at c Sequential n ny es i;
    P.rinv_at c Sequential n ny es (i + 1);
    P.at_i c Sequential n ny es (i + 1);
    GC.Spec.Top.RunFacts.at_succ c n ny es i;
    minor_empties (at c n ny es i) (at c n ny es (i + 1))

/// ... and a minor collection promotes at most what the nursery holds.
let promoted_le (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es /\ ev es i == EMinor)
          (ensures alloc_at c n ny es i <= young_words (vw (at c n ny es i)).yng)
  = stw_facts c n ny es;
    P.rinv_at c Sequential n ny es i;
    P.at_i c Sequential n ny es i;
    GC.Spec.Top.RunFacts.at_succ c n ny es i;
    N.minor_new (at c n ny es i)

/// **A minor collection right after a minor collection promotes nothing.**
let minor_twice (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ 0 < i /\ i < L.length es /\ ev es (i - 1) == EMinor /\
                    ev es i == EMinor)
          (ensures alloc_at c n ny es i == 0)
  = emptied_at c n ny es (i - 1);
    promoted_le c n ny es i

/// ---------------------------------------------------------------------------
/// Before a cycle ends, the state counts no more than the words in use
/// ---------------------------------------------------------------------------

/// The words the bridge counts before event `i`.
let counted (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat) : GTot nat =
  T.used (bridge_at c n ny es ch i) + own_words c n ny es ch i

/// The cycle that starts at `s` has not ended before `i`.
let open_at (es: list event) (s i: nat) : prop =
  s < i /\ i <= L.length es /\ ev es s == EStart /\ no_end es (s + 1) i

let counted_ok (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat) : prop =
  (Idle? (at c n ny es i).ph /\ counted c n ny es ch i <= used_words (at c n ny es i)) \/
  (exists (s: nat). open_at es s i /\ counted c n ny es ch i <= used_words (at c n ny es s))

/// The collector's events call nothing.
let coll_next (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat)
  : Lemma (requires i < L.length es /\ (coll (ev es i) \/ ev es i == EStart))
          (ensures bridge_at c n ny es ch (i + 1) == bridge_at c n ny es ch i /\
                   own_words c n ny es ch (i + 1) == own_words c n ny es ch i)
  = ()

/// While idle, no event of a cycle but its start.
let idle_event (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es /\ Idle? (at c n ny es i).ph)
          (ensures ~(coll (ev es i)) /\ ~(ev es i == EEnd))
  = stw_facts c n ny es;
    P.at_i c Sequential n ny es i

/// The words allocated by an event, while idle.
let alloc_is (c: comps) (n ny: nat) (es: list event) (i: nat) : prop =
  i < L.length es /\
  (match ev es i with
   | EMinor -> True
   | EAlloc sz _ _ ->
     alloc_at c n ny es i == (if direct_ok (at c n ny es i) (ev es i) then sz + 1 else 0)
   | _ -> alloc_at c n ny es i == 0)

let idle_alloc (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es /\ Idle? (at c n ny es i).ph)
          (ensures alloc_is c n ny es i)
  = match ev es i with
    | EMinor -> ()
    | EAlloc _ _ _ -> alloc_exact c n ny es i
    | _ -> other_alloc c n ny es i

/// So the count grows by the words allocated.
let idle_counted (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat)
  : Lemma (requires alloc_is c n ny es i /\ ~(ev es i == EEnd))
          (ensures counted c n ny es ch (i + 1) == counted c n ny es ch i + alloc_at c n ny es i)
  = ()

/// Inside a cycle there is no other start.
let open_event (c: comps) (n ny: nat) (es: list event) (s i: nat)
  : Lemma (requires stw_pre c n ny es /\ open_at es s i /\ i < L.length es)
          (ensures coll (ev es i) \/ ev es i == EEnd)
  = inside c n ny es s i;
    inside_event c n ny es s i

let open_cycle (c: comps) (n ny: nat) (es: list event) (s i: nat)
  : Lemma (requires stw_pre c n ny es /\ open_at es s i /\ i < L.length es /\ ev es i == EEnd)
          (ensures is_cycle es s i)
  = let aux (t: nat)
      : Lemma (requires s < t /\ t < i)
              (ensures t < L.length es /\ ~(ev es t == EStart) /\ ~(ev es t == EEnd))
      = open_event c n ny es s t in
    C.forall_intro (C.move_requires aux)

let counted_idle (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es /\ Idle? (at c n ny es i).ph /\
                    counted c n ny es ch i <= used_words (at c n ny es i))
          (ensures counted_ok c n ny es ch (i + 1))
  = if holds (ev es i == EStart) then begin
      coll_next c n ny es ch i;
      assert (open_at es i (i + 1))
    end else begin
      idle_event c n ny es i;
      idle_alloc c n ny es i;
      idle_counted c n ny es ch i;
      idle_step c n ny es i
    end

/// After a cycle: the state counts the marked words, and what was freed.
let full_next (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat)
  : Lemma (requires i < L.length es /\ ev es i == EEnd)
          (ensures bridge_at c n ny es ch (i + 1) ==
                     T.after_full_s (bridge_at c n ny es ch i) (own_words c n ny es ch i) (ch.marked i) /\
                   own_words c n ny es ch (i + 1) == 0)
  = ()

let counted_open (c: comps) (n ny: nat) (es: list event) (ch: choices) (s i: nat)
  : Lemma (requires stw_pre c n ny es /\ marks_live c n ny es ch /\ open_at es s i /\ i < L.length es /\
                    counted c n ny es ch i <= used_words (at c n ny es s))
          (ensures counted_ok c n ny es ch (i + 1))
  = open_event c n ny es s i;
    if holds (ev es i == EEnd) then begin
      open_cycle c n ny es s i;
      cycle_used c n ny es s i;
      full_next c n ny es ch i
    end else begin
      coll_next c n ny es ch i;
      assert (open_at es s (i + 1))
    end

let rec counted_at (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ marks_live c n ny es ch /\ i <= L.length es)
          (ensures counted_ok c n ny es ch i) (decreases i)
  = if i = 0 then GC.Spec.Top.RunFacts.at_zero c n ny es
    else begin
      counted_at c n ny es ch (i - 1);
      if holds (Idle? (at c n ny es (i - 1)).ph /\
                counted c n ny es ch (i - 1) <= used_words (at c n ny es (i - 1)))
      then counted_idle c n ny es ch (i - 1)
      else
        eliminate exists (s: nat). open_at es s (i - 1) /\
          counted c n ny es ch (i - 1) <= used_words (at c n ny es s)
        with counted_open c n ny es ch s (i - 1)
    end

/// At most one cycle is open.
let open_unique (c: comps) (n ny: nat) (es: list event) (s s' i: nat)
  : Lemma (requires stw_pre c n ny es /\ open_at es s i /\ open_at es s' i) (ensures s == s')
  = if s < s' then open_event c n ny es s s'
    else if s' < s then open_event c n ny es s' s

/// When a cycle ends, the count is at most the words in use at its start.
let counted_end (c: comps) (n ny: nat) (es: list event) (ch: choices) (s1 j1: nat)
  : Lemma (requires stw_pre c n ny es /\ marks_live c n ny es ch /\ is_cycle es s1 j1)
          (ensures counted c n ny es ch j1 <= used_words (at c n ny es s1))
  = cycle_facts es s1 j1;
    counted_at c n ny es ch j1;
    inside c n ny es s1 j1;
    eliminate exists (s: nat). open_at es s j1 /\ counted c n ny es ch j1 <= used_words (at c n ny es s)
    with open_unique c n ny es s s1 j1

/// ---------------------------------------------------------------------------
/// The test, with the counts of the run
/// ---------------------------------------------------------------------------

/// A test that did not fire, on a state that counts at most `lv` live and
/// `lv + f` before the collection, for `a` words that were allocated.  `a` is
/// less than the words tested if the allocation then failed.
let quiet_run (o: nat) (s: T.pst) (w r lv f a: nat)
  : Lemma (requires T.quiet o s w == true /\ s.T.live <= lv /\ s.T.live + s.T.freed <= lv + f /\
                    s.T.skip <= r /\ a <= s.T.since + w)
          (ensures A.not_fired o r lv (lv + a + f) a)
  = let b = s.T.since + w - a in
    ML.lemma_mult_le_left (375 * (100 + o)) s.T.skip r;
    ML.lemma_mult_le_left (o * (100 + o)) s.T.live lv;
    ML.lemma_mult_le_left (150 * o) (s.T.live + s.T.since + w + s.T.freed) (lv + a + f + b);
    ML.distributivity_add_right (150 * o) (lv + a + f) b;
    ML.distributivity_add_right (375 * (100 + o)) a b;
    ML.lemma_mult_le_right b (150 * o) (375 * (100 + o))

/// The words of the runner alone, or none.
let quiet_runner (o r lv u a: nat)
  : Lemma (requires a <= r) (ensures A.not_fired o r lv u a)
  = ML.lemma_mult_le_left (375 * (100 + o)) a r

/// ---------------------------------------------------------------------------
/// The invariant after a cycle
/// ---------------------------------------------------------------------------

/// The trigger had not fired at `t`.
let quiet_at (c: comps) (n ny: nat) (es: list event) (o s1 j1 t: nat) : prop =
  let lv = live_words (at c n ny es s1) in
  let a = alloc_words c n ny es (j1 + 1) t in
  A.not_fired o (runner c n ny es j1) lv (lv + a + freed_words c n ny es s1 j1) a

/// The state's counts, against the run's.
let counts (c: comps) (n ny: nat) (es: list event) (ch: choices) (s1 j1 i: nat) : prop =
  let s = bridge_at c n ny es ch i in
  let lv = live_words (at c n ny es s1) in
  s.T.live <= lv /\ s.T.live + s.T.freed <= lv + freed_words c n ny es s1 j1 /\
  s.T.skip <= runner c n ny es j1 /\ s.T.since == alloc_words c n ny es (j1 + 1) i /\ s.T.pending <= ny

/// No minor collection of a collection's own yet.  `t` is the last test that
/// did not fire.
let running (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i t: nat) : prop =
  let s = bridge_at c n ny es ch i in
  counts c n ny es ch s1 j1 i /\ j1 + 1 <= t /\ t <= i /\ quiet_at c n ny es o s1 j1 t /\
  direct_words c n ny es t i <= (if s.T.due then ny else s.T.pending) /\
  promotions c n ny es t i <= (if s.T.due then 1 else 0)

/// The event before `i` is a minor collection of the next collection's own.
let ending (c: comps) (n ny: nat) (es: list event) (o s1 j1 i t: nat) : prop =
  j1 + 1 <= t /\ t <= i /\ quiet_at c n ny es o s1 j1 t /\
  direct_words c n ny es t i <= ny /\ promotions c n ny es t i <= 2 /\
  i > 0 /\ i <= L.length es /\ ev es (i - 1) == EMinor /\ own_minor es (i - 1)

let binv (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i: nat) : prop =
  exists (t: nat). running c n ny es ch o s1 j1 i t \/ ending c n ny es o s1 j1 i t

/// The hypotheses at an event after the cycle.
let after_cyc (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i: nat) : prop =
  stw_pre c n ny es /\ i < L.length es /\ j1 < i /\ Idle? (at c n ny es i).ph /\ ~(ev es i == EStart) /\
  call_ok c n ny es ch i /\ ch.pf i == o

/// The end of the cycle.
let binv_first (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1: nat)
  : Lemma (requires stw_pre c n ny es /\ marks_live c n ny es ch /\ is_cycle es s1 j1)
          (ensures binv c n ny es ch o s1 j1 (j1 + 1))
  = cycle_facts es s1 j1;
    counted_end c n ny es ch s1 j1;
    cycle_used c n ny es s1 j1;
    full_next c n ny es ch j1;
    let lv = live_words (at c n ny es s1) in
    quiet_runner o (runner c n ny es j1) lv (lv + 0 + freed_words c n ny es s1 j1) 0;
    assert (running c n ny es ch o s1 j1 (j1 + 1) (j1 + 1))

/// A test that did not fire: `t` moves to the point after the event.
let binv_tested (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i: nat)
  : Lemma (requires counts c n ny es ch s1 j1 i /\ j1 < i /\ quiet_at c n ny es o s1 j1 i)
          (ensures binv c n ny es ch o s1 j1 i)
  = assert (running c n ny es ch o s1 j1 i i)

/// Not a call: nothing changes.
let binv_other (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i t: nat)
  : Lemma (requires after_cyc c n ny es ch o s1 j1 i /\ running c n ny es ch o s1 j1 i t /\
                    ~(EAlloc? (ev es i)) /\ ~(EMinor? (ev es i)))
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = other_alloc c n ny es i;
    idle_event c n ny es i;
    assert (bridge_at c n ny es ch (i + 1) == bridge_at c n ny es ch i);
    assert (running c n ny es ch o s1 j1 (i + 1) t)

/// A collection's own minor collection.
let binv_own (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i t: nat)
  : Lemma (requires after_cyc c n ny es ch o s1 j1 i /\ running c n ny es ch o s1 j1 i t /\
                    ev es i == EMinor /\ ch.own i == true)
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = assert (ending c n ny es o s1 j1 (i + 1) t)

/// Any other minor collection: the test, on the words it promoted.
let binv_minor (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i t: nat)
  : Lemma (requires after_cyc c n ny es ch o s1 j1 i /\ running c n ny es ch o s1 j1 i t /\
                    ev es i == EMinor /\ ch.own i == false)
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = let s = bridge_at c n ny es ch i in
    let p = alloc_at c n ny es i in
    assert (bridge_at c n ny es ch (i + 1) == T.after_minor_s o s p (ch.advice i));
    assert (counts c n ny es ch s1 j1 (i + 1));
    if T.quiet o s p then begin
      quiet_run o s p (runner c n ny es j1) (live_words (at c n ny es s1)) (freed_words c n ny es s1 j1)
                (alloc_words c n ny es (j1 + 1) (i + 1));
      binv_tested c n ny es ch o s1 j1 (i + 1)
    end else assert (running c n ny es ch o s1 j1 (i + 1) t)

/// An allocation that ran the collection is the first event after it.
let ran_first (c: comps) (n ny: nat) (es: list event) (ch: choices) (s1 j1 i: nat)
  : Lemma (requires stw_pre c n ny es /\ is_cycle es s1 j1 /\ j1 < i /\ i < L.length es /\
                    no_start es (j1 + 1) i /\ ev es (i - 1) == EEnd)
          (ensures i == j1 + 1)
  = if i > j1 + 1 then begin
      cycle_facts es s1 j1;
      cycle_used c n ny es s1 j1;
      between c n ny es (j1 + 1) (i - 1);
      idle_event c n ny es (i - 1)
    end

/// Its words are the runner's.
let ran_counts (c: comps) (n ny: nat) (es: list event) (ch: choices) (s1 j1 i: nat)
  : Lemma (requires i == j1 + 1 /\ alloc_is c n ny es i /\ EAlloc? (ev es i) /\ ch.ran i == true /\
                    counts c n ny es ch s1 j1 i /\ (bridge_at c n ny es ch i).T.fresh == true)
          (ensures counts c n ny es ch s1 j1 (i + 1) /\
                   alloc_words c n ny es (j1 + 1) (i + 1) == runner c n ny es j1)
  = assert (alloc_words c n ny es (j1 + 1) i == 0);
    assert (alloc_words c n ny es (j1 + 1) (i + 1) == alloc_at c n ny es i)

let binv_runner (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i: nat)
  : Lemma (requires i == j1 + 1 /\ alloc_is c n ny es i /\ EAlloc? (ev es i) /\ ch.ran i == true /\
                    counts c n ny es ch s1 j1 i /\ (bridge_at c n ny es ch i).T.fresh == true)
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = ran_counts c n ny es ch s1 j1 i;
    let lv = live_words (at c n ny es s1) in
    let r = runner c n ny es j1 in
    quiet_runner o r lv (lv + r + freed_words c n ny es s1 j1) r;
    binv_tested c n ny es ch o s1 j1 (i + 1)

let binv_ran (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 t: nat)
  : Lemma (requires after_cyc c n ny es ch o s1 j1 (j1 + 1) /\ is_cycle es s1 j1 /\
                    running c n ny es ch o s1 j1 (j1 + 1) t /\
                    EAlloc? (ev es (j1 + 1)) /\ ch.ran (j1 + 1) == true)
          (ensures binv c n ny es ch o s1 j1 (j1 + 2))
  = cycle_facts es s1 j1;
    idle_alloc c n ny es (j1 + 1);
    full_next c n ny es ch j1;
    binv_runner c n ny es ch o s1 j1 (j1 + 1)

/// Any other direct allocation: less than a nursery since the last test, or
/// a test that did not fire.  The words count only if it succeeds.
let direct_counts (c: comps) (n ny: nat) (es: list event) (ch: choices) (s1 j1 i: nat)
  : Lemma (requires j1 < i /\ alloc_is c n ny es i /\ call_ok c n ny es ch i /\ EAlloc? (ev es i) /\
                    ch.ran i == false /\ counts c n ny es ch s1 j1 i)
          (ensures counts c n ny es ch s1 j1 (i + 1))
  = ()

let binv_go (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i t: nat)
  : Lemma (requires j1 < i /\ alloc_is c n ny es i /\ call_ok c n ny es ch i /\ EAlloc? (ev es i) /\
                    ch.ran i == false /\ ch.pf i == o /\ running c n ny es ch o s1 j1 i t /\
                    fst (T.before_direct_s o ny (bridge_at c n ny es ch i) (EAlloc?.sz (ev es i) + 1)) == T.Go)
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = direct_counts c n ny es ch s1 j1 i;
    assert (running c n ny es ch o s1 j1 (i + 1) t)

let binv_quiet_direct (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i: nat)
  : Lemma (requires j1 < i /\ alloc_is c n ny es i /\ call_ok c n ny es ch i /\ EAlloc? (ev es i) /\
                    ch.ran i == false /\ ch.pf i == o /\ counts c n ny es ch s1 j1 i /\
                    T.quiet o (bridge_at c n ny es ch i) (EAlloc?.sz (ev es i) + 1) == true)
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = direct_counts c n ny es ch s1 j1 i;
    quiet_run o (bridge_at c n ny es ch i) (EAlloc?.sz (ev es i) + 1) (runner c n ny es j1)
              (live_words (at c n ny es s1)) (freed_words c n ny es s1 j1)
              (alloc_words c n ny es (j1 + 1) (i + 1));
    binv_tested c n ny es ch o s1 j1 (i + 1)

let binv_direct (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i t: nat)
  : Lemma (requires after_cyc c n ny es ch o s1 j1 i /\ running c n ny es ch o s1 j1 i t /\
                    EAlloc? (ev es i) /\ ch.ran i == false)
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = idle_alloc c n ny es i;
    match fst (T.before_direct_s o ny (bridge_at c n ny es ch i) (EAlloc?.sz (ev es i) + 1)) with
    | T.Go -> binv_go c n ny es ch o s1 j1 i t
    | T.Tested -> binv_quiet_direct c n ny es ch o s1 j1 i
    | T.Collect -> ()

/// After a collection's own minor collection: another, on the empty nursery.
let binv_ending (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i t: nat)
  : Lemma (requires after_cyc c n ny es ch o s1 j1 i /\ ending c n ny es o s1 j1 i t)
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = eliminate exists (s: nat). i - 1 < s /\ s <= L.length es /\ (s < L.length es ==> ev es s == EStart) /\
        (forall (u: nat). i - 1 <= u /\ u < s ==> ev es u == EMinor)
    with begin
      assert (i < s);
      assert (ev es i == EMinor);
      assert (own_minor es i)
    end;
    minor_twice c n ny es i;
    assert (ending c n ny es o s1 j1 (i + 1) t)

let binv_step (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i: nat)
  : Lemma (requires after_cyc c n ny es ch o s1 j1 i /\ is_cycle es s1 j1 /\ no_start es (j1 + 1) i /\
                    binv c n ny es ch o s1 j1 i)
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = eliminate exists (t: nat). running c n ny es ch o s1 j1 i t \/ ending c n ny es o s1 j1 i t
    with
      if holds (ending c n ny es o s1 j1 i t) then binv_ending c n ny es ch o s1 j1 i t
      else match ev es i with
        | EMinor -> if ch.own i then binv_own c n ny es ch o s1 j1 i t
                   else binv_minor c n ny es ch o s1 j1 i t
        | EAlloc _ _ _ ->
          if ch.ran i then begin
            ran_first c n ny es ch s1 j1 i;
            binv_ran c n ny es ch o s1 j1 t
          end else binv_direct c n ny es ch o s1 j1 i t
        | _ -> binv_other c n ny es ch o s1 j1 i t

/// The hypotheses on the run after a cycle (sealed).
[@@"opaque_to_smt"]
let bridge_hyps (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1: nat) : prop =
  stw_pre c n ny es /\ calls_ok c n ny es ch /\ is_cycle es s1 j1 /\
  (forall (k: nat). s1 <= k ==> ch.pf k == o)

let binv_start (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1: nat)
  : Lemma (requires bridge_hyps c n ny es ch o s1 j1) (ensures binv c n ny es ch o s1 j1 (j1 + 1))
  = reveal_opaque (`%bridge_hyps) bridge_hyps;
    binv_first c n ny es ch o s1 j1

let after_cyc_at (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i: nat)
  : Lemma (requires bridge_hyps c n ny es ch o s1 j1 /\ j1 < i /\ i < L.length es /\
                    no_start es (j1 + 1) (i + 1))
          (ensures after_cyc c n ny es ch o s1 j1 i /\ is_cycle es s1 j1)
  = reveal_opaque (`%bridge_hyps) bridge_hyps;
    cycle_facts es s1 j1;
    cycle_used c n ny es s1 j1;
    between c n ny es (j1 + 1) i

let binv_next (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i: nat)
  : Lemma (requires bridge_hyps c n ny es ch o s1 j1 /\ j1 < i /\ i < L.length es /\
                    no_start es (j1 + 1) (i + 1) /\ binv c n ny es ch o s1 j1 i)
          (ensures binv c n ny es ch o s1 j1 (i + 1))
  = after_cyc_at c n ny es ch o s1 j1 i;
    binv_step c n ny es ch o s1 j1 i

let rec binv_at (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i: nat)
  : Lemma (requires bridge_hyps c n ny es ch o s1 j1 /\ j1 < i /\ i <= L.length es /\
                    no_start es (j1 + 1) i)
          (ensures binv c n ny es ch o s1 j1 i) (decreases i)
  = if i = j1 + 1 then binv_start c n ny es ch o s1 j1
    else begin
      binv_at c n ny es ch o s1 j1 (i - 1);
      binv_next c n ny es ch o s1 j1 (i - 1)
    end

let binv_quiet (c: comps) (n ny: nat) (es: list event) (ch: choices) (o s1 j1 i t: nat)
  : Lemma (requires running c n ny es ch o s1 j1 i t \/ ending c n ny es o s1 j1 i t)
          (ensures quiet_since c n ny es o s1 j1 i t)
  = ()

/// ---------------------------------------------------------------------------
/// The theorem
/// ---------------------------------------------------------------------------

/// **The calls give the trigger rule**, from the cycle that starts at `s0`
/// on, if the calls from there on read the same `o`.  `n <= T.w_max` is for
/// the machine words of GC.Impl.Pacing (`T.pst_ok`); the proof does not use it.
let bridge_trigger (c: comps) (n ny: nat) (es: list event) (s0 o: nat) (ch: choices)
  : Lemma (requires stw_pre c n ny es /\ n <= T.w_max /\ calls_ok c n ny es ch /\
                    (forall (k: nat). s0 <= k ==> ch.pf k == o))
          (ensures trigger_rule c n ny es s0 o)
  = let aux (s1 j1 i: nat)
      : Lemma (requires s0 <= s1 /\ is_cycle es s1 j1 /\ j1 < i /\ i <= L.length es /\ no_start es (j1 + 1) i)
              (ensures exists (t: nat). quiet_since c n ny es o s1 j1 i t)
      = reveal_opaque (`%bridge_hyps) bridge_hyps;
        binv_at c n ny es ch o s1 j1 i;
        eliminate exists (t: nat). running c n ny es ch o s1 j1 i t \/ ending c n ny es o s1 j1 i t
        with binv_quiet c n ny es ch o s1 j1 i t in
    C.forall_intro_3 (C.move_requires_3 aux)

/// **Theorem 1 with the calls in place of the trigger rule.**
let bridge_bound (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d: nat) (ch: choices)
  : Lemma (requires faithful c.r /\ run_hyps c n ny es /\ run_ok c Sequential n ny es /\ stw_shape es /\
                    is_cycle es s0 j0 /\ steady c n ny es s0 lv /\ direct_max es s0 d /\
                    n <= T.w_max /\ calls_ok c n ny es ch /\
                    (forall (k: nat). s0 <= k ==> ch.pf k == o) /\
                    A.within o ny d lv (freed_words c n ny es s0 j0))
          (ensures bounded_after c n ny es j0 lv o d)
  = stw_pre_local c n ny es;
    bridge_trigger c n ny es s0 o ch;
    steady_bound_local c n ny es s0 j0 lv o d

/// ---------------------------------------------------------------------------
/// The mark counter
/// ---------------------------------------------------------------------------

let black_at (#c: comps) (x: config c) (o: nat) : GTot nat =
  if is_block (mj x) o && col_of (mj x) o = Black then wz_of (mj x) o + 1 else 0

/// The words of the black objects.
let black_words (#c: comps) (x: config c) : GTot nat = sum (mj x).size (black_at x)

let no_black (#c: comps) (x: config c) : prop =
  forall (o: nat). is_block (mj x) o ==> ~(col_of (mj x) o == Black)

/// **What the mark's code has to provide** (section 5.3; a hypothesis: it is
/// not proved of `mark_slice` and `start_cycle` yet).  `ch.marked i` is the
/// counter before event `i`.
///   EStart    the counter starts at zero, with no black object
///   ESlice    a slice adds the words of the objects it blackens
///   the rest  of the cycle leaves the counter alone
let counter_ok (c: comps) (n ny: nat) (es: list event) (ch: choices) (i: nat{i < L.length es}) : prop =
  match ev es i with
  | EStart -> ch.marked (i + 1) == 0 /\ no_black (at c n ny es (i + 1))
  | ESlice _ -> ch.marked (i + 1) + black_words (at c n ny es i) ==
               ch.marked i + black_words (at c n ny es (i + 1))
  | EHandover -> ch.marked (i + 1) == ch.marked i
  | ESweep -> ch.marked (i + 1) == ch.marked i
  | _ -> True

let mark_counter (c: comps) (n ny: nat) (es: list event) (ch: choices) : prop =
  forall (i: nat). i < L.length es ==> counter_ok c n ny es ch i

/// While marking, a black object is in use (free blocks are not dark) ...
let black_used (#c: comps) (x: config c) (o: nat)
  : Lemma (requires has_view x /\ c.a.inv x.ph x.w.cmaj x.ast /\
                    free_white_at c.r c.a x.ph x.w.cmaj x.ast /\
                    is_block (mj x) o /\ col_of (mj x) o == Black)
          (ensures in_use_c x o)
  = vw_views x;
    assert (free_white_m c.a x.ph x.w.cmaj x.ast (mj x))

/// ... so live (`r_col`, GC.Spec.Top.RInv) ...
let black_marked (#c: comps) (x: config c) (o: nat)
  : Lemma (requires Marking? x.ph /\ RI.r_col x (vw x) /\ in_use_c x o /\ col_of (mj x) o == Black)
          (ensures live x o)
  = reveal_opaque (`%RI.r_col) (RI.r_col #c);
    assert (RI.iu x (vw x).maj o)

/// ... and reachable at the cycle's start, since nothing was allocated.
let black_live1 (#c: comps) (x0 x: config c) (o: nat)
  : Lemma (requires in_cyc x0 x /\ Marking? x.ph /\ has_view x /\ RI.r_col x (vw x) /\
                    c.a.inv x.ph x.w.cmaj x.ast /\ free_white_at c.r c.a x.ph x.w.cmaj x.ast)
          (ensures black_at x o <= live_at x0 o)
  = if is_block (mj x) o && col_of (mj x) o = Black then begin
      black_used x o;
      black_marked x o
    end

let black_live (c: comps) (n ny: nat) (es: list event) (s i: nat)
  : Lemma (requires stw_pre c n ny es /\ open_at es s i /\ i < L.length es /\ Marking? (at c n ny es i).ph)
          (ensures black_words (at c n ny es i) <= live_words (at c n ny es s))
  = stw_facts c n ny es;
    inside c n ny es s i;
    Cy.step_i c Sequential n ny es i;
    let x0 = at c n ny es s in
    let x = at c n ny es i in
    C.forall_intro (C.move_requires (black_live1 x0 x));
    sum_le (mj x0).size (black_at x) (live_at x0)

/// The counter inside a cycle: the black words while marking, and at most
/// the live words throughout.
let counter_at (c: comps) (n ny: nat) (es: list event) (ch: choices) (s i: nat) : prop =
  (Marking? (at c n ny es i).ph ==> ch.marked i == black_words (at c n ny es i)) /\
  ch.marked i <= live_words (at c n ny es s)

let counter_first (c: comps) (n ny: nat) (es: list event) (ch: choices) (s: nat)
  : Lemma (requires mark_counter c n ny es ch /\ s < L.length es /\ ev es s == EStart)
          (ensures counter_at c n ny es ch s (s + 1))
  = let x = at c n ny es (s + 1) in
    assert (no_black x);
    sum_zero (mj x).size (black_at x)

/// A slice comes while marking; after a handover or a sweep step, marking is
/// over.
let coll_phase (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es)
          (ensures (ESlice? (ev es i) ==> Marking? (at c n ny es i).ph) /\
                   (EHandover? (ev es i) \/ ESweep? (ev es i) ==> ~(Marking? (at c n ny es (i + 1)).ph)))
  = stw_facts c n ny es;
    P.at_i c Sequential n ny es i;
    GC.Spec.Top.RunFacts.at_succ c n ny es i

let counter_step (c: comps) (n ny: nat) (es: list event) (ch: choices) (s i: nat)
  : Lemma (requires i < L.length es /\ coll (ev es i) /\ counter_ok c n ny es ch i /\
                    (ESlice? (ev es i) ==> Marking? (at c n ny es i).ph) /\
                    (EHandover? (ev es i) \/ ESweep? (ev es i) ==> ~(Marking? (at c n ny es (i + 1)).ph)) /\
                    (ESlice? (ev es i) ==>
                       black_words (at c n ny es (i + 1)) <= live_words (at c n ny es s)) /\
                    counter_at c n ny es ch s i)
          (ensures counter_at c n ny es ch s (i + 1))
  = ()

let slice_marking (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires i < L.length es /\ ESlice? (ev es i) /\ Marking? (at c n ny es i).ph)
          (ensures Marking? (at c n ny es (i + 1)).ph)
  = GC.Spec.Top.RunFacts.at_succ c n ny es i

let slice_live (c: comps) (n ny: nat) (es: list event) (s i: nat)
  : Lemma (requires stw_pre c n ny es /\ open_at es s (i + 1) /\ i + 1 < L.length es /\ ESlice? (ev es i))
          (ensures black_words (at c n ny es (i + 1)) <= live_words (at c n ny es s))
  = coll_phase c n ny es i;
    slice_marking c n ny es i;
    black_live c n ny es s (i + 1)

let counter_next (c: comps) (n ny: nat) (es: list event) (ch: choices) (s i: nat)
  : Lemma (requires stw_pre c n ny es /\ mark_counter c n ny es ch /\ open_at es s (i + 1) /\ s < i /\
                    i + 1 < L.length es /\ counter_at c n ny es ch s i)
          (ensures counter_at c n ny es ch s (i + 1))
  = open_event c n ny es s i;
    coll_phase c n ny es i;
    if ESlice? (ev es i) then slice_live c n ny es s i;
    counter_step c n ny es ch s i

/// The cycle was open one event earlier.
let open_before (es: list event) (s i: nat)
  : Lemma (requires open_at es s i /\ s + 1 < i) (ensures open_at es s (i - 1))
  = ()

let rec counter_in (c: comps) (n ny: nat) (es: list event) (ch: choices) (s i: nat)
  : Lemma (requires stw_pre c n ny es /\ mark_counter c n ny es ch /\ open_at es s i /\ i < L.length es)
          (ensures counter_at c n ny es ch s i) (decreases i)
  = if i = s + 1 then counter_first c n ny es ch s
    else begin
      open_before es s i;
      counter_in c n ny es ch s (i - 1);
      counter_next c n ny es ch s (i - 1)
    end

/// **The mark's contract bounds the counter by the live words.**
let counter_live (c: comps) (n ny: nat) (es: list event) (ch: choices)
  : Lemma (requires stw_pre c n ny es /\ mark_counter c n ny es ch) (ensures marks_live c n ny es ch)
  = let aux (s i: nat)
      : Lemma (requires is_cycle es s i) (ensures ch.marked i <= live_words (at c n ny es s))
      = cycle_facts es s i;
        counter_in c n ny es ch s i in
    C.forall_intro_2 (C.move_requires_2 aux)
