/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.Balance - in steady state, a cycle frees what was allocated
/// since the last one
/// ---------------------------------------------------------------------------
///
/// For a stop-the-world run (`Sequential`, and `stw_shape`: no minor
/// collection inside a cycle).
///   inside           inside a cycle, finished or not, nothing comes into
///                    use, and what was reachable at its start is still there
///   cycle_used       at a cycle's start, used = live + freed; at its end,
///                    used = what was live at its start
///   between          between cycles, used grows by the words allocated
///   steady_balance   if live words are `lv` at every collection, each cycle
///                    frees the words allocated since the one before
///
/// Conclusions of `gc_correct` used (GC.Spec.Top.Run):
///   (1a) `concl_step`: a kept block stays in use          inside, between
///   (1b) `concl_point`: a reachable block is in use       inside, cycle_used
///   (2)  `alloc_step`: a direct allocation adds its block  direct_alloc
///   (3b) `concl_cycle`: the survivors are the snapshot and the blocks
///        allocated in the cycle                           cycle_used
///   (4)  `concl_cycle`: the freed set is the stop-the-world one   cycle_used
///   (5)  `concl_step`: only allocations use free words    other_alloc
/// From Top's lemmas: `cyc` (GC.Spec.Top.StepBase), a step keeps the size of
/// a block that stays in use, and one that comes into use is in `allocd`.

module GC.Spec.Pacing.Balance

open GC.Spec.Top.Heap
open GC.Spec.Top.Rep
open GC.Spec.Top.Iface
open GC.Spec.Top.Run
open GC.Spec.Pacing.Sum
open GC.Spec.Pacing.Words
module L = FStar.List.Tot
module C = FStar.Classical
module P = GC.Spec.Top.Point
module Cy = GC.Spec.Top.Cycle
module Co = GC.Spec.Top.Correct
module SB = GC.Spec.Top.StepBase

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The shape
/// ---------------------------------------------------------------------------

/// No start, no end, in the events a .. b-1.
let no_start (es: list event) (a b: nat) : prop =
  forall (t: nat). a <= t /\ t < b /\ t < L.length es ==> ~(ev es t == EStart)
let no_end (es: list event) (a b: nat) : prop =
  forall (t: nat). a <= t /\ t < b /\ t < L.length es ==> ~(ev es t == EEnd)

/// No minor collection inside a cycle, finished or not.  (`Sequential`, in
/// `run_ok`, keeps the program's events out, but EMinor is not one of them.)
let stw_shape (es: list event) : prop =
  forall (s t: nat). s < t /\ t < L.length es /\ ev es s == EStart /\ no_end es (s + 1) t ==>
    ~(ev es t == EMinor)

/// A stop-the-world run whose steps meet the contracts (sealed).
[@@"opaque_to_smt"]
let stw_pre (c: comps) (n ny: nat) (es: list event) : prop =
  P.run_pre c Sequential n ny es /\ stw_shape es

let stw_facts (c: comps) (n ny: nat) (es: list event)
  : Lemma (requires stw_pre c n ny es) (ensures P.run_pre c Sequential n ny es)
  = reveal_opaque (`%stw_pre) stw_pre

/// ---------------------------------------------------------------------------
/// Inside a cycle
/// ---------------------------------------------------------------------------

/// At a point of the cycle that starts in `x0`.
let in_cyc (#c: comps) (x0 x: config c) : prop =
  ~(Idle? x.ph) /\ x.snap == reachable (vw x0) /\ (forall (o: nat). ~(x.allocd o)) /\
  (mj x).size == (mj x0).size /\
  (forall (o: nat). in_use_c x o ==> in_use_c x0 o /\ wz_of (mj x) o == wz_of (mj x0) o) /\
  (forall (o: nat). reachable (vw x0) o ==> in_use_c x o)

let in_cyc_start (#c: comps) (x0 x: config c)
  : Lemma (requires Idle? x0.ph /\ x == step c x0 EStart /\ concl_point x0 /\ concl_step x0 EStart x /\
                    SB.cyc x0 x)
          (ensures in_cyc x0 x)
  = ()

/// The collector's events inside a cycle.
let coll (e: event) : bool = ESlice? e || EHandover? e || ESweep? e

let coll_book (#c: comps) (x: config c) (e: event)
  : Lemma (requires coll e /\ ~(Idle? x.ph))
          (ensures (let x' = step c x e in
                    ~(Idle? x'.ph) /\ x'.snap == x.snap /\ x'.allocd == x.allocd))
  = match e with
    | ESweep -> (match x.ph with Sweeping _ -> () | _ -> ())
    | _ -> ()

let in_cyc_step (#c: comps) (x0 x: config c) (e: event) (x': config c)
  : Lemma (requires in_cyc x0 x /\ coll e /\ x' == step c x e /\ concl_step x e x' /\ SB.cyc x x')
          (ensures in_cyc x0 x')
  = coll_book x e;
    assert (forall (o: nat). reachable (vw x0) o ==> kept x o)

/// Only the collector's events: the others are ruled out by the phase, the
/// style, or the shape.
let inside_event (c: comps) (n ny: nat) (es: list event) (s t: nat)
  : Lemma (requires stw_pre c n ny es /\ s < t /\ t < L.length es /\ ev es s == EStart /\
                    no_end es (s + 1) t /\ ~(Idle? (at c n ny es t).ph))
          (ensures coll (ev es t) \/ ev es t == EEnd)
  = reveal_opaque (`%stw_pre) stw_pre;
    P.at_i c Sequential n ny es t;
    match ev es t with
    | EEnd -> ()
    | _ -> ()

/// The first event, and one more.
let inside_first (c: comps) (n ny: nat) (es: list event) (s: nat)
  : Lemma (requires stw_pre c n ny es /\ s < L.length es /\ ev es s == EStart)
          (ensures in_cyc (at c n ny es s) (at c n ny es (s + 1)))
  = stw_facts c n ny es;
    Cy.step_i c Sequential n ny es s;
    in_cyc_start (at c n ny es s) (at c n ny es (s + 1))

let inside_next (c: comps) (n ny: nat) (es: list event) (s t: nat)
  : Lemma (requires stw_pre c n ny es /\ t < L.length es /\ in_cyc (at c n ny es s) (at c n ny es t) /\
                    coll (ev es t))
          (ensures in_cyc (at c n ny es s) (at c n ny es (t + 1)))
  = stw_facts c n ny es;
    Cy.step_i c Sequential n ny es t;
    in_cyc_step (at c n ny es s) (at c n ny es t) (ev es t) (at c n ny es (t + 1))

let rec inside (c: comps) (n ny: nat) (es: list event) (s t: nat)
  : Lemma (requires stw_pre c n ny es /\ s < t /\ t <= L.length es /\ ev es s == EStart /\
                    no_end es (s + 1) t)
          (ensures in_cyc (at c n ny es s) (at c n ny es t)) (decreases t)
  = if t = s + 1 then inside_first c n ny es s
    else begin
      inside c n ny es s (t - 1);
      inside_event c n ny es s (t - 1);
      inside_next c n ny es s (t - 1)
    end

/// Inside a cycle, no more words are used than at its start.
let inside_used (c: comps) (n ny: nat) (es: list event) (s t: nat)
  : Lemma (requires stw_pre c n ny es /\ s < t /\ t <= L.length es /\ ev es s == EStart /\
                    no_end es (s + 1) t)
          (ensures used_words (at c n ny es t) <= used_words (at c n ny es s))
  = inside c n ny es s t;
    let x0 = at c n ny es s in
    let x = at c n ny es t in
    sum_le (mj x0).size (used_at x) (used_at x0)

/// ---------------------------------------------------------------------------
/// A whole cycle
/// ---------------------------------------------------------------------------

/// (1b): a reachable block is in use.
let point_reach (#c: comps) (x: config c) (o: nat)
  : Lemma (requires concl_point x) (ensures reachable (wv x) o ==> in_use_c x o)
  = assert (reachable (wv x) o ==> kept x o)

/// (4): the cycle frees what is in use and not reachable.
let cycle_frees (c: comps) (n ny: nat) (es: list event) (s j o: nat)
  : Lemma (requires concl_cycle c n ny es s j)
          (ensures freed_in c n ny es s j o <==> stw_freed (at c n ny es s) o)
  = ()

let split_at (c: comps) (n ny: nat) (es: list event) (s j o: nat)
  : Lemma (requires (let x0 = at c n ny es s in
                     (freed_in c n ny es s j o <==> stw_freed x0 o) /\
                     (reachable (wv x0) o ==> in_use_c x0 o)))
          (ensures (let x0 = at c n ny es s in
                    used_at x0 o == live_at x0 o + freed_at c n ny es s j o))
  = ()

/// Used at the start = live + freed.
let start_split (c: comps) (n ny: nat) (es: list event) (s j: nat)
  : Lemma (requires concl_point (at c n ny es s) /\ concl_cycle c n ny es s j)
          (ensures used_words (at c n ny es s) ==
                   live_words (at c n ny es s) + freed_words c n ny es s j)
  = let x0 = at c n ny es s in
    let aux (o: nat) : Lemma (used_at x0 o == live_at x0 o + freed_at c n ny es s j o)
      = point_reach x0 o;
        cycle_frees c n ny es s j o;
        split_at c n ny es s j o in
    C.forall_intro aux;
    sum_add (mj x0).size (live_at x0) (freed_at c n ny es s j) (used_at x0)

/// (3b): used at the end = live at the start.
let end_live (#c: comps) (x0 xe xf: config c)
  : Lemma (requires in_cyc x0 xe /\ SB.cyc xe xf /\
                    (forall (o: nat). in_use_c xf o == true <==> (xe.snap o \/ xe.allocd o)))
          (ensures used_words xf == live_words x0)
  = let aux (o: nat) : Lemma (used_at xf o == live_at x0 o)
      = assert (in_use_c xf o <==> reachable (vw x0) o);
        assert (reachable (vw x0) o ==> in_use_c xe o) in
    C.forall_intro aux;
    sum_ext (mj x0).size (used_at xf) (live_at x0)

let cycle_facts (es: list event) (s j: nat)
  : Lemma (requires is_cycle es s j)
          (ensures s < j /\ j < L.length es /\ ev es s == EStart /\ ev es j == EEnd /\ no_end es (s + 1) j)
  = ()

/// **One cycle**: at its start, used = live + freed; at its end, used = live
/// at its start, and the collector is idle.
let cycle_used (c: comps) (n ny: nat) (es: list event) (s j: nat)
  : Lemma (requires stw_pre c n ny es /\ is_cycle es s j)
          (ensures used_words (at c n ny es s) ==
                     live_words (at c n ny es s) + freed_words c n ny es s j /\
                   used_words (at c n ny es (j + 1)) == live_words (at c n ny es s) /\
                   Idle? (at c n ny es (j + 1)).ph)
  = stw_facts c n ny es;
    cycle_facts es s j;
    Cy.cycle_ok c Sequential n ny es s j;
    P.point_at c Sequential n ny es s;
    start_split c n ny es s j;
    inside c n ny es s j;
    Cy.step_i c Sequential n ny es j;
    end_live (at c n ny es s) (at c n ny es j) (at c n ny es (j + 1))

/// ---------------------------------------------------------------------------
/// Between cycles
/// ---------------------------------------------------------------------------

/// While idle, an event that starts no cycle: (1a) every block in use stays.
let idle_step (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es /\ Idle? (at c n ny es i).ph /\
                    ~(ev es i == EStart))
          (ensures Idle? (at c n ny es (i + 1)).ph /\
                   used_words (at c n ny es (i + 1)) ==
                     used_words (at c n ny es i) + alloc_at c n ny es i)
  = stw_facts c n ny es;
    Cy.step_i c Sequential n ny es i;
    let x = at c n ny es i in
    let x' = at c n ny es (i + 1) in
    assert (forall (o: nat). in_use_c x o ==> kept x o);
    used_grows x x';
    match ev es i with
    | EAlloc sz tag vs ->
      (match c.a.alloc x.ph x.w.cmaj x.ast sz tag with (_, _, NoRoom) -> () | (_, _, Ok _) -> ())
    | EMinor -> (match c.n.collect x.ph x.ast x.w with OutOfRoom -> () | Done _ _ _ _ -> ())
    | EYoungAlloc sz tag vs -> (match c.r.yalloc x.w.cyng sz tag vs with Some _ -> () | None -> ())
    | _ -> ()

/// **Between cycles, used words grow by the words allocated.**
let rec between (c: comps) (n ny: nat) (es: list event) (a i: nat)
  : Lemma (requires stw_pre c n ny es /\ a <= i /\ i <= L.length es /\ Idle? (at c n ny es a).ph /\
                    no_start es a i)
          (ensures Idle? (at c n ny es i).ph /\
                   used_words (at c n ny es i) ==
                     used_words (at c n ny es a) + alloc_words c n ny es a i)
          (decreases i)
  = if a < i then begin
      between c n ny es a (i - 1);
      idle_step c n ny es (i - 1)
    end

/// Only EAlloc and EMinor allocate, while idle: (5).
let other_alloc (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es /\ Idle? (at c n ny es i).ph /\
                    ~(EAlloc? (ev es i)) /\ ~(EMinor? (ev es i)))
          (ensures alloc_at c n ny es i == 0)
  = stw_facts c n ny es;
    Cy.step_i c Sequential n ny es i;
    let x = at c n ny es i in
    assert (forall (o: nat). in_use_c x o ==> kept x o);
    new_none x (ev es i) (at c n ny es (i + 1))

/// EAlloc allocates at most its block: (2).
let direct_alloc (c: comps) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires stw_pre c n ny es /\ i < L.length es /\ EAlloc? (ev es i))
          (ensures alloc_at c n ny es i <= EAlloc?.sz (ev es i) + 1)
  = stw_facts c n ny es;
    Cy.step_i c Sequential n ny es i;
    match ev es i with
    | EAlloc sz tag vs -> new_direct (at c n ny es i) sz tag vs (at c n ny es (i + 1))

/// ---------------------------------------------------------------------------
/// Steady state
/// ---------------------------------------------------------------------------

/// Live words are `lv` whenever a collection starts, from event `s0` on.
/// Between collections nothing is said.
let steady (c: comps) (n ny: nat) (es: list event) (s0 lv: nat) : prop =
  forall (s: nat). s0 <= s /\ s < L.length es /\ ev es s == EStart ==>
    live_words (at c n ny es s) == lv

/// Used words after a steady cycle: `lv`, and the words allocated since.
let steady_since (c: comps) (n ny: nat) (es: list event) (s0 lv s1 j1 i: nat)
  : Lemma (requires stw_pre c n ny es /\ steady c n ny es s0 lv /\ s0 <= s1 /\ is_cycle es s1 j1 /\
                    j1 < i /\ i <= L.length es /\ no_start es (j1 + 1) i)
          (ensures Idle? (at c n ny es i).ph /\
                   used_words (at c n ny es i) == lv + alloc_words c n ny es (j1 + 1) i)
  = cycle_facts es s1 j1;
    cycle_used c n ny es s1 j1;
    between c n ny es (j1 + 1) i

/// **Each cycle frees exactly the words allocated since the one before.**
let steady_balance (c: comps) (n ny: nat) (es: list event) (s0 lv s1 j1 s2 j2: nat)
  : Lemma (requires stw_pre c n ny es /\ steady c n ny es s0 lv /\ s0 <= s1 /\
                    is_cycle es s1 j1 /\ is_cycle es s2 j2 /\ j1 < s2 /\ no_start es (j1 + 1) s2)
          (ensures freed_words c n ny es s2 j2 == alloc_words c n ny es (j1 + 1) s2)
  = cycle_facts es s2 j2;
    steady_since c n ny es s0 lv s1 j1 s2;
    cycle_used c n ny es s2 j2

/// ---------------------------------------------------------------------------
/// From the components' contracts
/// ---------------------------------------------------------------------------

/// The contracts at the steps taken are enough ...
let stw_pre_local (c: comps) (n ny: nat) (es: list event)
  : Lemma (requires faithful c.r /\ run_ok c Sequential n ny es /\ run_hyps c n ny es /\ stw_shape es)
          (ensures stw_pre c n ny es)
  = Co.run_pre_intro c Sequential n ny es;
    reveal_opaque (`%stw_pre) stw_pre

/// ... and `components_ok` gives them.
let stw_pre_ok (c: comps) (n ny: nat) (es: list event)
  : Lemma (requires components_ok c /\ run_ok c Sequential n ny es /\ stw_shape es)
          (ensures stw_pre c n ny es)
  = GC.Spec.Top.RunFacts.run_hyps_of_ok c n ny es;
    stw_pre_local c n ny es
