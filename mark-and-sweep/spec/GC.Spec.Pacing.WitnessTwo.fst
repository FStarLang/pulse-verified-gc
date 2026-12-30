/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.WitnessTwo - from two cycles to every hypothesis of Theorem 1
/// ---------------------------------------------------------------------------
///
/// What the first-fit and the pages witness runs share (GC.Spec.Pacing
/// .WitnessFF, WitnessPages).  Each is a run of two stop-the-world cycles,
/// s1..j1 and s2..j2; from s1 on, one direct allocation (at p, between the
/// cycles) and one minor collection (at q, outside the cycles): `planned`.
///   two_hyps    if the words in use after both cycles are lv, every
///               hypothesis of `Steady.steady_bound_local` holds
///   two_bound   Theorem 1 applied
/// The live words come from the words in use: at a cycle's start, live words
/// are the words in use at its end (`Balance.cycle_used`).
/// `sum_look`: the sum of a list of blocks at distinct addresses.

module GC.Spec.Pacing.WitnessTwo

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
module A = GC.Spec.Pacing.Arith

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// Sums
/// ---------------------------------------------------------------------------

/// Blocks: address, and words with the header.
let rec look (bs: list (nat & nat)) (o: nat) : nat =
  match bs with [] -> 0 | (a, w) :: tl -> if o = a then w else look tl o

let rec all_words (bs: list (nat & nat)) : nat =
  match bs with [] -> 0 | (_, w) :: tl -> w + all_words tl

/// Below `n`, and at distinct addresses.
let rec apart (n: nat) (bs: list (nat & nat)) : bool =
  match bs with [] -> true | (a, _) :: tl -> a < n && look tl a = 0 && apart n tl

let only (a w o: nat) : nat = if o = a then w else 0

let rec sum_only (n a w: nat)
  : Lemma (ensures sum n (only a w) == (if a < n then w else 0)) (decreases n)
  = if n > 0 then sum_only (n - 1) a w

let rec sum_look (n: nat) (bs: list (nat & nat)) (f: nat -> GTot nat)
  : Lemma (requires apart n bs /\ (forall (o: nat). o < n ==> f o == look bs o))
          (ensures sum n f == all_words bs) (decreases bs)
  = match bs with
    | [] -> sum_zero n f
    | (a, w) :: tl ->
      sum_look n tl (look tl);
      sum_only n a w;
      sum_add n (only a w) (look tl) f

/// ---------------------------------------------------------------------------
/// The shape
/// ---------------------------------------------------------------------------

let event_ok (es: list event) (s1 j1 p q s2 j2 d i: nat) : prop =
  i < L.length es ==>
    (let e = ev es i in
     (EStart? e ==> i == s1 \/ i == s2) /\ (EEnd? e ==> i == j1 \/ i == j2) /\ (EMinor? e ==> i == q) /\
     (EAlloc? e /\ s1 <= i ==> i == p /\ EAlloc?.sz e + 1 <= d))

let planned (es: list event) (s1 j1 p q s2 j2 d: nat) : prop =
  is_cycle es s1 j1 /\ is_cycle es s2 j2 /\ j1 < p /\ p < s2 /\
  j1 < q /\ (q < s2 \/ j2 < q) /\
  (forall (i: nat). event_ok es s1 j1 p q s2 j2 d i)

/// The same, as a test of every event and its position (q after cycle 2).
let kind (s1 j1 p q s2 j2 d i: nat) (e: event) : bool =
  EStart? e = (i = s1 || i = s2) && EEnd? e = (i = j1 || i = j2) && EMinor? e = (i = q) &&
  (match e with EAlloc sz _ _ -> i < s1 || (i = p && sz + 1 <= d) | _ -> true)

let rec kinds (t: nat -> event -> bool) (es: list event) (i: nat) : bool =
  match es with [] -> true | e :: tl -> t i e && kinds t tl (i + 1)

let rec kinds_at (t: nat -> event -> bool) (es: list event) (i k: nat)
  : Lemma (requires kinds t es i /\ k < L.length es) (ensures t (i + k) (L.index es k)) (decreases es)
  = match es with e :: tl -> if k > 0 then kinds_at t tl (i + 1) (k - 1)

let rec kinds_app (t: nat -> event -> bool) (a b: list event) (i: nat)
  : Lemma (ensures kinds t (L.append a b) i == (kinds t a i && kinds t b (i + L.length a))) (decreases a)
  = match a with [] -> () | _ :: tl -> kinds_app t tl b (i + 1)

let two_planned (es: list event) (s1 j1 p q s2 j2 d: nat)
  : Lemma (requires kinds (kind s1 j1 p q s2 j2 d) es 0 /\ s1 < j1 /\ j1 < p /\ p < s2 /\ s2 < j2 /\ j2 < q /\ q < L.length es)
          (ensures planned es s1 j1 p q s2 j2 d)
  = let f (i: nat) : Lemma (i < L.length es ==> kind s1 j1 p q s2 j2 d i (ev es i))
      = if i < L.length es then kinds_at (kind s1 j1 p q s2 j2 d) es 0 i in
    C.forall_intro f

let two_stw (es: list event) (s1 j1 p q s2 j2 d: nat)
  : Lemma (requires planned es s1 j1 p q s2 j2 d) (ensures stw_shape es)
  = let aux (s t: nat)
      : Lemma (requires s < t /\ t < L.length es /\ ev es s == EStart /\ no_end es (s + 1) t)
              (ensures t < L.length es /\ ~(ev es t == EMinor))
      = assert (event_ok es s1 j1 p q s2 j2 d s /\ event_ok es s1 j1 p q s2 j2 d t);
        assert (ev es j1 == EEnd /\ ev es j2 == EEnd) in
    C.forall_intro_2 (C.move_requires_2 aux)

/// The configuration after the first part of a run.
let rec take_app (a b: list event) : Lemma (ensures take (L.length a) (L.append a b) == a) (decreases a)
  = match a with [] -> (match b with [] -> () | _ -> ()) | _ :: tl -> take_app tl b

let at_app (c: comps) (n ny: nat) (a b: list event)
  : Lemma (at c n ny (L.append a b) (L.length a) == exec c (init_config c n ny) a)
  = take_app a b

/// ---------------------------------------------------------------------------
/// The trigger
/// ---------------------------------------------------------------------------

let rec direct_le (c: comps) (n ny: nat) (es: list event) (s1 j1 p q s2 j2 d a b: nat)
  : Lemma (requires stw_pre c n ny es /\ planned es s1 j1 p q s2 j2 d /\ s1 <= a)
          (ensures direct_words c n ny es a b <= (if p < b then d else 0)) (decreases b)
  = if a < b then begin
      direct_le c n ny es s1 j1 p q s2 j2 d a (b - 1);
      assert (event_ok es s1 j1 p q s2 j2 d (b - 1));
      if b - 1 < L.length es && EAlloc? (ev es (b - 1)) then direct_alloc c n ny es (b - 1)
    end

let rec promo_le (c: comps) (n ny: nat) (es: list event) (s1 j1 p q s2 j2 d a b: nat)
  : Lemma (requires planned es s1 j1 p q s2 j2 d)
          (ensures promotions c n ny es a b <= (if q < b then 1 else 0)) (decreases b)
  = if a < b then begin
      promo_le c n ny es s1 j1 p q s2 j2 d a (b - 1);
      assert (event_ok es s1 j1 p q s2 j2 d (b - 1))
    end

/// Nothing allocated: the trigger does not fire.
let quiet_zero (o d lv u: nat) : Lemma (A.not_fired o d lv u 0)
  = let pos (a b: nat) : Lemma (a * b >= 0) = () in
    pos (375 * (100 + o)) d; pos (o * (100 + o)) lv; pos o (100 + o); pos (150 * o) u

/// The last test that did not fire is right after the cycle, where nothing
/// is allocated yet: what follows is at most a nursery of direct words, and
/// one promotion.
let two_quiet (c: comps) (n ny: nat) (es: list event) (o s1 j1 p q s2 j2 d s j i: nat)
  : Lemma (requires stw_pre c n ny es /\ planned es s1 j1 p q s2 j2 d /\ d <= ny /\ s1 <= s /\ s < j /\ j < i)
          (ensures quiet_since c n ny es o s j i (j + 1))
  = quiet_zero o (runner c n ny es j) (live_words (at c n ny es s))
               (live_words (at c n ny es s) + 0 + freed_words c n ny es s j);
    direct_le c n ny es s1 j1 p q s2 j2 d (j + 1) i;
    promo_le c n ny es s1 j1 p q s2 j2 d (j + 1) i

let two_trigger (c: comps) (n ny: nat) (es: list event) (o s1 j1 p q s2 j2 d: nat)
  : Lemma (requires stw_pre c n ny es /\ planned es s1 j1 p q s2 j2 d /\ d <= ny)
          (ensures trigger_rule c n ny es s1 o)
  = let aux (s j i: nat)
      : Lemma (requires s1 <= s /\ is_cycle es s j /\ j < i /\ i <= L.length es /\ no_start es (j + 1) i)
              (ensures exists (t: nat). quiet_since c n ny es o s j i t)
      = two_quiet c n ny es o s1 j1 p q s2 j2 d s j i in
    C.forall_intro_3 (C.move_requires_3 aux)

/// ---------------------------------------------------------------------------
/// The theorem's hypotheses
/// ---------------------------------------------------------------------------

/// **The hypotheses of `Steady.steady_bound_local`**, word for word.
let theorem_hyps (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d: nat) : prop =
  faithful c.r /\ run_hyps c n ny es /\
  run_ok c Sequential n ny es /\ stw_shape es /\
  is_cycle es s0 j0 /\ steady c n ny es s0 lv /\ direct_max es s0 d /\
  trigger_rule c n ny es s0 o /\
  A.within o ny d lv (freed_words c n ny es s0 j0)

let two_steady (c: comps) (n ny: nat) (es: list event) (s1 j1 p q s2 j2 d lv: nat)
  : Lemma (requires stw_pre c n ny es /\ planned es s1 j1 p q s2 j2 d /\
                    used_words (at c n ny es (j1 + 1)) == lv /\ used_words (at c n ny es (j2 + 1)) == lv)
          (ensures steady c n ny es s1 lv)
  = cycle_used c n ny es s1 j1;
    cycle_used c n ny es s2 j2;
    let aux (s: nat) : Lemma (requires s < L.length es /\ ev es s == EStart) (ensures live_words (at c n ny es s) == lv)
      = assert (event_ok es s1 j1 p q s2 j2 d s) in
    C.forall_intro (C.move_requires aux)

let two_direct (es: list event) (s1 j1 p q s2 j2 d: nat)
  : Lemma (requires planned es s1 j1 p q s2 j2 d) (ensures direct_max es s1 d)
  = let aux (i: nat) : Lemma (event_ok es s1 j1 p q s2 j2 d i) = () in
    C.forall_intro aux

let two_freed (c: comps) (n ny: nat) (es: list event) (s j lv f: nat)
  : Lemma (requires components_ok c /\ run_ok c Sequential n ny es /\ stw_shape es /\ is_cycle es s j /\
                    used_words (at c n ny es s) == lv + f /\ used_words (at c n ny es (j + 1)) == lv)
          (ensures faithful c.r /\ run_hyps c n ny es /\ stw_pre c n ny es /\ freed_words c n ny es s j == f)
  = GC.Spec.Top.RunFacts.run_hyps_of_ok c n ny es;
    stw_pre_local c n ny es;
    cycle_used c n ny es s j

let two_rules (c: comps) (n ny: nat) (es: list event) (o s1 j1 p q s2 j2 d lv: nat)
  : Lemma (requires stw_pre c n ny es /\ planned es s1 j1 p q s2 j2 d /\ d <= ny /\
                    used_words (at c n ny es (j1 + 1)) == lv /\ used_words (at c n ny es (j2 + 1)) == lv)
          (ensures steady c n ny es s1 lv /\ direct_max es s1 d /\ trigger_rule c n ny es s1 o)
  = two_steady c n ny es s1 j1 p q s2 j2 d lv;
    two_direct es s1 j1 p q s2 j2 d;
    two_trigger c n ny es o s1 j1 p q s2 j2 d

let two_hyps (c: comps) (n ny: nat) (es: list event) (o s1 j1 p q s2 j2 d lv f1: nat)
  : Lemma (requires components_ok c /\ run_ok c Sequential n ny es /\ planned es s1 j1 p q s2 j2 d /\ d <= ny /\
                    used_words (at c n ny es s1) == lv + f1 /\ A.within o ny d lv f1 /\
                    used_words (at c n ny es (j1 + 1)) == lv /\ used_words (at c n ny es (j2 + 1)) == lv)
          (ensures theorem_hyps c n ny es s1 j1 lv o d /\ freed_words c n ny es s1 j1 == f1)
  = two_stw es s1 j1 p q s2 j2 d;
    two_freed c n ny es s1 j1 lv f1;
    two_rules c n ny es o s1 j1 p q s2 j2 d lv

/// **Theorem 1**, applied.
let two_bound (c: comps) (n ny: nat) (es: list event) (s0 j0 lv o d: nat)
  : Lemma (requires theorem_hyps c n ny es s0 j0 lv o d) (ensures bounded_after c n ny es j0 lv o d)
  = steady_bound_local c n ny es s0 j0 lv o d
