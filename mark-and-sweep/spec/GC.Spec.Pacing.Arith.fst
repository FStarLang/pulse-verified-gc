/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.Arith - the arithmetic of the pacing bound (Theorem 1,
/// steady state, stop-the-world)
/// ---------------------------------------------------------------------------
///
/// Numbers only: no heap, no run.  The derivation is
/// docs/pacing-theorem-draft.md, section 5.4; `within` is that of
/// docs/pacing-steady-stw.fst, and `used_bound` is equivalent to the one there
/// (`used_bound_split`).
///
/// Sizes are in words, headers included:
///   lv   live data at every collection
///   nn   the nursery
///   d    the largest direct allocation
///   f    the words the last collection freed
///   a    the words allocated since, up to the last test that did not fire
///   u    the words in use that the trigger reads
/// `o` is space_overhead, in percent.  With x = o / 100:
///
///     k = (10 + 4x) / (15 + 3x)
///     e = (d * (1 + x) + 3 * nn * (1 + 0.6x)) / (1 + 0.2x)
///
/// There are no fractions here: each inequality is multiplied through by its
/// (positive) denominators.
///
/// Proved:
///   next_cycle_within   if the last collection freed at most k*x*lv + e, the
///                       next cycle allocates at most k*x*lv + e
///   steady_cycles       so in steady state, if the first cycle frees at most
///                       that, every later cycle does, and at every collection
///                       used <= lv * (1 + k*x) + e
///   steady_between      the same bound on used words between collections
///   witness_*           the hypotheses hold at concrete numbers, where the
///                       bound, rounded down to a word, is reached

module GC.Spec.Pacing.Arith

open FStar.Math.Lemmas
open FStar.Tactics.V2
open FStar.Tactics.CanonCommSemiring

#set-options "--fuel 0 --ifuel 0 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// Definitions
/// ---------------------------------------------------------------------------

/// The trigger has not fired:
///     a - d <= (4/15) * x * lv + 0.4 * u * o / (100 + o)
/// times 375 * (100 + o).  The code has `<`; `<=` assumes less.
let not_fired (o d lv u a: nat) : prop =
  375 * (100 + o) * a <= 375 * (100 + o) * d + o * (100 + o) * lv + 150 * o * u

/// The last collection freed `f` words, and `w` words are allocated since:
/// `a` of them up to a test that did not fire, then at most three nurseries.
let paced_cycle (o nn d lv f w: nat) : prop =
  exists (a m u: nat).
    w == a + m /\ m <= 3 * nn /\ u <= lv + a + f /\ not_fired o d lv u a

/// 300 * (500 + o) * (k * x * lv + e)
let scaled_bound (o nn d lv: nat) : nat =
  o * (1000 + 4 * o) * lv + 1500 * d * (100 + o) + 900 * nn * (500 + 3 * o)

/// w <= k * x * lv + e, times 300 * (500 + o)
let within (o nn d lv w: nat) : prop =
  300 * (500 + o) * w <= scaled_bound o nn d lv

/// used <= lv * (1 + k * x) + e, times 300 * (500 + o)
let used_bound (o nn d lv used: nat) : prop =
  300 * (500 + o) * used <= 300 * (500 + o) * lv + scaled_bound o nn d lv

/// ---------------------------------------------------------------------------
/// The one-cycle step
/// ---------------------------------------------------------------------------

/// The words a cycle may allocate when the last collection freed nothing,
/// times 75 * (500 + 3o).
let own_part (o nn d lv: nat) : nat =
  375 * (100 + o) * d + o * (250 + o) * lv + 225 * (500 + 3 * o) * nn

/// Put u <= lv + a + f in the trigger, and move `a` to the left.
let solve_for_a (o d lv f a u: nat)
  : Lemma (requires not_fired o d lv u a /\ u <= lv + a + f)
          (ensures 75 * (500 + 3 * o) * a <=
                     375 * (100 + o) * d + o * (250 + o) * lv + 150 * o * f)
  = lemma_mult_le_left (150 * o) u (lv + a + f);
    assert (375 * (100 + o) * a == 75 * (500 + 3 * o) * a + 150 * o * a)
      by (int_semiring ());
    assert (o * (100 + o) * lv + 150 * o * (lv + a + f) ==
            o * (250 + o) * lv + 150 * o * a + 150 * o * f)
      by (int_semiring ())

/// Add the last three nurseries.
let solve_for_w (o nn d lv f a m u: nat)
  : Lemma (requires not_fired o d lv u a /\ u <= lv + a + f /\ m <= 3 * nn)
          (ensures 75 * (500 + 3 * o) * (a + m) <= own_part o nn d lv + 150 * o * f)
  = solve_for_a o d lv f a u;
    lemma_mult_le_left (75 * (500 + 3 * o)) m (3 * nn);
    assert (75 * (500 + 3 * o) * (a + m) ==
            75 * (500 + 3 * o) * a + 75 * (500 + 3 * o) * m)
      by (int_semiring ());
    assert (75 * (500 + 3 * o) * (3 * nn) == 225 * (500 + 3 * o) * nn)
      by (int_semiring ())

/// The bound is the fixed point of the step.  An equality, so nothing is lost
/// here.
let fixed_point (o nn d lv: nat)
  : Lemma (300 * (500 + o) * own_part o nn d lv + 150 * o * scaled_bound o nn d lv ==
           75 * (500 + 3 * o) * scaled_bound o nn d lv)
  = assert (300 * (500 + o) *
              (375 * (100 + o) * d + o * (250 + o) * lv + 225 * (500 + 3 * o) * nn) +
            150 * o *
              (o * (1000 + 4 * o) * lv + 1500 * d * (100 + o) + 900 * nn * (500 + 3 * o)) ==
            75 * (500 + 3 * o) *
              (o * (1000 + 4 * o) * lv + 1500 * d * (100 + o) + 900 * nn * (500 + 3 * o)))
      by (int_semiring ())

/// The rest, over plain numbers: r * w <= p + c * f and q * f <= b, where b is
/// the fixed point, give q * w <= b.
let close_step (q r c p b f w: nat)
  : Lemma (requires r > 0 /\ r * w <= p + c * f /\ q * f <= b /\ q * p + c * b == r * b)
          (ensures q * w <= b)
  = lemma_mult_le_left q (r * w) (p + c * f);
    lemma_mult_le_left c (q * f) b;
    assert (q * (r * w) == r * (q * w)) by (int_semiring ());
    assert (q * (p + c * f) == q * p + c * (q * f)) by (int_semiring ());
    if q * w > b then lemma_mult_lt_left r b (q * w)

/// The one-cycle step.
let next_cycle_within (o nn d lv f w: nat)
  : Lemma (requires within o nn d lv f /\ paced_cycle o nn d lv f w)
          (ensures within o nn d lv w)
  = eliminate exists (a m u: nat).
        w == a + m /\ m <= 3 * nn /\ u <= lv + a + f /\ not_fired o d lv u a
    with begin
      solve_for_w o nn d lv f a m u;
      fixed_point o nn d lv;
      close_step (300 * (500 + o)) (75 * (500 + 3 * o)) (150 * o)
                 (own_part o nn d lv) (scaled_bound o nn d lv) f w
    end

/// ---------------------------------------------------------------------------
/// Repeating cycles
/// ---------------------------------------------------------------------------

/// `freed i` is what the i-th steady collection frees, i = 0 .. n.  Steady:
/// that is also what was allocated since the collection before it.  So
/// `paced_cycle` relates each to the next.
let paced_cycles (o nn d lv: nat) (freed: nat -> nat) (n: nat) : prop =
  forall (i: nat). {:pattern (freed i)}
    i < n ==> paced_cycle o nn d lv (freed i) (freed (i + 1))

/// Used words are live words and words allocated since the last collection.
let within_used (o nn d lv w: nat)
  : Lemma (requires within o nn d lv w)
          (ensures used_bound o nn d lv (lv + w))
  = distributivity_add_right (300 * (500 + o)) lv w

/// `used_bound` as docs/pacing-steady-stw.fst writes it.
let used_bound_split (o nn d lv used: nat)
  : Lemma (used_bound o nn d lv used <==>
           (used <= lv \/ (used > lv /\ within o nn d lv (used - lv))))
  = if used <= lv
    then lemma_mult_le_left (300 * (500 + o)) used lv
    else distributivity_add_right (300 * (500 + o)) lv (used - lv)

let rec all_within (o nn d lv: nat) (freed: nat -> nat) (n i: nat)
  : Lemma (requires within o nn d lv (freed 0) /\ paced_cycles o nn d lv freed n /\ i <= n)
          (ensures within o nn d lv (freed i))
          (decreases i)
  = if i > 0 then begin
      all_within o nn d lv freed n (i - 1);
      next_cycle_within o nn d lv (freed (i - 1)) (freed i)
    end

/// Every steady collection frees at most k*x*lv + e, and finds at most
/// lv * (1 + k*x) + e words in use.
let steady_cycles (o nn d lv: nat) (freed: nat -> nat) (n: nat)
  : Lemma (requires within o nn d lv (freed 0) /\ paced_cycles o nn d lv freed n)
          (ensures forall (i: nat). i <= n ==>
                     within o nn d lv (freed i) /\ used_bound o nn d lv (lv + freed i))
  = introduce forall (i: nat). i <= n ==>
        within o nn d lv (freed i) /\ used_bound o nn d lv (lv + freed i)
    with introduce _ ==> _ with begin
      all_within o nn d lv freed n i;
      within_used o nn d lv (freed i)
    end

/// Between collections: `w` words allocated since the last one, n.
let steady_between (o nn d lv: nat) (freed: nat -> nat) (n w: nat)
  : Lemma (requires within o nn d lv (freed 0) /\ paced_cycles o nn d lv freed n /\
                    paced_cycle o nn d lv (freed n) w)
          (ensures used_bound o nn d lv (lv + w))
  = all_within o nn d lv freed n n;
    next_cycle_within o nn d lv (freed n) w;
    within_used o nn d lv w

/// ---------------------------------------------------------------------------
/// Witness: o = 120, lv = 1000, nn = 10, d = 10
/// ---------------------------------------------------------------------------
///
/// k * x * lv + e = 1014.19...

/// Freed words that grow for five cycles, then repeat.
let wit_freed (i: nat) : nat =
  if i = 0 then 900 else
  if i = 1 then 982 else
  if i = 2 then 1005 else
  if i = 3 then 1011 else 1013

/// Each cycle allocates `a` words before the trigger, then three nurseries.
let witness_cycle (f a: nat)
  : Lemma (requires not_fired 120 10 1000 (1000 + a + f) a)
          (ensures paced_cycle 120 10 10 1000 f (a + 30))
  = introduce exists (a' m u: nat).
        a + 30 == a' + m /\ m <= 3 * 10 /\ u <= 1000 + a' + f /\ not_fired 120 10 1000 u a'
    with a 30 (1000 + a + f)
    and ()

/// All hypotheses hold, for any number of cycles.
let witness_paced (n: nat)
  : Lemma (within 120 10 10 1000 (wit_freed 0) /\
           paced_cycles 120 10 10 1000 wit_freed n)
  = witness_cycle 900 952;
    witness_cycle 982 975;
    witness_cycle 1005 981;
    witness_cycle 1011 983;
    witness_cycle 1013 983

/// The theorem at the witness.
let witness_bound (n: nat)
  : Lemma (forall (i: nat). i <= n ==>
             used_bound 120 10 10 1000 (1000 + wit_freed i))
  = witness_paced n;
    steady_cycles 120 10 10 1000 wit_freed n

/// The bound is reached, to the word: cycles of 1014 words repeat, and 1015
/// is above it.
let witness_tight ()
  : Lemma (within 120 10 10 1000 1014 /\
           paced_cycle 120 10 10 1000 1014 1014 /\
           ~(within 120 10 10 1000 1015))
  = witness_cycle 1014 984
