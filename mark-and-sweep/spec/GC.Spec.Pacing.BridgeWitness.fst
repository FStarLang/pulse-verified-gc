/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.BridgeWitness - `bridge_trigger` is not vacuous: a run and
/// calls that satisfy every hypothesis, the mark counter's included
/// ---------------------------------------------------------------------------
///
/// The toy collector (GC.Spec.Top.ToyComps), a heap of 48 words, a nursery of
/// 2.  `o` is 200 before event 6 and 120 from there on, so `s0` = 6.  Words
/// with headers:
///
///   0-2    a collection of the empty heap: the first allocation finds
///          `live` = 0, so the test fires at once
///   3-5    21 words, whose allocation ran it; A, 4 words, tested, not fired;
///          the 21 words dropped
///   6-11   cycle: 25 words in use, 4 live and marked, frees 21
///   12-14  three blocks of 5 words: the first ran the cycle, the other two
///          are tested and do not fire
///   15-16  a promotion of 2 words: the test fires
///   17-18  the next collection's own minor collection
///
/// The run of GC.Spec.Pacing.Witness does not do: it meets `trigger_rule`,
/// but the functions would have asked for a collection at its event 16, and
/// at its first.

module GC.Spec.Pacing.BridgeWitness

open GC.Spec.Top.Heap
open GC.Spec.Top.Rep
open GC.Spec.Top.Iface
open GC.Spec.Top.Run
open GC.Spec.Top.Toy
open GC.Spec.Top.ToyRep
open GC.Spec.Top.ToyMark
open GC.Spec.Top.ToyMinor
open GC.Spec.Top.ToyComps
open GC.Spec.Top.Vacuity
open GC.Spec.Pacing.Sum
open GC.Spec.Pacing.Words
open GC.Spec.Pacing.Balance
open GC.Spec.Pacing.Steady
open GC.Spec.Pacing.Bridge
module L = FStar.List.Tot
module C = FStar.Classical
module A = GC.Spec.Pacing.Arith
module T = GC.Spec.Pacing.Trigger
module W = GC.Spec.Pacing.Witness

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The run and the calls
/// ---------------------------------------------------------------------------

let nb : nat = 48
let nyb : nat = 2

let bs : list event = [
  EStart; EHandover; EEnd;                                                       (* 0-2 *)
  W.block 20; W.block 3; ERoots [VPtr (Major 21)];                               (* 3-5 *)
  EStart; ESlice [MBegin 21; MGrey; MGrey; MGrey; MBlack 21]; EHandover;         (* 6-8 *)
  ESweep; ESweep; EEnd;                                                          (* 9-11 *)
  W.block 4; W.block 4; W.block 4;                                               (* 12-14 *)
  W.young; EMinor; W.young; EMinor                                               (* 15-18 *)
]

/// The words in use, and the mark counter, before each event and at the end.
let ub : list nat = [0; 0; 0; 0; 21; 25; 25; 25; 25; 25; 4; 4; 4; 9; 14; 19; 19; 21; 21; 23]
let kb : list nat = [0; 0; 0; 0; 0; 0; 0; 0; 4; 4; 4; 4; 4; 4; 4; 4; 4; 4; 4; 4]

let nth (l: list nat) (i: nat) : nat = if i < L.length l then L.index l i else 0

let calls : choices = {
  own = (fun i -> i = 18);
  ran = (fun i -> i = 3 || i = 12);
  advice = (fun _ -> false);
  pf = (fun i -> if i < 6 then 200 else 120);
  marked = nth kb
}

let y_ (i: nat) : GTot (config tc) = at tc nb nyb bs i

/// ---------------------------------------------------------------------------
/// Live words when the second collection starts: A
/// ---------------------------------------------------------------------------

let in_a (b: nat -> bool) (x: nat) : bool = not (b x) || x = 21
let a_at (h: mheap) (o: nat) : nat = if o = 21 then wz_of h o + 1 else 0

let live_a (w: world) : GTot bool =
  w.maj.size = nb && is_block w.maj 21 && root_b w.maj w.roots 21 &&
  all_below nb (in_a (outside_b w)) && all_below nb (in_a (edge_b w.maj 21)) &&
  sum nb (a_at w.maj) = 4

let a_only (o: nat) : prop = o == 21

let a_outside (w: world) (x: nat)
  : Lemma (requires live_a w == true /\ outside_ref w x) (ensures a_only x)
  = outside_b_iff w x;
    all_below_elim nb (in_a (outside_b w));
    assert (x < nb)

let a_edge (w: world) (x x': nat)
  : Lemma (requires live_a w == true /\ a_only x /\ major_edge w.maj x x') (ensures a_only x')
  = edge_b_iff w.maj x x';
    all_below_elim nb (in_a (edge_b w.maj 21));
    assert (x' < nb)

let a_reach (w: world) (o: nat)
  : Lemma (requires live_a w == true) (ensures reachable w o <==> a_only o)
  = reach_by_root w 21;
    C.forall_intro (C.move_requires (a_outside w));
    C.forall_intro_2 (C.move_requires_2 (a_edge w));
    C.move_requires (not_reachable w a_only) o

let a_live (x: config tc)
  : Lemma (requires live_a (wo x) == true) (ensures live_words x == 4)
  = tc_vw x;
    C.forall_intro (C.move_requires (a_reach (wo x)));
    sum_ext nb (live_at x) (a_at (wo x).maj)

/// ---------------------------------------------------------------------------
/// The check at one step
/// ---------------------------------------------------------------------------

/// The toy's black words, computed.
let black_c_at (x: config tc) (o: nat) : GTot nat =
  if is_block x.w.cmaj o && col_of x.w.cmaj o = Black then wz_of x.w.cmaj o + 1 else 0
let black_c (x: config tc) : GTot nat = sum x.w.cmaj.size (black_c_at x)

let black_eq (x: config tc) : Lemma (black_words x == black_c x)
  = tc_vw x;
    sum_ext x.w.cmaj.size (black_at x) (black_c_at x)

let black_none (x: config tc)
  : Lemma (requires black_c x == 0) (ensures no_black x)
  = tc_vw x;
    C.forall_intro (C.move_requires (sum_ge x.w.cmaj.size (black_c_at x)))

let ev_b (x: config tc) (e: event) : GTot bool =
  match e with
  | EStart -> simple_b Sequential x e && (W.used_c x = 0 || live_a (wo x))
  | EMinor -> Idle? x.ph && W.step_b x e
  | _ -> W.step_b x e

let mark_b (x: config tc) (e: event) (k k': nat) : GTot bool =
  match e with
  | EStart -> k' = 0 && black_c (W.sstep x e) = 0
  | ESlice _ -> k' + black_c x = k + black_c (W.sstep x e)
  | EHandover -> k' = k
  | ESweep -> k' = k
  | _ -> true

let mark_ok (x: config tc) (e: event) (k k': nat) : prop =
  match e with
  | EStart -> k' == 0 /\ no_black (step tc x e)
  | ESlice _ -> k' + black_words x == k + black_words (step tc x e)
  | EHandover -> k' == k
  | ESweep -> k' == k
  | _ -> True

let ev_ok (x: config tc) (e: event) : prop =
  enabled tc x e /\ style_ok Sequential x e /\ mutator_ok x e /\ step tc x e == W.sstep x e /\
  (EStart? e /\ used_words x > 0 ==> live_words x == 4) /\ (EMinor? e ==> Idle? x.ph)

let ev_b_ok (x: config tc) (e: event)
  : Lemma (requires ev_b x e == true) (ensures ev_ok x e)
  = match e with
    | EStart ->
      simple_ok Sequential x e;
      W.used_eq x;
      C.move_requires a_live x
    | _ -> W.step_b_ok x e

let mark_b_ok (x: config tc) (e: event) (k k': nat)
  : Lemma (requires mark_b x e k k' == true /\ step tc x e == W.sstep x e) (ensures mark_ok x e k k')
  = match e with
    | EStart -> black_none (step tc x e)
    | ESlice _ -> black_eq x; black_eq (step tc x e)
    | _ -> ()

/// ---------------------------------------------------------------------------
/// The check of the run
/// ---------------------------------------------------------------------------

let rec checked (x: config tc) (l: list event) (u k: list nat) : GTot bool (decreases l) =
  match l, u, k with
  | [], [n], [_] -> W.used_c x = n
  | e :: tl, n :: u', k0 :: k1 :: k' ->
    W.used_c x = n && ev_b x e && mark_b x e k0 k1 && checked (W.sstep x e) tl u' (k1 :: k')
  | _ -> false

/// What the check gives at event `i`.
let row (x: config tc) (l: list event) (u k: list nat) (i: nat) : prop =
  L.length u == L.length l + 1 /\ L.length k == L.length l + 1 /\ i <= L.length l /\
  (let xi = exec tc x (take i l) in
   used_words xi == L.index u i /\
   (i < L.length l ==>
      ev_ok xi (L.index l i) /\ mark_ok xi (L.index l i) (L.index k i) (L.index k (i + 1))))

#push-options "--fuel 2"
let rec checked_at (x: config tc) (l: list event) (u k: list nat) (i: nat)
  : Lemma (requires checked x l u k == true /\ i <= L.length l) (ensures row x l u k i) (decreases l)
  = W.used_eq x;
    match l, u, k with
    | [], _, _ -> ()
    | e :: tl, _ :: u', k0 :: k1 :: k' ->
      ev_b_ok x e;
      mark_b_ok x e k0 k1;
      if i = 0 then checked_at (W.sstep x e) tl u' (k1 :: k') 0
      else checked_at (W.sstep x e) tl u' (k1 :: k') (i - 1)
#pop-options

let run_checked () : Lemma (checked (init_config tc nb nyb) bs ub kb == true)
  = assert_nbe (checked (init_config tc nb nyb) bs ub kb == true)

let at_i (i: nat)
  : Lemma (requires i <= 19) (ensures L.length bs == 19 /\ row (init_config tc nb nyb) bs ub kb i)
  = assert_nbe (L.length bs == 19);
    run_checked ();
    checked_at (init_config tc nb nyb) bs ub kb i

/// ---------------------------------------------------------------------------
/// The shape of the run
/// ---------------------------------------------------------------------------

let shape_at (i: nat) : bool =
  if i < L.length bs then
    (let e = ev bs i in
     EStart? e = (i = 0 || i = 6) && EEnd? e = (i = 2 || i = 11) && EMinor? e = (i = 16 || i = 18) &&
     (match e with
      | EAlloc sz _ _ -> i < 6 || sz = 4
      | _ -> true))
  else true

let shape (i: nat)
  : Lemma (L.length bs == 19 /\ (i < 19 ==> shape_at i == true))
  = assert_nbe (L.length bs == 19);
    assert_nbe (all_below 19 shape_at == true);
    all_below_elim 19 shape_at

let stw_bs () : Lemma (stw_shape bs) = C.forall_intro shape

let cycles () : Lemma (is_cycle bs 0 2 /\ is_cycle bs 6 11) = C.forall_intro shape

let run_ok_bs () : Lemma (run_ok tc Sequential nb nyb bs)
  = C.forall_intro (C.move_requires at_i);
    tc_sizes nb nyb

let pre_bs () : Lemma (faithful tc.r /\ run_hyps tc nb nyb bs /\ stw_pre tc nb nyb bs)
  = toy_components_ok ();
    run_ok_bs ();
    GC.Spec.Top.RunFacts.run_hyps_of_ok tc nb nyb bs;
    stw_bs ();
    stw_pre_local tc nb nyb bs

/// ---------------------------------------------------------------------------
/// The mark counter
/// ---------------------------------------------------------------------------

let counter_bs () : Lemma (mark_counter tc nb nyb bs calls)
  = let aux (i: nat) : Lemma (i < L.length bs ==> counter_ok tc nb nyb bs calls i)
      = if i < L.length bs then begin
          shape i;
          at_i i;
          GC.Spec.Top.RunFacts.at_succ tc nb nyb bs i
        end in
    C.forall_intro aux

/// ---------------------------------------------------------------------------
/// The trigger's states, computed
/// ---------------------------------------------------------------------------

/// The words event `i` allocates.
let al (i: nat) : nat = if nth ub (i + 1) >= nth ub i then nth ub (i + 1) - nth ub i else 0

/// `bridge_next` and `own_words`, on the words listed in `ub`.
let next_c (i: nat{i < L.length bs}) (s: T.pst) (w: nat) : T.pst & nat =
  match ev bs i with
  | EMinor -> if calls.own i then (s, w + al i)
             else (T.after_minor_s (calls.pf i) s (al i) (calls.advice i), w)
  | EAlloc sz _ _ ->
    let s' = if calls.ran i then s else snd (T.before_direct_s (calls.pf i) nyb s (sz + 1)) in
    ((if al i > 0 then T.after_direct_s s' (sz + 1) else s'), w)
  | EEnd -> (T.after_full_s s w (calls.marked i), 0)
  | _ -> (s, w)

let rec state_c (i: nat) : T.pst & nat =
  if i = 0 || i > L.length bs then (T.zero_s, 0)
  else (let (s, w) = state_c (i - 1) in next_c (i - 1) s w)

let call_b (i: nat) : bool =
  if i < L.length bs then
    (let s = fst (state_c i) in
     match ev bs i with
     | EMinor -> if calls.own i then i = 18 else not s.T.due
     | EAlloc sz _ _ ->
       if calls.ran i then i > 0 && EEnd? (ev bs (i - 1))
       else not (T.Collect? (fst (T.before_direct_s (calls.pf i) nyb s (sz + 1))))
     | _ -> true)
  else true

let al_ok (i: nat)
  : Lemma (requires i < 19 /\ L.length bs == 19 /\ (EMinor? (ev bs i) \/ EAlloc? (ev bs i)))
          (ensures alloc_at tc nb nyb bs i == al i /\
                   (EAlloc? (ev bs i) ==> direct_ok (y_ i) (ev bs i) == (al i > 0)))
  = pre_bs ();
    at_i i; at_i (i + 1);
    idle_step tc nb nyb bs i;
    if EAlloc? (ev bs i) then alloc_exact tc nb nyb bs i

let rec state_ok (i: nat)
  : Lemma (requires i <= 19)
          (ensures (bridge_at tc nb nyb bs calls i, own_words tc nb nyb bs calls i) == state_c i)
          (decreases i)
  = shape 0;
    if i > 0 then begin
      state_ok (i - 1);
      match ev bs (i - 1) with
      | EMinor -> al_ok (i - 1)
      | EAlloc _ _ _ -> al_ok (i - 1)
      | _ -> ()
    end

let own_last () : Lemma (L.length bs == 19 /\ own_minor bs 18)
  = shape 18;
    introduce exists (s: nat). 18 < s /\ s <= L.length bs /\ (s < L.length bs ==> ev bs s == EStart) /\
      (forall (u: nat). 18 <= u /\ u < s ==> ev bs u == EMinor)
    with 19 and ()

let calls_made_bs () : Lemma (calls_made tc nb nyb bs calls)
  = let aux (i: nat) : Lemma (i < L.length bs ==> call_ok tc nb nyb bs calls i)
      = if i < L.length bs then begin
          shape i;
          assert_nbe (all_below 19 call_b == true);
          all_below_elim 19 call_b;
          assert (call_b i == true);
          state_ok i;
          own_last ()
        end in
    C.forall_intro aux

/// Not trivial: the tests at 4, 13 and 14 do not fire, the one at 16 does.
let tests ()
  : Lemma (let d (i: nat) (o w: nat) = fst (T.before_direct_s o nyb (bridge_at tc nb nyb bs calls i) w) in
           d 4 200 4 == T.Tested /\ d 13 120 5 == T.Tested /\ d 14 120 5 == T.Tested /\
           (bridge_at tc nb nyb bs calls 16).T.due == false /\
           (bridge_at tc nb nyb bs calls 17).T.due == true)
  = state_ok 4; state_ok 13; state_ok 14; state_ok 16; state_ok 17;
    assert_nbe (let d (i: nat) (o w: nat) = fst (T.before_direct_s o nyb (fst (state_c i)) w) in
                d 4 200 4 == T.Tested /\ d 13 120 5 == T.Tested /\ d 14 120 5 == T.Tested /\
                (fst (state_c 16)).T.due == false /\ (fst (state_c 17)).T.due == true)

/// ---------------------------------------------------------------------------
/// Every hypothesis holds
/// ---------------------------------------------------------------------------

/// **The hypotheses of `bridge_trigger`**, with `marks_live` from the mark's
/// contract.
let witness_calls ()
  : Lemma (stw_pre tc nb nyb bs /\ nb <= T.w_max /\ mark_counter tc nb nyb bs calls /\
           calls_ok tc nb nyb bs calls /\ (forall (k: nat). 6 <= k ==> calls.pf k == 120))
  = pre_bs ();
    counter_bs ();
    counter_live tc nb nyb bs calls;
    calls_made_bs ()

let witness_trigger () : Lemma (trigger_rule tc nb nyb bs 6 120)
  = witness_calls ();
    bridge_trigger tc nb nyb bs 6 120 calls

let cycle_words () : Lemma (live_words (y_ 6) == 4 /\ freed_words tc nb nyb bs 6 11 == 21)
  = pre_bs (); cycles (); shape 6;
    at_i 6;
    assert_nbe (L.index ub 6 == 25);
    cycle_used tc nb nyb bs 6 11

let steady_bs () : Lemma (steady tc nb nyb bs 6 4 /\ direct_max bs 6 5)
  = cycle_words ();
    C.forall_intro shape

let first_within () : Lemma (A.within 120 nyb 5 4 21) = ()

/// **Those of `bridge_bound`**, at lv = 4 and d = 5, and Theorem 1 for the
/// run.
let witness_bound () : Lemma (bounded_after tc nb nyb bs 11 4 120 5)
  = pre_bs (); run_ok_bs (); stw_bs (); cycles (); cycle_words (); steady_bs (); witness_calls ();
    first_within ();
    bridge_bound tc nb nyb bs 6 11 4 120 5 calls
