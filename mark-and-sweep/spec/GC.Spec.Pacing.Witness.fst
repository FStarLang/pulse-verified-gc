/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.Witness - Theorem 1 is not vacuous: a run that satisfies
/// every hypothesis of `GC.Spec.Pacing.Steady.steady_bound_local`
/// ---------------------------------------------------------------------------
///
/// The collector is the toy `tc` (GC.Spec.Top.ToyComps), whose contracts are
/// all proved.  Heap of 48 words, nursery ny = 2, o = 120 (OCaml's default),
/// lv = 4, d = 5.  The run `es`, 36 events, words with headers:
///
///   0-4    A (2 words, the root), B (2 words, A.0 = B), 21 words dropped
///   5-12   cycle 1: 25 words in use, 4 live, frees 21
///   13-15  three direct blocks of 5 words; here the trigger has not fired,
///          with 15 words allocated (at 16 it would have)
///   16-20  a nursery of direct words, and two promotions of a full nursery
///   21     all but A and B dropped
///   22-35  cycle 2: 25 words in use, 4 live, frees 21
///
/// The bound is lv * (1 + k*x) + e = 25.01..., and 25 words are in use when
/// cycle 2 starts: the run reaches it, to the word (`bound_reached`).
///
/// How it is checked: `checked` runs the events and tests a decidable
/// condition at each, and the words in use; it is computed once
/// (`run_checked`).  A minor collection's live set is classical, so it does
/// not compute: `sstep` is `step` with that set given, and `minor_step`
/// proves them equal.

module GC.Spec.Pacing.Witness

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
module L = FStar.List.Tot
module C = FStar.Classical
module T = FStar.Tactics.V2
module A = GC.Spec.Pacing.Arith

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The run
/// ---------------------------------------------------------------------------

let nw : nat = 48
let nyw : nat = 2

let rec ints (k: nat) : list value = if k = 0 then [] else VInt 0 :: ints (k - 1)

/// A direct allocation of `sz + 1` words.
let block (sz: size_t) : event = EAlloc sz 0 (ints sz)
let young : event = EYoungAlloc 1 0 [VInt 0]
let only_a : event = ERoots [VPtr (Major 0)]

let es : list event = [
  block 1; block 1; EWrite (Major 0) 0 (VPtr (Major 2)); block 20; only_a;       (* 0-4 *)
  EStart; ESlice scan_a; ESlice scan_b; EHandover; ESweep; ESweep; ESweep; EEnd;  (* 5-12 *)
  block 4; block 4; block 4;                                                      (* 13-15 *)
  block 1; young; EMinor; young; EMinor;                                          (* 16-20 *)
  only_a;                                                                         (* 21 *)
  EStart; ESlice scan_a; ESlice scan_b; EHandover;                                (* 22-25 *)
  ESweep; ESweep; ESweep; ESweep; ESweep; ESweep; ESweep; ESweep; ESweep; EEnd    (* 26-35 *)
]

/// The words in use before each event, and at the end.
let us : list nat = [
  0; 2; 4; 4; 25;
  25; 25; 25; 25; 25; 25; 25; 4;
  4; 9; 14;
  19; 21; 21; 23; 23;
  25;
  25; 25; 25; 25;
  25; 25; 25; 25; 20; 15; 10; 8; 6; 4;
  4
]

let us_at (i: nat) : nat = if i < L.length us then L.index us i else 0

let x_ (i: nat) : GTot (config tc) = at tc nw nyw es i

/// ---------------------------------------------------------------------------
/// The minor collection, with its live set given
/// ---------------------------------------------------------------------------

let collect_of (ph: phase tprog) (st: tstate) (w: world) (ys: list nat) : GTot (minor_result mheap tk toy) =
  match pfold ph w.maj st w.yng (fun _ -> None) ys with
  | None -> OutOfRoom
  | Some (h1, st1, fwd) -> Done (forward st1 h1 w.yng fwd) st1 (L.map (fwdv w.yng fwd) w.roots) fwd

let after_minor (x: config tc) (r: minor_result mheap tk toy) : GTot (config tc) =
  match r with
  | OutOfRoom -> { x with stopped = true }
  | Done h' st' roots' fwd ->
    { x with w = { cmaj = h'; cyng = tc.r.yreset x.w.cyng; croots = roots'; crem = [] };
             ast = st';
             allocd = (fun p -> x.allocd p \/ (exists (o: nat). fwd o == Some p)) }

/// One young block, at 0, held by a root.
let one_young (w: world) : bool =
  w.yng.size = 2 && is_block w.yng 0 && not (is_block w.yng 1) && yroot_b w.yng w.roots 0

let root_live (w: world) (o: nat)
  : Lemma (requires yroot_b w.yng w.roots o == true) (ensures minor_live w o)
  = yroot_b_mem w.yng w.roots o;
    let a = FStar.IndefiniteDescription.indefinite_description_ghost nat
              (fun a -> L.memP (VPtr (Young a)) w.roots /\ resolve w.yng a == Some o) in
    let r : mlive w o = LRoot o a () in ()

#push-options "--fuel 3"
let one_live (w: world)
  : Lemma (requires one_young w == true) (ensures live_list w w.yng.size == [0])
  = root_live w 0
#pop-options

let collect_eq (ph: phase tprog) (st: tstate) (w: world)
  : Lemma (tcollect ph st w == collect_of ph st w (live_list w w.yng.size))
  = assert (tcollect ph st w == collect_of ph st w (live_list w w.yng.size))
      by (T.norm [delta_only [`%tcollect; `%collect_of]; zeta; iota]; T.trefl ())

let step_eq (x: config tc)
  : Lemma (step tc x EMinor == after_minor x (tcollect x.ph x.ast (wo x)))
  = assert (step tc x EMinor == after_minor x (tcollect x.ph x.ast (wo x)))
      by (T.norm [delta_only [`%step; `%after_minor; `%tc; `%tminor; `%tcollect_c; `%wo;
                              `%Mkcomps?.n; `%Mkcomps?.r; `%Mkminor?.collect]; zeta; iota]; T.trefl ())

/// `step`, computable.
let sstep (x: config tc) (e: event) : GTot (config tc) =
  if EMinor? e then after_minor x (collect_of x.ph x.ast (wo x) [0]) else step tc x e

let minor_step (x: config tc)
  : Lemma (requires one_young (wo x) == true) (ensures step tc x EMinor == sstep x EMinor)
  = step_eq x;
    collect_eq x.ph x.ast (wo x);
    one_live (wo x)

/// ---------------------------------------------------------------------------
/// Live words when a collection starts: A and B
/// ---------------------------------------------------------------------------

let ab (h: mheap) (o: nat) : nat = if o = 0 || o = 2 then wz_of h o + 1 else 0

/// A is a root, A points to B, nothing else is reachable, and the two take
/// 4 words.
let live_b (w: world) : GTot bool =
  w.maj.size = nw && is_block w.maj 0 && is_block w.maj 2 &&
  root_b w.maj w.roots 0 && edge_b w.maj 0 2 &&
  all_below nw (in02 (outside_b w)) &&
  all_below nw (in02 (edge_b w.maj 0)) && all_below nw (in02 (edge_b w.maj 2)) &&
  sum nw (ab w.maj) = 4

let a_or_b (o: nat) : prop = o == 0 \/ o == 2

/// A reference is to a block, so below the heap's size.
let outside_in (w: world) (x: nat)
  : Lemma (requires live_b w == true /\ outside_ref w x) (ensures a_or_b x)
  = outside_b_iff w x;
    all_below_elim nw (in02 (outside_b w));
    assert (x < nw)

let edge_in (w: world) (x x': nat)
  : Lemma (requires live_b w == true /\ a_or_b x /\ major_edge w.maj x x') (ensures a_or_b x')
  = edge_b_iff w.maj x x';
    all_below_elim nw (in02 (edge_b w.maj x));
    assert (x' < nw)

let reach_b (w: world)
  : Lemma (requires reachable w 0 /\ major_edge w.maj 0 2) (ensures reachable w 2)
  = eliminate exists (r: reach w 0). True
    with (let r2 : reach w 2 = RStep 0 2 r () in ())

let reach_ab (w: world) (o: nat)
  : Lemma (requires live_b w == true) (ensures reachable w o <==> a_or_b o)
  = reach_by_root w 0;
    edge_b_iff w.maj 0 2;
    reach_b w;
    C.forall_intro (C.move_requires (outside_in w));
    C.forall_intro_2 (C.move_requires_2 (edge_in w));
    C.move_requires (not_reachable w a_or_b) o;
    assert (o == 0 ==> reachable w o);
    assert (o == 2 ==> reachable w o)

let live_four (x: config tc)
  : Lemma (requires live_b (wo x) == true) (ensures live_words x == 4)
  = tc_vw x;
    C.forall_intro (C.move_requires (reach_ab (wo x)));
    sum_ext nw (live_at x) (ab (wo x).maj)

/// ---------------------------------------------------------------------------
/// The check at one step
/// ---------------------------------------------------------------------------

/// The toy's words in use, computed.
let used_c_at (x: config tc) (o: nat) : GTot nat =
  if in_use toy x.ast x.w.cmaj x.w.cmaj o then wz_of x.w.cmaj o + 1 else 0
let used_c (x: config tc) : GTot nat = sum x.w.cmaj.size (used_c_at x)

let used_eq (x: config tc) : Lemma (used_words x == used_c x)
  = tc_vw x;
    sum_ext x.w.cmaj.size (used_at x) (used_c_at x)

let step_b (x: config tc) (e: event) : GTot bool =
  not x.stopped &&
  (match e with
   | EWrite (Major o) i (VPtr (Major a)) ->
     Idle? x.ph && is_block (wo x).maj o && root_b (wo x).maj (wo x).roots o && i < wz_of (wo x).maj o &&
     tag_of (wo x).maj o <> closure_tag && major_ok_b (wo x) a
   | ERoots rs -> Idle? x.ph && roots_ok_b (wo x) rs
   | EYoungAlloc sz tag vs ->
     Idle? x.ph && Some? (tyalloc x.w.cyng sz tag vs) && tag <> infix_tag && L.length vs = sz &&
     L.for_all VInt? vs
   | EMinor -> one_young (wo x)
   | EStart -> Idle? x.ph && live_b (wo x)
   | _ -> simple_b Sequential x e)

let young_ints_ok (x: config tc) (sz: size_t) (tag: tag_t) (vs: list value)
  : Lemma (requires step_b x (EYoungAlloc sz tag vs) == true)
          (ensures (let e = EYoungAlloc sz tag vs in enabled tc x e /\ style_ok Sequential x e /\ mutator_ok x e))
  = let f (i: nat) : Lemma (i < L.length vs ==> value_ok (wo x) (L.index vs i))
      = if i < L.length vs then for_all_vint vs i in
    C.forall_intro f;
    tc_storable vs;
    mutator_of x (EYoungAlloc sz tag vs)

let step_b_ok (x: config tc) (e: event)
  : Lemma (requires step_b x e == true)
          (ensures enabled tc x e /\ style_ok Sequential x e /\ mutator_ok x e /\ step tc x e == sstep x e /\
                   (EStart? e ==> live_words x == 4))
  = match e with
    | EWrite (Major o) i (VPtr (Major a)) -> write_major_ok Sequential x o i (VPtr (Major a))
    | ERoots rs -> roots_step_ok Sequential x rs
    | EYoungAlloc sz tag vs -> young_ints_ok x sz tag vs
    | EMinor -> simple_ok Sequential x e; minor_step x
    | EStart -> simple_ok Sequential x e; live_four x
    | _ -> simple_ok Sequential x e

/// ---------------------------------------------------------------------------
/// The check of the run
/// ---------------------------------------------------------------------------

let rec checked (x: config tc) (l: list event) (u: list nat) : GTot bool (decreases l) =
  match l, u with
  | [], [n] -> used_c x = n
  | e :: tl, n :: u' -> used_c x = n && step_b x e && checked (sstep x e) tl u'
  | _ -> false

#push-options "--fuel 2"
let rec checked_at (x: config tc) (l: list event) (u: list nat) (i: nat)
  : Lemma (requires checked x l u == true /\ i <= L.length l)
          (ensures L.length u == L.length l + 1 /\
                   used_words (exec tc x (take i l)) == L.index u i /\
                   (i < L.length l ==> step_b (exec tc x (take i l)) (L.index l i) == true))
          (decreases l)
  = used_eq x;
    match l, u with
    | [], _ -> ()
    | e :: tl, _ :: u' ->
      step_b_ok x e;
      if i = 0 then checked_at (sstep x e) tl u' 0
      else checked_at (sstep x e) tl u' (i - 1)
#pop-options

let run_checked () : Lemma (checked (init_config tc nw nyw) es us == true)
  = assert_nbe (checked (init_config tc nw nyw) es us == true)

let step_ok_w (i: nat) : prop =
  i < L.length es /\ enabled tc (x_ i) (ev es i) /\ style_ok Sequential (x_ i) (ev es i) /\
  mutator_ok (x_ i) (ev es i)

/// Every event of the run passes, with the words in use as listed.
let at_i (i: nat)
  : Lemma (requires i <= L.length es)
          (ensures L.length us == L.length es + 1 /\ used_words (x_ i) == us_at i /\
                   (i < L.length es ==>
                      step_ok_w i /\ (EStart? (ev es i) ==> live_words (x_ i) == 4)))
  = run_checked ();
    checked_at (init_config tc nw nyw) es us i;
    if i < L.length es then step_b_ok (x_ i) (ev es i)

let run_ok_es () : Lemma (run_ok tc Sequential nw nyw es)
  = C.forall_intro (C.move_requires at_i);
    tc_sizes nw nyw

/// ---------------------------------------------------------------------------
/// The shape of the run
/// ---------------------------------------------------------------------------

/// Which event is where, and the sizes of the direct allocations.
let shape_at (i: nat) : bool =
  if i < L.length es then
    (let e = ev es i in
     EStart? e = (i = 5 || i = 22) && EEnd? e = (i = 12 || i = 35) && EMinor? e = (i = 18 || i = 20) &&
     (match e with
      | EAlloc sz _ _ -> i < 5 || (i >= 13 && i < 16 && sz = 4) || (i = 16 && sz = 1)
      | _ -> i < 13 || i > 16))
  else true

let shape (i: nat)
  : Lemma (L.length es == 36 /\ (i < 36 ==> shape_at i == true))
  = assert_nbe (L.length es == 36);
    assert_nbe (all_below 36 shape_at == true);
    all_below_elim 36 shape_at

let stw_es () : Lemma (stw_shape es)
  = C.forall_intro shape

/// The two cycles.
let first_cycle () : Lemma (is_cycle es 5 12 /\ is_cycle es 22 35)
  = C.forall_intro shape

let cycles (s j: nat)
  : Lemma (requires is_cycle es s j) (ensures (s == 5 /\ j == 12) \/ (s == 22 /\ j == 35))
  = shape s; shape j; shape 12; shape 22

/// ---------------------------------------------------------------------------
/// The program and the trigger
/// ---------------------------------------------------------------------------

let steady_es () : Lemma (steady tc nw nyw es 5 4)
  = C.forall_intro (C.move_requires at_i)

let direct_max_es () : Lemma (direct_max es 5 5)
  = C.forall_intro shape

let pre_es () : Lemma (faithful tc.r /\ run_hyps tc nw nyw es /\ stw_pre tc nw nyw es)
  = toy_components_ok ();
    run_hyps_of_ok nw nyw es;
    run_ok_es ();
    stw_es ();
    stw_pre_local tc nw nyw es

/// The words in use, at the points the proof reads.
let used_at_points ()
  : Lemma (used_words (x_ 5) == 25 /\ used_words (x_ 13) == 4 /\ used_words (x_ 14) == 9 /\
           used_words (x_ 15) == 14 /\ used_words (x_ 16) == 19 /\ used_words (x_ 22) == 25)
  = shape 0;
    at_i 5; at_i 13; at_i 14; at_i 15; at_i 16; at_i 22;
    assert_nbe (us_at 5 == 25 /\ us_at 13 == 4 /\ us_at 14 == 9 /\
                us_at 15 == 14 /\ us_at 16 == 19 /\ us_at 22 == 25)

/// Cycle 1 frees 21 words, and the direct allocation after it is 5 words.
let first_freed ()
  : Lemma (live_words (x_ 5) == 4 /\ freed_words tc nw nyw es 5 12 == 21 /\ runner tc nw nyw es 12 == 5)
  = pre_es (); first_cycle (); used_at_points ();
    shape 5; shape 13;
    at_i 5;
    cycle_used tc nw nyw es 5 12;
    idle_step tc nw nyw es 13

/// No cycle starts between the two.
let no_start_between (t: nat)
  : Lemma (requires t <= 22) (ensures no_start es 13 t)
  = C.forall_intro shape

/// The words allocated since cycle 1.
let since_words (t: nat)
  : Lemma (requires 13 <= t /\ t <= 22)
          (ensures used_words (x_ t) == 4 + alloc_words tc nw nyw es 13 t)
  = pre_es (); first_cycle (); first_freed ();
    shape 0;
    no_start_between t;
    cycle_used tc nw nyw es 5 12;
    between tc nw nyw es 13 t

let since_first (t: nat)
  : Lemma (requires 13 <= t /\ t <= 16) (ensures alloc_words tc nw nyw es 13 t == 5 * (t - 13))
  = since_words t;
    used_at_points ()

/// After 16: one direct block of 2 words, and two minor collections.
let rec direct_after (i: nat)
  : Lemma (requires 16 <= i /\ i <= 22)
          (ensures direct_words tc nw nyw es 16 i <= (if i = 16 then 0 else 2)) (decreases i)
  = if i > 16 then begin
      direct_after (i - 1);
      shape (i - 1);
      if i = 17 then begin pre_es (); direct_alloc tc nw nyw es 16 end
    end

let rec promotions_after (i: nat)
  : Lemma (requires 16 <= i /\ i <= 22)
          (ensures promotions tc nw nyw es 16 i <= (if i <= 18 then 0 else if i <= 20 then 1 else 2))
          (decreases i)
  = if i > 16 then begin promotions_after (i - 1); shape (i - 1) end

/// The last test that did not fire: now, or at 16.
let quiet_first (i: nat)
  : Lemma (requires 13 <= i /\ i <= 22)
          (ensures quiet_since tc nw nyw es 120 5 12 i (if i <= 16 then i else 16))
  = first_freed ();
    since_first (if i <= 16 then i else 16);
    if i > 16 then begin direct_after i; promotions_after i end

let quiet_last () : Lemma (quiet_since tc nw nyw es 120 22 35 36 36) = ()

let trigger_es () : Lemma (trigger_rule tc nw nyw es 5 120)
  = let aux (s1 j1 i: nat)
      : Lemma (requires 5 <= s1 /\ is_cycle es s1 j1 /\ j1 < i /\ i <= L.length es /\ no_start es (j1 + 1) i)
              (ensures exists (t: nat). quiet_since tc nw nyw es 120 s1 j1 i t)
      = cycles s1 j1; shape 22;
        if s1 = 5 then quiet_first i else quiet_last () in
    C.forall_intro_3 (C.move_requires_3 aux)

/// ---------------------------------------------------------------------------
/// Every hypothesis holds, and the bound is reached
/// ---------------------------------------------------------------------------

let first_within () : Lemma (A.within 120 nyw 5 4 (freed_words tc nw nyw es 5 12))
  = first_freed ()

/// **The hypotheses of `steady_bound_local`**, at o = 120, ny = 2, d = 5,
/// lv = 4, from cycle 1 on.
let witness_hyps ()
  : Lemma (faithful tc.r /\ run_hyps tc nw nyw es /\
           run_ok tc Sequential nw nyw es /\ stw_shape es /\
           is_cycle es 5 12 /\ steady tc nw nyw es 5 4 /\ direct_max es 5 5 /\
           trigger_rule tc nw nyw es 5 120 /\
           A.within 120 nyw 5 4 (freed_words tc nw nyw es 5 12))
  = pre_es (); run_ok_es (); stw_es (); first_cycle (); steady_es (); direct_max_es (); trigger_es ();
    first_within ()

/// **Theorem 1 applied to the run.**
let witness_bound () : Lemma (bounded_after tc nw nyw es 12 4 120 5)
  = witness_hyps ();
    steady_bound_local tc nw nyw es 5 12 4 120 5

let us_low (i: nat) : bool = us_at i <= 25

let bound_is_25 () : Lemma (A.used_bound 120 nyw 5 4 25 /\ ~(A.used_bound 120 nyw 5 4 26)) = ()

let most_used (i: nat)
  : Lemma (requires i <= L.length es) (ensures used_words (x_ i) <= 25)
  = shape 0;
    assert_nbe (all_below 37 us_low == true);
    all_below_elim 37 us_low;
    at_i i

/// **The bound is reached**: at 22, where cycle 2 starts, 25 words are in
/// use, the most in the run, and the bound does not allow 26.
let bound_reached ()
  : Lemma (used_words (x_ 22) == 25 /\ (forall (i: nat). i <= L.length es ==> used_words (x_ i) <= 25) /\
           A.used_bound 120 nyw 5 4 25 /\ ~(A.used_bound 120 nyw 5 4 26))
  = used_at_points ();
    C.forall_intro (C.move_requires most_used);
    bound_is_25 ()
