/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.Trigger - the stop-the-world trigger: its state and its four
/// transitions, on numbers
/// ---------------------------------------------------------------------------
///
/// docs/pacing-trigger-design.md, section 1.  No heap, no run, no machine
/// words: `GC.Impl.Pacing` (to come) refines these functions in Pulse, and
/// GC.Spec.Pacing.Bridge folds them over a run.  All sizes are in words,
/// headers included; `o` is space_overhead, in percent.
///
/// The bridge calls
///   after_minor_s     after a minor collection that is not a collection's own
///   before_direct_s   before a direct allocation; `Collect` asks for a
///                     collection first
///   after_direct_s    after a direct allocation that succeeded
///   after_full_s      at the end of a stop-the-world collection
///
/// Proved:
///   quiet_not_fired   the test is `Arith.not_fired`, word for word
///   *_ok              each transition keeps `pst_ok`

module GC.Spec.Pacing.Trigger

module A = GC.Spec.Pacing.Arith

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The state
/// ---------------------------------------------------------------------------

type pst = {
  live: nat;     (* words the last collection marked *)
  since: nat;    (* words promoted or allocated directly since *)
  pending: nat;  (* direct words since the last test *)
  freed: nat;    (* words the last collection freed *)
  due: bool;     (* a test fired: collect at the next chance *)
  skip: nat;     (* the block whose allocation ran the last collection *)
  tested: bool;  (* the current direct allocation was tested *)
  fresh: bool    (* a collection has just ended *)
}

/// Before the first event.
let zero_s : pst =
  { live = 0; since = 0; pending = 0; freed = 0; due = false; skip = 0; tested = false; fresh = false }

/// The words in use, as the trigger counts them.
let used (s: pst) : nat = s.live + s.since

/// The largest heap, 2^54 words.
let w_max : nat = 18014398509481984

/// The ranges of the state, in a heap of `n` words.
let pst_ok (n: nat) (s: pst) : prop =
  n <= w_max /\ used s <= n /\ s.live + s.freed <= n /\ s.pending <= s.since /\ s.skip <= s.since

/// ---------------------------------------------------------------------------
/// The test
/// ---------------------------------------------------------------------------

/// The trigger does not fire with `w` more words.
let quiet (o: nat) (s: pst) (w: nat) : bool =
  375 * (100 + o) * (s.since + w)
    <= 375 * (100 + o) * s.skip + o * (100 + o) * s.live
       + 150 * o * (s.live + s.since + w + s.freed)

let quiet_not_fired (o: nat) (s: pst) (w: nat)
  : Lemma (quiet o s w == true <==>
           A.not_fired o s.skip s.live (s.live + s.since + w + s.freed) (s.since + w))
  = ()

/// ---------------------------------------------------------------------------
/// The transitions
/// ---------------------------------------------------------------------------

/// `p` words promoted; `advice` is the float test's answer, any `bool`.
let after_minor_s (o: nat) (s: pst) (p: nat) (advice: bool) : pst =
  { s with since = s.since + p; pending = 0; fresh = false;
           due = s.due || advice || not (quiet o s p) }

type decision =
  | Go       (* allocate: less than a nursery of direct words since the last test *)
  | Tested   (* allocate: the test did not fire *)
  | Collect  (* collect first *)

/// `w` words are about to be allocated directly; `ny` is the nursery.
let before_direct_s (o ny: nat) (s: pst) (w: nat) : decision & pst =
  let s0 = { s with tested = false; fresh = false } in
  if s.due then (Collect, s0)
  else if s.pending + w < ny then (Go, s0)
  else ((if quiet o s w then Tested else Collect), { s0 with pending = 0; tested = true })

let after_direct_s (s: pst) (w: nat) : pst =
  { s with since = s.since + w; skip = (if s.fresh then w else s.skip);
           pending = (if s.tested || s.fresh then s.pending else s.pending + w);
           tested = false; fresh = false }

/// `own` words promoted by the collection's own minor collection, `marked`
/// words marked.
let after_full_s (s: pst) (own marked: nat) : pst =
  let before = used s + own in
  { live = marked; freed = (if before > marked then before - marked else 0);
    since = 0; pending = 0; skip = 0; due = false; tested = false; fresh = true }

/// ---------------------------------------------------------------------------
/// The ranges are kept
/// ---------------------------------------------------------------------------

let zero_ok (n: nat) : Lemma (requires n <= w_max) (ensures pst_ok n zero_s) = ()

let after_minor_ok (n o: nat) (s: pst) (p: nat) (advice: bool)
  : Lemma (requires pst_ok n s /\ used s + p <= n) (ensures pst_ok n (after_minor_s o s p advice))
  = ()

let before_direct_ok (n o ny: nat) (s: pst) (w: nat)
  : Lemma (requires pst_ok n s) (ensures pst_ok n (snd (before_direct_s o ny s w)))
  = ()

let after_direct_ok (n: nat) (s: pst) (w: nat)
  : Lemma (requires pst_ok n s /\ used s + w <= n) (ensures pst_ok n (after_direct_s s w))
  = ()

let after_full_ok (n: nat) (s: pst) (own marked: nat)
  : Lemma (requires pst_ok n s /\ used s + own <= n /\ marked <= n)
          (ensures pst_ok n (after_full_s s own marked))
  = ()
