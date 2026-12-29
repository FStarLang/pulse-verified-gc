/// ---------------------------------------------------------------------------
/// GC.Spec.Top.PromoteRepOk - repeated roots change nothing when no
/// allocation fails, for any allocator
/// ---------------------------------------------------------------------------
///
/// Design doc §18, U3 (the table's repeats), for the pages marking step.
/// C's table, as akhil's barrier fills it, can hold a slot twice; the model
/// remembers it once.  `FFRepeat` shows for first-fit that the promotion on
/// the roots with repeats is the promotion on the roots once, using that
/// first-fit never makes room for a size it refused.  Here, for any
/// allocator (`Promote.tal`) and nothing about its refusals: along a root
/// loop in which no allocation failed (`Promote.Fail.fails_roots`), an
/// address once forwarded is `inert` (forwarded, or nothing to promote), so
/// forwarding it again does nothing and fails nothing.  So when the
/// promotion on `s` fails no allocation, neither does the one on `t`, and
/// they are the same (`promote_rep_ok`).  The code runs on `s`; when one of
/// its allocations fails it stops the run, so this is all it needs.

module GC.Spec.Top.PromoteRepOk

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.MinorHeap
module U64 = FStar.UInt64
module Seq = FStar.Seq
module P = GC.Spec.Pages.Promote
module PL = GC.Spec.Pages.Promote.Loop
module Fl = GC.Spec.Pages.Promote.Fail
module Fo = GC.Spec.Pages.Promote.Follow
module GP = GC.Gen.Promote
module Rp = GC.Spec.Top.FFRepeat

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// What the loop runs in: the promotion's weak context and its invariants.
let rctx (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (cs: P.gstate s) : prop =
  PL.ctx_w a ms g0 /\ PL.linv a ms g0 cs /\ PL.finv ms cs

/// Forwarding a block that is not infix does nothing.
let ninert (#s: Type0) (ms: minor_state) (cs: P.gstate s) (y: U64.t) : prop =
  ~(Seq.mem y (minor_objects ms)) \/ cs.P.fwd y <> 0UL \/ minor_wosize ms y == 0

/// **Forwarding an address does nothing.**
let inert (#s: Type0) (ms: minor_state) (cs: P.gstate s) (x: U64.t) : prop =
  cs.P.fwd x <> 0UL \/
  (~(is_infix_in_minor ms x) /\ ninert ms cs x) \/
  (is_infix_in_minor ms x /\
   (let p = infix_parent ms x in
    (cs.P.fwd p == 0UL /\ ninert ms cs p) \/
    (cs.P.fwd p <> 0UL /\ ~(U64.v x >= U64.v p /\ U64.v (cs.P.fwd p) + (U64.v x - U64.v p) < heap_size))))

/// ---------------------------------------------------------------------------
/// One step
/// ---------------------------------------------------------------------------

/// Forwarding a block that did not fail: it is forwarded after, or nothing
/// happened and it is `ninert`.
#push-options "--z3rlimit 40"
let normal_cases (#s: Type0) (a: P.tal s) (ms: minor_state) (cs: P.gstate s) (y: U64.t)
  : Lemma (requires ~(Fl.fails_normal a ms cs y))
          (ensures (let cs' = P.forward_normal a ms cs y in
                    cs'.P.fwd y <> 0UL \/ (cs' == cs /\ ninert ms cs y)))
  = ()
#pop-options

/// A `ninert` block's forwarding does nothing and fails nothing.
let normal_noop (#s: Type0) (a: P.tal s) (ms: minor_state) (cs: P.gstate s) (y: U64.t)
  : Lemma (requires ninert ms cs y)
          (ensures P.forward_normal a ms cs y == cs /\ ~(Fl.fails_normal a ms cs y))
  = ()

/// **An inert address's forwarding does nothing and fails nothing.**
#push-options "--z3rlimit 40"
let one_noop (#s: Type0) (a: P.tal s) (ms: minor_state) (cs: P.gstate s) (x: U64.t)
  : Lemma (requires inert ms cs x)
          (ensures P.forward_one a ms cs x == cs /\ Fl.fails_one a ms cs x == false)
  = if cs.P.fwd x <> 0UL then ()
    else if is_infix_in_minor ms x then begin
      let p = infix_parent ms x in
      if cs.P.fwd p = 0UL then normal_noop a ms cs p
    end
    else normal_noop a ms cs x
#pop-options

/// **After forwarding an address that did not fail, it is inert.**
#push-options "--z3rlimit 40"
let one_after (#s: Type0) (a: P.tal s) (ms: minor_state) (cs: P.gstate s) (x: U64.t)
  : Lemma (requires Fl.fails_one a ms cs x == false)
          (ensures inert ms (P.forward_one a ms cs x) x)
  = if cs.P.fwd x <> 0UL then ()
    else if is_infix_in_minor ms x then begin
      let p = infix_parent ms x in
      normal_cases a ms cs p
    end
    else normal_cases a ms cs x
#pop-options

/// A forwarding entry stays.
#push-options "--z3rlimit 40"
let fwd_keep (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (cs: P.gstate s) (y m: U64.t)
  : Lemma (requires rctx a ms g0 cs /\ cs.P.fwd m <> 0UL)
          (ensures (P.forward_one a ms cs y).P.fwd m == cs.P.fwd m)
  = if cs.P.fwd y <> 0UL then ()
    else if is_infix_in_minor ms y then begin
      let q = infix_parent ms y in
      PL.forward_normal_keeps_w a ms g0 cs q
    end
    else PL.forward_normal_keeps_w a ms g0 cs y
#pop-options

/// A block not forwarded and `ninert` stays not forwarded.
#push-options "--z3rlimit 40"
let fwd0_keep (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (cs: P.gstate s) (y p: U64.t)
  : Lemma (requires rctx a ms g0 cs /\ ninert ms cs p /\ cs.P.fwd p == 0UL /\ ~(is_infix_in_minor ms p))
          (ensures (P.forward_one a ms cs y).P.fwd p == 0UL)
  = if cs.P.fwd y <> 0UL then ()
    else if is_infix_in_minor ms y then begin
      let q = infix_parent ms y in
      if q = p then normal_noop a ms cs p
      else PL.forward_normal_keeps_w a ms g0 cs q
    end
    else if y = p then normal_noop a ms cs p
    else PL.forward_normal_keeps_w a ms g0 cs y
#pop-options

/// `ninert` stays.
let ninert_keep (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (cs: P.gstate s) (y z: U64.t)
  : Lemma (requires rctx a ms g0 cs /\ ninert ms cs z)
          (ensures ninert ms (P.forward_one a ms cs y) z)
  = if cs.P.fwd z <> 0UL then fwd_keep a ms g0 cs y z

/// **An inert address stays inert.**
#push-options "--z3rlimit 40"
let persist (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (cs: P.gstate s) (y x: U64.t)
  : Lemma (requires rctx a ms g0 cs /\ inert ms cs x /\ Fo.follow_ok ms x)
          (ensures inert ms (P.forward_one a ms cs y) x)
  = if cs.P.fwd x <> 0UL then fwd_keep a ms g0 cs y x
    else if is_infix_in_minor ms x then begin
      let p = infix_parent ms x in
      Fo.parent_facts_at ms x;
      if cs.P.fwd p = 0UL then begin
        fwd0_keep a ms g0 cs y p;
        ninert_keep a ms g0 cs y p
      end
      else fwd_keep a ms g0 cs y p
    end
    else ninert_keep a ms g0 cs y x
#pop-options

/// The step keeps the context.
let ctx_step (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (cs: P.gstate s) (y: U64.t)
  : Lemma (requires rctx a ms g0 cs /\ Fo.follow_ok ms y) (ensures rctx a ms g0 (P.forward_one a ms cs y))
  = PL.forward_one_keeps_w a ms g0 cs y

/// ---------------------------------------------------------------------------
/// The roots loop
/// ---------------------------------------------------------------------------

/// The loop over `r`, from the start, and whether it failed.
let frs (#s: Type0) (a: P.tal s) (ms: minor_state) (cs0: P.gstate s) (r: Seq.seq U64.t) : GTot (P.gstate s) =
  P.forward_roots a ms cs0 r 0

let fls (#s: Type0) (a: P.tal s) (ms: minor_state) (cs0: P.gstate s) (r: Seq.seq U64.t) : GTot bool =
  Fl.fails_roots a ms cs0 r 0

/// One more root.
#push-options "--fuel 2 --z3rlimit 40"
let rec fr_snoc (#s: Type0) (a: P.tal s) (ms: minor_state) (cs: P.gstate s) (r: Seq.seq U64.t) (x: U64.t) (i: nat)
  : Lemma (requires i <= Seq.length r)
          (ensures P.forward_roots a ms cs (Seq.snoc r x) i ==
                   P.forward_one a ms (P.forward_roots a ms cs r i) x /\
                   Fl.fails_roots a ms cs (Seq.snoc r x) i ==
                   (Fl.fails_roots a ms cs r i || Fl.fails_one a ms (P.forward_roots a ms cs r i) x))
          (decreases (Seq.length r - i))
  = if i = Seq.length r then ()
    else begin
      assert (Seq.index (Seq.snoc r x) i == Seq.index r i);
      fr_snoc a ms (P.forward_one a ms cs (Seq.index r i)) r x (i + 1)
    end

let fr_nil (#s: Type0) (a: P.tal s) (ms: minor_state) (cs: P.gstate s) (r: Seq.seq U64.t)
  : Lemma (requires Seq.length r == 0) (ensures frs a ms cs r == cs /\ fls a ms cs r == false)
  = ()
#pop-options

/// **When the loop over `r` fails nothing, it is the loop over `t`, which
/// fails nothing either**, and every root of `r` is inert at its end.
#push-options "--z3rlimit 40"
let rec rep_run (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (cs0: P.gstate s)
                (r t: Seq.seq U64.t) (d: Rp.rep r t)
  : Lemma (requires rctx a ms g0 cs0 /\ (forall (z: U64.t). Seq.mem z r ==> Fo.follow_ok ms z) /\
                    fls a ms cs0 r == false)
          (ensures frs a ms cs0 r == frs a ms cs0 t /\ fls a ms cs0 t == false /\ rctx a ms g0 (frs a ms cs0 r) /\
                   (forall (z: U64.t). Seq.mem z r ==> inert ms (frs a ms cs0 r) z))
          (decreases d)
  = match d with
    | Rp.RNil _ _ ->
      fr_nil a ms cs0 r;
      fr_nil a ms cs0 t;
      Seq.lemma_empty r;
      FStar.Classical.forall_intro GC.Spec.Top.PagesLive.mem_empty
    | Rp.RKeep #r1 #t1 d' x _ _ ->
      FStar.Classical.forall_intro (Rp.mem_snoc r1 x);
      fr_snoc a ms cs0 r1 x 0;
      fr_snoc a ms cs0 t1 x 0;
      rep_run a ms g0 cs0 r1 t1 d';
      let c = frs a ms cs0 r1 in
      ctx_step a ms g0 c x;
      let one (z: U64.t) : Lemma (requires Seq.mem z (Seq.snoc r1 x)) (ensures inert ms (P.forward_one a ms c x) z)
        = Rp.mem_snoc r1 x z;
          if z = x then one_after a ms c x else persist a ms g0 c x z in
      FStar.Classical.forall_intro (FStar.Classical.move_requires one)
    | Rp.RDrop #r1 #t1 d' x _ ->
      FStar.Classical.forall_intro (Rp.mem_snoc r1 x);
      fr_snoc a ms cs0 r1 x 0;
      rep_run a ms g0 cs0 r1 t1 d';
      let c = frs a ms cs0 r1 in
      one_noop a ms c x;
      let one (z: U64.t) : Lemma (requires Seq.mem z (Seq.snoc r1 x)) (ensures inert ms c z)
        = Rp.mem_snoc r1 x z in
      FStar.Classical.forall_intro (FStar.Classical.move_requires one)
#pop-options

/// The loop's start.
let start_ctx (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (st0: s)
  : Lemma (requires PL.ctx_w a ms g0 /\ a.P.inv g0 st0)
          (ensures rctx a ms g0 ({ P.major = g0; P.st = st0; P.fwd = GP.empty_forwarding; P.queue = Seq.empty }))
  = assert (PL.olds a g0 g0)

/// **When the promotion on `r` fails no allocation, neither does the one on
/// `t`, and they are the same.**
let promote_rep_ok (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (st0: s) (r t: Seq.seq U64.t) (d: Rp.rep r t)
  : Lemma (requires PL.ctx_w a ms g0 /\ a.P.inv g0 st0 /\
                    (forall (z: U64.t). Seq.mem z r ==> Fo.follow_ok ms z) /\
                    Fl.failed a ms g0 st0 r == false)
          (ensures P.promote a ms g0 st0 r == P.promote a ms g0 st0 t /\ Fl.failed a ms g0 st0 t == false)
  = let cs0 : P.gstate s = { P.major = g0; P.st = st0; P.fwd = GP.empty_forwarding; P.queue = Seq.empty } in
    start_ctx a ms g0 st0;
    rep_run a ms g0 cs0 r t d

/// ---------------------------------------------------------------------------
/// Failure, both ways
/// ---------------------------------------------------------------------------

/// **The loop over `r` fails exactly when the loop over `t` does**: up to
/// the first failure the two loops agree, and a repeat after it changes
/// nothing.
#push-options "--z3rlimit 40"
let rec rep_fls (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (cs0: P.gstate s)
                (r t: Seq.seq U64.t) (d: Rp.rep r t)
  : Lemma (requires rctx a ms g0 cs0 /\ (forall (z: U64.t). Seq.mem z r ==> Fo.follow_ok ms z))
          (ensures fls a ms cs0 r == fls a ms cs0 t)
          (decreases d)
  = match d with
    | Rp.RNil _ _ ->
      fr_nil a ms cs0 r;
      fr_nil a ms cs0 t
    | Rp.RKeep #r1 #t1 d' x _ _ ->
      FStar.Classical.forall_intro (Rp.mem_snoc r1 x);
      fr_snoc a ms cs0 r1 x 0;
      fr_snoc a ms cs0 t1 x 0;
      rep_fls a ms g0 cs0 r1 t1 d';
      if not (fls a ms cs0 r1) then rep_run a ms g0 cs0 r1 t1 d'
    | Rp.RDrop #r1 #t1 d' x _ ->
      FStar.Classical.forall_intro (Rp.mem_snoc r1 x);
      fr_snoc a ms cs0 r1 x 0;
      rep_fls a ms g0 cs0 r1 t1 d';
      if not (fls a ms cs0 r1) then begin
        rep_run a ms g0 cs0 r1 t1 d';
        one_noop a ms (frs a ms cs0 r1) x
      end
#pop-options

/// **The promotion on `r` fails exactly when the one on `t` does.**
let promote_rep_failed (#s: Type0) (a: P.tal s) (ms: minor_state) (g0: heap) (st0: s) (r t: Seq.seq U64.t) (d: Rp.rep r t)
  : Lemma (requires PL.ctx_w a ms g0 /\ a.P.inv g0 st0 /\
                    (forall (z: U64.t). Seq.mem z r ==> Fo.follow_ok ms z))
          (ensures Fl.failed a ms g0 st0 r == Fl.failed a ms g0 st0 t)
  = let cs0 : P.gstate s = { P.major = g0; P.st = st0; P.fwd = GP.empty_forwarding; P.queue = Seq.empty } in
    start_ctx a ms g0 st0;
    rep_fls a ms g0 cs0 r t d;
    if not (fls a ms cs0 r) then rep_run a ms g0 cs0 r t d
