/// ---------------------------------------------------------------------------
/// GC.Spec.Top.FFStop - a failed first-fit promotion leaves the closure
/// open: the model's `OutOfRoom`
/// ---------------------------------------------------------------------------
///
/// Design doc §18.17.  The first-fit model's `EMinor` is `OutOfRoom` exactly
/// when the promotion leaves an object it attempted unforwarded
/// (`FFMinor.closure` fails).  Here: when an allocation of the promotion
/// failed (`Promote.Fail.failed`), the closure fails.
///
/// The refused object is `stuck`: a nursery object, not infix, with a body,
/// not forwarded, and no blue block of its size in the major heap
/// (`FFNoGrow.nofit`).  A stuck object stays stuck at every later step of
/// the loops (`stuck_one`): first-fit never makes a blue block of a refused
/// size (`FFRepeat.nofit_keep`), so its forwarding is refused again
/// (`FFRepeat.fwd0_keep`).  The address whose forwarding failed, a root or a
/// field of a queued object, resolves to the stuck object, so at the end of
/// the promotion it is not covered (`stuck_uncovered`), and the closure
/// fails (`promote_fail`).
///
/// At the code's run (`CodeFF`, `CodeFFOwn`): when our collection reports a
/// failed allocation, the model's `EMinor` is `OutOfRoom` and the run one
/// event longer has stopped (`own_stop`); a stopped run is a run, so the end
/// theorems hold of it (`stopped_end`).

module GC.Spec.Top.FFStop

open FStar.Seq
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Spec.Top.Word
open GC.Spec.Top.Run
module U64 = FStar.UInt64
module Seq = FStar.Seq
module L = FStar.List.Tot
module T = GC.Spec.Top.Iface
module P = GC.Spec.Pages.Promote
module PL = GC.Spec.Pages.Promote.Loop
module Fl = GC.Spec.Pages.Promote.Fail
module Fo = GC.Spec.Pages.Promote.Follow
module GP = GC.Gen.Promote
module NG = GC.Spec.Top.FFNoGrow
module FW = GC.Spec.Top.FFWrite
module FFP = GC.Spec.Top.FFPromote
module Rp = GC.Spec.Top.FFRepeat
module PR = GC.Spec.Top.PromoteRun
module BM = GC.Spec.Top.ByteMark
module FM = GC.Spec.Top.FFMinor
module CF = GC.Spec.Top.CodeFF
module CR = GC.Spec.Top.CodeRun
module CE = GC.Spec.Top.CodeEnd
module FMi = GC.Spec.Top.CodeFFMinor
module Own = GC.Spec.Top.CodeFFOwn
module Gl = GC.Spec.Top.CodeFFGlue

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

let tl (ph: T.phase U64.t) : P.tal U64.t = Rp.tl ph

/// The loop's context (`FFRepeat.rctx`), hidden: the loops below use only
/// the facts given by the lemmas after it.
[@@"opaque_to_smt"]
let rc (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) : prop = Rp.rctx ph ms g0 cs

let rc_rctx (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t)
  : Lemma (requires rc ph ms g0 cs) (ensures Rp.rctx ph ms g0 cs)
  = reveal_opaque (`%rc) (rc ph ms g0 cs)

let rc_intro (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t)
  : Lemma (requires Rp.rctx ph ms g0 cs) (ensures rc ph ms g0 cs)
  = reveal_opaque (`%rc) (rc ph ms g0 cs)

/// The nursery is well formed.
let rc_wf (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t)
  : Lemma (requires rc ph ms g0 cs) (ensures minor_wf ms)
  = rc_rctx ph ms g0 cs

/// A scanned field is followed safely.
let rc_fields (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) (parent: U64.t) (j: nat)
  : Lemma (requires rc ph ms g0 cs /\ Seq.mem parent (minor_objects ms) /\ j < minor_scan_wosize ms parent)
          (ensures Fo.follow_ok ms (to_minor_offset (minor_read_field ms parent j)))
  = rc_rctx ph ms g0 cs;
    Fo.fields_follow_elim ms parent j

/// A queued object is a nursery object.
let rc_q (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) (sc: nat)
  : Lemma (requires rc ph ms g0 cs /\ sc < Seq.length cs.P.queue)
          (ensures Seq.mem (Seq.index cs.P.queue sc) (minor_objects ms))
  = rc_rctx ph ms g0 cs

/// ---------------------------------------------------------------------------
/// A refused object
/// ---------------------------------------------------------------------------

/// **Stuck**: a nursery object with a body, not infix, not forwarded, and
/// no blue block of its size.
[@@"opaque_to_smt"]
let stuck (ms: minor_state) (cs: P.gstate U64.t) (p: U64.t) : prop =
  Seq.mem p (minor_objects ms) /\ ~(is_infix_in_minor ms p) /\ minor_wosize ms p > 0 /\
  cs.P.fwd p == 0UL /\ NG.nofit cs.P.major (minor_wosize ms p)

/// A stuck object stays stuck.
let stuck_one (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) (y p: U64.t)
  : Lemma (requires rc ph ms g0 cs /\ stuck ms cs p)
          (ensures stuck ms (P.forward_one (tl ph) ms cs y) p)
  = reveal_opaque (`%stuck) (stuck ms cs p);
    reveal_opaque (`%stuck) (stuck ms (P.forward_one (tl ph) ms cs y) p);
    rc_rctx ph ms g0 cs;
    Rp.fwd0_keep ph ms g0 cs y p;
    Rp.nofit_keep ph ms g0 cs y (minor_wosize ms p)

/// An address resolving to a stuck object is not covered.
let stuck_uncovered (ms: minor_state) (cs: P.gstate U64.t) (x: U64.t)
  : Lemma (requires stuck ms cs (resolve_minor ms x)) (ensures ~(PR.covered ms cs x))
  = reveal_opaque (`%stuck) (stuck ms cs (resolve_minor ms x));
    PR.covered_def ms cs x

/// ---------------------------------------------------------------------------
/// What a step keeps
/// ---------------------------------------------------------------------------

/// The queue extended, every stuck object still stuck.
let keeps (ms: minor_state) (cs cs': P.gstate U64.t) : prop =
  PR.extends cs.P.queue cs'.P.queue /\ (forall (p: U64.t). stuck ms cs p ==> stuck ms cs' p)

let keeps_refl (ms: minor_state) (cs: P.gstate U64.t) : Lemma (keeps ms cs cs) = ()

let keeps_trans (ms: minor_state) (cs1 cs2 cs3: P.gstate U64.t)
  : Lemma (requires keeps ms cs1 cs2 /\ keeps ms cs2 cs3) (ensures keeps ms cs1 cs3) = ()

/// The queue only grows.
let normal_q (ph: T.phase U64.t) (ms: minor_state) (cs: P.gstate U64.t) (y: U64.t)
  : Lemma (PR.extends cs.P.queue (P.forward_normal (tl ph) ms cs y).P.queue)
  = ()

let one_q (ph: T.phase U64.t) (ms: minor_state) (cs: P.gstate U64.t) (y: U64.t)
  : Lemma (PR.extends cs.P.queue (P.forward_one (tl ph) ms cs y).P.queue)
  = if cs.P.fwd y <> 0UL then ()
    else if is_infix_in_minor ms y then normal_q ph ms cs (infix_parent ms y)
    else normal_q ph ms cs y

/// **One step keeps the context, the queue and the stuck objects.**
let one_keeps (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) (y: U64.t)
  : Lemma (requires rc ph ms g0 cs /\ Fo.follow_ok ms y)
          (ensures (let cs' = P.forward_one (tl ph) ms cs y in rc ph ms g0 cs' /\ keeps ms cs cs'))
  = rc_rctx ph ms g0 cs;
    Rp.ctx_step ph ms g0 cs y;
    rc_intro ph ms g0 (P.forward_one (tl ph) ms cs y);
    one_q ph ms cs y;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (stuck_one ph ms g0 cs y))

/// ---------------------------------------------------------------------------
/// The loops keep them
/// ---------------------------------------------------------------------------

#push-options "--fuel 1"
let rec fields_keeps (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t)
                     (parent: U64.t) (idx wz: nat)
  : Lemma (requires rc ph ms g0 cs /\ Seq.mem parent (minor_objects ms) /\ wz <= minor_scan_wosize ms parent)
          (ensures (let cs' = P.forward_fields (tl ph) ms cs parent idx wz in
                    rc ph ms g0 cs' /\ keeps ms cs cs'))
          (decreases (if idx >= wz then 0 else wz - idx))
  = if idx >= wz then ()
    else begin
      let fv = to_minor_offset (minor_read_field ms parent idx) in
      rc_fields ph ms g0 cs parent idx;
      one_keeps ph ms g0 cs fv;
      let cs1 = P.forward_one (tl ph) ms cs fv in
      fields_keeps ph ms g0 cs1 parent (idx + 1) wz;
      keeps_trans ms cs cs1 (P.forward_fields (tl ph) ms cs1 parent (idx + 1) wz)
    end

let rec roots_keeps (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t)
                    (roots: seq U64.t) (idx: nat)
  : Lemma (requires rc ph ms g0 cs /\ Fo.roots_follow ms roots)
          (ensures (let cs' = P.forward_roots (tl ph) ms cs roots idx in
                    rc ph ms g0 cs' /\ keeps ms cs cs'))
          (decreases (if idx >= Seq.length roots then 0 else Seq.length roots - idx))
  = if idx >= Seq.length roots then ()
    else begin
      let y = Seq.index roots idx in
      one_keeps ph ms g0 cs y;
      let cs1 = P.forward_one (tl ph) ms cs y in
      roots_keeps ph ms g0 cs1 roots (idx + 1);
      keeps_trans ms cs cs1 (P.forward_roots (tl ph) ms cs1 roots (idx + 1))
    end

let rec scan_keeps (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) (sc fuel: nat)
  : Lemma (requires rc ph ms g0 cs)
          (ensures (let cs' = P.scan (tl ph) ms cs sc fuel in rc ph ms g0 cs' /\ keeps ms cs cs'))
          (decreases fuel)
  = if fuel = 0 then ()
    else if sc >= Seq.length cs.P.queue then ()
    else begin
      let f1 : nat = fuel - 1 in
      let obj = Seq.index cs.P.queue sc in
      let wz = minor_scan_wosize ms obj in
      rc_q ph ms g0 cs sc;
      fields_keeps ph ms g0 cs obj 0 wz;
      let cs1 = P.forward_fields (tl ph) ms cs obj 0 wz in
      scan_keeps ph ms g0 cs1 (sc + 1) f1;
      keeps_trans ms cs cs1 (P.scan (tl ph) ms cs1 (sc + 1) f1)
    end
#pop-options

/// ---------------------------------------------------------------------------
/// A failed step leaves a stuck object
/// ---------------------------------------------------------------------------

/// A refused allocation: the object is stuck, the state unchanged.
#push-options "--z3rlimit 40"
let normal_fail (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) (p: U64.t)
  : Lemma (requires rc ph ms g0 cs /\ ~(is_infix_in_minor ms p) /\ Fl.fails_normal (tl ph) ms cs p)
          (ensures stuck ms cs p /\ P.forward_normal (tl ph) ms cs p == cs)
  = reveal_opaque (`%stuck) (stuck ms cs p);
    rc_rctx ph ms g0 cs;
    Rp.inv_of ph ms g0 cs;
    NG.promote_fail_nofit ph ms cs.P.major cs.P.st p (minor_wosize ms p)
#pop-options

/// **A failed forwarding** leaves the address's object stuck.
#push-options "--z3rlimit 40"
let one_fail (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) (x: U64.t)
  : Lemma (requires rc ph ms g0 cs /\ Fo.follow_ok ms x /\ Fl.fails_one (tl ph) ms cs x)
          (ensures stuck ms (P.forward_one (tl ph) ms cs x) (resolve_minor ms x))
  = if is_infix_in_minor ms x then begin
      let p = infix_parent ms x in
      rc_wf ph ms g0 cs;
      Fo.parent_facts_at ms x;
      normal_fail ph ms g0 cs p
    end
    else normal_fail ph ms g0 cs x
#pop-options

#push-options "--fuel 1 --z3rlimit 40"
let rec fields_fail (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t)
                    (parent: U64.t) (idx wz: nat)
  : Lemma (requires rc ph ms g0 cs /\ Seq.mem parent (minor_objects ms) /\ wz <= minor_scan_wosize ms parent /\
                    Fl.fails_fields (tl ph) ms cs parent idx wz)
          (ensures exists (i: nat). idx <= i /\ i < wz /\
                     stuck ms (P.forward_fields (tl ph) ms cs parent idx wz) (resolve_minor ms (PR.fld ms parent i)))
          (decreases (if idx >= wz then 0 else wz - idx))
  = if idx >= wz then () else
    let fv = to_minor_offset (minor_read_field ms parent idx) in
    rc_fields ph ms g0 cs parent idx;
    PR.fld_def ms parent idx;
    one_keeps ph ms g0 cs fv;
    let cs1 = P.forward_one (tl ph) ms cs fv in
    if Fl.fails_one (tl ph) ms cs fv then begin
      one_fail ph ms g0 cs fv;
      fields_keeps ph ms g0 cs1 parent (idx + 1) wz
    end
    else fields_fail ph ms g0 cs1 parent (idx + 1) wz
#pop-options

#push-options "--fuel 1 --z3rlimit 40"
let rec roots_fail (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t)
                   (roots: seq U64.t) (idx: nat)
  : Lemma (requires rc ph ms g0 cs /\ Fo.roots_follow ms roots /\ Fl.fails_roots (tl ph) ms cs roots idx)
          (ensures exists (j: nat). idx <= j /\ j < Seq.length roots /\
                     stuck ms (P.forward_roots (tl ph) ms cs roots idx) (resolve_minor ms (Seq.index roots j)))
          (decreases (if idx >= Seq.length roots then 0 else Seq.length roots - idx))
  = if idx >= Seq.length roots then () else
    let y = Seq.index roots idx in
    one_keeps ph ms g0 cs y;
    let cs1 = P.forward_one (tl ph) ms cs y in
    if Fl.fails_one (tl ph) ms cs y then begin
      one_fail ph ms g0 cs y;
      roots_keeps ph ms g0 cs1 roots (idx + 1)
    end
    else roots_fail ph ms g0 cs1 roots (idx + 1)
#pop-options

/// The scan's failure: a field of a queued object, its object stuck at the
/// end.
let scan_wit (ms: minor_state) (cs: P.gstate U64.t) (sc: nat) : prop =
  exists (j i: nat). sc <= j /\ j < Seq.length cs.P.queue /\ i < PR.nsc ms (Seq.index cs.P.queue j) /\
    stuck ms cs (resolve_minor ms (PR.fld ms (Seq.index cs.P.queue j) i))

#push-options "--fuel 1 --z3rlimit 40"
let scan_here (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) (sc fuel: nat)
  : Lemma (requires rc ph ms g0 cs /\ fuel > 0 /\ sc < Seq.length cs.P.queue /\
                    (let obj = Seq.index cs.P.queue sc in
                     Fl.fails_fields (tl ph) ms cs obj 0 (minor_scan_wosize ms obj)))
          (ensures scan_wit ms (P.scan (tl ph) ms cs sc fuel) sc)
  = let obj = Seq.index cs.P.queue sc in
    let wz = minor_scan_wosize ms obj in
    rc_q ph ms g0 cs sc;
    fields_fail ph ms g0 cs obj 0 wz;
    fields_keeps ph ms g0 cs obj 0 wz;
    let cs1 = P.forward_fields (tl ph) ms cs obj 0 wz in
    let f1 : nat = fuel - 1 in
    scan_keeps ph ms g0 cs1 (sc + 1) f1;
    let cs2 = P.scan (tl ph) ms cs1 (sc + 1) f1 in
    assert (cs2 == P.scan (tl ph) ms cs sc fuel);
    assert (Seq.index cs2.P.queue sc == obj);
    PR.nsc_def ms obj
#pop-options

#push-options "--fuel 1 --z3rlimit 40"
let rec scan_fail (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: P.gstate U64.t) (sc fuel: nat)
  : Lemma (requires rc ph ms g0 cs /\ Fl.fails_scan (tl ph) ms cs sc fuel)
          (ensures scan_wit ms (P.scan (tl ph) ms cs sc fuel) sc)
          (decreases fuel)
  = if fuel = 0 then ()
    else if sc >= Seq.length cs.P.queue then ()
    else begin
      let f1 : nat = fuel - 1 in
      let obj = Seq.index cs.P.queue sc in
      let wz = minor_scan_wosize ms obj in
      rc_q ph ms g0 cs sc;
      if Fl.fails_fields (tl ph) ms cs obj 0 wz then scan_here ph ms g0 cs sc fuel
      else begin
        fields_keeps ph ms g0 cs obj 0 wz;
        let cs1 = P.forward_fields (tl ph) ms cs obj 0 wz in
        scan_fail ph ms g0 cs1 (sc + 1) f1
      end
    end
#pop-options

/// ---------------------------------------------------------------------------
/// The promotion
/// ---------------------------------------------------------------------------

/// A root whose object is stuck is not covered.
let root_uncovered (ms: minor_state) (cs1 cs: P.gstate U64.t) (roots: seq U64.t) (j: nat)
  : Lemma (keeps ms cs1 cs ==> j < Seq.length roots ==>
           stuck ms cs1 (resolve_minor ms (Seq.index roots j)) ==> ~(PR.covered ms cs (Seq.index roots j)))
  = if j < Seq.length roots then
      FStar.Classical.move_requires (stuck_uncovered ms cs) (Seq.index roots j)

/// A field whose object is stuck is not covered.
let field_uncovered (ms: minor_state) (cs: P.gstate U64.t) (j i: nat)
  : Lemma (j < Seq.length cs.P.queue ==>
           stuck ms cs (resolve_minor ms (PR.fld ms (Seq.index cs.P.queue j) i)) ==>
           ~(PR.covered ms cs (PR.fld ms (Seq.index cs.P.queue j) i)))
  = if j < Seq.length cs.P.queue then
      FStar.Classical.move_requires (stuck_uncovered ms cs) (PR.fld ms (Seq.index cs.P.queue j) i)

let roots_end (ms: minor_state) (cs1 cs: P.gstate U64.t) (roots: seq U64.t)
  : Lemma (requires keeps ms cs1 cs /\
                    (exists (j: nat). 0 <= j /\ j < Seq.length roots /\ stuck ms cs1 (resolve_minor ms (Seq.index roots j))))
          (ensures exists (j: nat). j < Seq.length roots /\ ~(PR.covered ms cs (Seq.index roots j)))
  = FStar.Classical.forall_intro (root_uncovered ms cs1 cs roots)

let scan_end (ms: minor_state) (cs: P.gstate U64.t)
  : Lemma (requires scan_wit ms cs 0) (ensures ~(PR.scanned ms cs (Seq.length cs.P.queue)))
  = FStar.Classical.forall_intro_2 (field_uncovered ms cs)

/// A root left uncovered at the end.
#push-options "--z3rlimit 40"
let roots_case (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (fp: U64.t) (roots: seq U64.t)
  : Lemma (requires PL.ctx_w (tl ph) ms g0 /\ FW.fshape ph g0 fp /\ Fo.roots_follow ms roots /\
                    Fl.fails_roots (tl ph) ms ({ P.major = g0; P.st = fp; P.fwd = GP.empty_forwarding; P.queue = Seq.empty }) roots 0)
          (ensures exists (j: nat). j < Seq.length roots /\
                     ~(PR.covered ms (P.promote (tl ph) ms g0 fp roots) (Seq.index roots j)))
  = let cs0 : P.gstate U64.t = { P.major = g0; P.st = fp; P.fwd = GP.empty_forwarding; P.queue = Seq.empty } in
    Rp.start_ctx ph ms g0 fp;
    rc_intro ph ms g0 cs0;
    roots_fail ph ms g0 cs0 roots 0;
    roots_keeps ph ms g0 cs0 roots 0;
    let cs1 = P.forward_roots (tl ph) ms cs0 roots 0 in
    scan_keeps ph ms g0 cs1 0 (Seq.length (minor_objects ms));
    let cs = P.scan (tl ph) ms cs1 0 (Seq.length (minor_objects ms)) in
    assert (cs == P.promote (tl ph) ms g0 fp roots);
    roots_end ms cs1 cs roots
#pop-options

/// A field of a queued object left uncovered at the end.
#push-options "--z3rlimit 40"
let scan_case (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (fp: U64.t) (roots: seq U64.t)
  : Lemma (requires PL.ctx_w (tl ph) ms g0 /\ FW.fshape ph g0 fp /\ Fo.roots_follow ms roots /\
                    (let cs0 : P.gstate U64.t = { P.major = g0; P.st = fp; P.fwd = GP.empty_forwarding; P.queue = Seq.empty } in
                     Fl.fails_scan (tl ph) ms (P.forward_roots (tl ph) ms cs0 roots 0) 0 (Seq.length (minor_objects ms))))
          (ensures ~(PR.scanned ms (P.promote (tl ph) ms g0 fp roots) (Seq.length (P.promote (tl ph) ms g0 fp roots).P.queue)))
  = let cs0 : P.gstate U64.t = { P.major = g0; P.st = fp; P.fwd = GP.empty_forwarding; P.queue = Seq.empty } in
    Rp.start_ctx ph ms g0 fp;
    rc_intro ph ms g0 cs0;
    roots_keeps ph ms g0 cs0 roots 0;
    let cs1 = P.forward_roots (tl ph) ms cs0 roots 0 in
    scan_fail ph ms g0 cs1 0 (Seq.length (minor_objects ms));
    let cs = P.scan (tl ph) ms cs1 0 (Seq.length (minor_objects ms)) in
    assert (cs == P.promote (tl ph) ms g0 fp roots);
    scan_end ms cs
#pop-options

/// **A failed promotion leaves the closure open.**
#push-options "--z3rlimit 40"
let promote_fail (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (fp: U64.t) (roots: seq U64.t)
  : Lemma (requires PL.ctx_w (tl ph) ms g0 /\ FW.fshape ph g0 fp /\ Fo.roots_follow ms roots /\
                    Fl.failed (tl ph) ms g0 fp roots)
          (ensures (exists (j: nat). j < Seq.length roots /\
                      ~(PR.covered ms (P.promote (tl ph) ms g0 fp roots) (Seq.index roots j))) \/
                   ~(PR.scanned ms (P.promote (tl ph) ms g0 fp roots) (Seq.length (P.promote (tl ph) ms g0 fp roots).P.queue)))
  = let cs0 : P.gstate U64.t = { P.major = g0; P.st = fp; P.fwd = GP.empty_forwarding; P.queue = Seq.empty } in
    if Fl.fails_roots (tl ph) ms cs0 roots 0 then roots_case ph ms g0 fp roots
    else scan_case ph ms g0 fp roots
#pop-options

/// ---------------------------------------------------------------------------
/// At the code's run
/// ---------------------------------------------------------------------------

/// **Our collection failed: the model's promotion leaves the closure open.**
/// The promotion on the glue's roots is the model's, and the roots have the
/// same members (`CodeFFOwn.own_promote`).
#push-options "--z3rlimit 40"
let own_open (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem /\
                    Own.ofailed (CF.xc es) tv n)
          (ensures (let x = CF.xc es in ~(FM.closure x.w.cyng (FMi.mcs x) (FMi.mroots x))))
  = let x = CF.xc es in
    let ms = x.w.cyng in
    let r = Own.rs x tv n in
    let mr = FMi.mroots x in
    Own.own_pre sty es tv n;
    Own.start_facts sty es;
    Own.own_promote sty es tv n;
    promote_fail x.ph ms (CF.hof x) (CF.sof x).fp r;
    let cs = FMi.mcs x in
    let no_cover (j: nat)
      : Lemma (requires j < Seq.length r /\ ~(PR.covered ms cs (Seq.index r j)))
              (ensures ~(forall (k: nat). k < Seq.length mr ==> PR.covered ms cs (Seq.index mr k)))
      = BM.mem_of_index r j;
        if FStar.IndefiniteDescription.strong_excluded_middle
             (forall (k: nat). k < Seq.length mr ==> PR.covered ms cs (Seq.index mr k))
        then Own.idx_to_mem mr (PR.covered ms cs)
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires no_cover)
#pop-options

/// The model's `EMinor` when the closure is open: the run has stopped.
let minor_oor (x: config CF.fc)
  : Lemma (requires CF.lo_ok x /\ ~(FM.closure x.w.cyng (FMi.mcs x) (FMi.mroots x)))
          (ensures step CF.fc x EMinor == { x with stopped = true })
  = CF.gl_ok x

/// **A run that stopped**: the model's run, ended by `OutOfRoom`.
let stopped_ok (sty: style) (es: list event) : prop =
  run_ok CF.fc sty msize ywords es /\ (CF.xc es).stopped == true

/// **When our collection fails, the model's `EMinor` is `OutOfRoom`**: the
/// run one event longer has stopped.
#push-options "--z3rlimit 40"
let own_stop (sty: style) (es: list event) (tv: seq U64.t) (n: nat)
  : Lemma (requires CF.good sty es /\ FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem /\
                    Own.ofailed (CF.xc es) tv n)
          (ensures stopped_ok sty (L.append es [EMinor]))
  = let x = CF.xc es in
    own_open sty es tv n;
    minor_oor x;
    FMi.minor_allowed sty es;
    CF.components ();
    CR.snoc CF.fc sty msize ywords es EMinor
#pop-options

/// **The end theorems hold of a stopped run.**
let stopped_end (sty: style) (es: list event)
  : Lemma (requires stopped_ok sty es) (ensures CE.end_ok CF.fc sty msize ywords es)
  = CF.components ();
    CE.end_of_run CF.fc sty msize ywords es
