/// ---------------------------------------------------------------------------
/// GC.Spec.Top.FFMinorGen - our first-fit minor collection's flag, in akhil's
/// terms
/// ---------------------------------------------------------------------------
///
/// Design doc §18.20.  `GC.Impl.FFMinorGen` runs our minor collection
/// (`GC.Impl.FFMinor.minor_collect`) under akhil's `minor_collect` contract.
/// Our `ok` is `not (Promote.Fail.failed (fftal ph) ...)`; his contract
/// states the flag through `GC.Gen.CheneyBFS`:
///
///   * `failed_oom`: a failed promotion is his `cheney_oom` -- the first
///     refused allocation, translated to his loop state (`FFCheney.toc`), is
///     an attempt of his collection whose promotion fails
///     (`cheney_attempts`, `promote_fails_for`);
///   * `closure_no_oom`: a promotion that did not fail is his
///     `cheney_no_oom` -- every root and every field of every queued object
///     covered (`PromoteFail.promote_failed`) is his `fwd_well_formed`, the
///     converse of `FFCheney.no_oom_closure`.

module GC.Spec.Top.FFMinorGen

open FStar.Seq
open GC.Spec.Base
open GC.Spec.Fields
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.Promote
module U64 = FStar.UInt64
module T = GC.Spec.Top.Iface
module P = GC.Spec.Pages.Promote
module C = GC.Gen.Cheney
module CB = GC.Gen.CheneyBFS
module RC = GC.Gen.Reachability
module Fl = GC.Spec.Pages.Promote.Fail
module PL = GC.Spec.Pages.Promote.Loop
module PR = GC.Spec.Top.PromoteRun
module PF = GC.Spec.Top.PromoteFail
module FC = GC.Spec.Top.FFCheney
module FFP = GC.Spec.Top.FFPromote
module FA = GC.Spec.Top.FFAlloc
module FW = GC.Spec.Top.FFWrite

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// A failed promotion is akhil's `cheney_oom`
/// ---------------------------------------------------------------------------

/// A failed forwarding of `addr` is a failed promotion for `addr` in akhil's
/// loop state.
let one_fails (ph: T.phase U64.t) (minor: minor_state) (cs: P.gstate U64.t) (addr: U64.t)
  : Lemma (requires Fl.fails_one (FFP.fftal ph) minor cs addr)
          (ensures CB.promote_fails_for minor (FC.toc ph cs) addr)
  = if is_infix_in_minor minor addr then begin
      let p = infix_parent minor addr in
      FC.promote_eq ph minor cs.P.major p cs.P.st (minor_wosize minor p)
    end
    else FC.promote_eq ph minor cs.P.major addr cs.P.st (minor_wosize minor addr)

/// akhil's run reaches `final` from a state about to forward `addr`, whose
/// promotion fails: his collection ran out of room.
let reach_intro (minor: minor_state) (c final: C.cheney_state) (addr: U64.t)
  : Lemma (requires CB.cheney_attempts minor c final addr /\ CB.promote_fails_for minor c addr)
          (ensures CB.cheney_oom_reaching minor final)
  = reveal_opaque (`%CB.cheney_oom_reaching) (CB.cheney_oom_reaching minor final)

/// The fields `idx ..` of `parent`.
#push-options "--z3rlimit 40"
let rec fields_oom (ph: T.phase U64.t) (minor: minor_state) (cs: P.gstate U64.t) (parent: U64.t)
                   (idx wz sc fuel: nat) (final: C.cheney_state)
  : Lemma (requires Fl.fails_fields (FFP.fftal ph) minor cs parent idx wz /\
                    C.cheney_scan minor (C.cheney_forward_fields minor (FC.toc ph cs) parent idx wz) sc fuel == final)
          (ensures CB.cheney_oom_reaching minor final)
          (decreases (if idx >= wz then 0 else wz - idx))
  = if idx >= wz then Fl.fields_base (FFP.fftal ph) minor cs parent idx wz
    else begin
      Fl.fields_step (FFP.fftal ph) minor cs parent idx wz;
      C.cheney_forward_fields_step minor (FC.toc ph cs) parent idx wz;
      let fv = to_minor_offset (minor_read_field minor parent idx) in
      if Fl.fails_one (FFP.fftal ph) minor cs fv then begin
        one_fails ph minor cs fv;
        assert (CB.cheney_attempts minor (FC.toc ph cs) final fv);
        reach_intro minor (FC.toc ph cs) final fv
      end
      else begin
        FC.one_eq ph minor cs fv;
        fields_oom ph minor (P.forward_one (FFP.fftal ph) minor cs fv) parent (idx + 1) wz sc fuel final
      end
    end
#pop-options

/// The roots `idx ..`.
#push-options "--z3rlimit 40"
let rec roots_oom (ph: T.phase U64.t) (minor: minor_state) (cs: P.gstate U64.t) (roots: seq U64.t)
                  (idx fuel: nat) (final: C.cheney_state)
  : Lemma (requires Fl.fails_roots (FFP.fftal ph) minor cs roots idx /\
                    C.cheney_scan minor (C.cheney_forward_roots minor (FC.toc ph cs) roots idx) 0 fuel == final)
          (ensures CB.cheney_oom_reaching minor final)
          (decreases (if idx >= Seq.length roots then 0 else Seq.length roots - idx))
  = if idx >= Seq.length roots then Fl.roots_base (FFP.fftal ph) minor cs roots idx
    else begin
      Fl.roots_step (FFP.fftal ph) minor cs roots idx;
      C.cheney_forward_roots_step minor (FC.toc ph cs) roots idx;
      let r = Seq.index roots idx in
      if Fl.fails_one (FFP.fftal ph) minor cs r then begin
        one_fails ph minor cs r;
        assert (CB.cheney_attempts minor (FC.toc ph cs) final r);
        reach_intro minor (FC.toc ph cs) final r
      end
      else begin
        FC.one_eq ph minor cs r;
        roots_oom ph minor (P.forward_one (FFP.fftal ph) minor cs r) roots (idx + 1) fuel final
      end
    end
#pop-options

/// The scan of the queue from `sc`.
#push-options "--z3rlimit 40"
let rec scan_oom (ph: T.phase U64.t) (minor: minor_state) (cs: P.gstate U64.t) (sc fuel: nat)
                 (final: C.cheney_state)
  : Lemma (requires Fl.fails_scan (FFP.fftal ph) minor cs sc fuel /\
                    C.cheney_scan minor (FC.toc ph cs) sc fuel == final)
          (ensures CB.cheney_oom_reaching minor final)
          (decreases fuel)
  = if fuel = 0 || sc >= Seq.length cs.P.queue then Fl.scan_base (FFP.fftal ph) minor cs sc fuel
    else begin
      Fl.scan_step (FFP.fftal ph) minor cs sc fuel;
      C.cheney_scan_step minor (FC.toc ph cs) sc fuel;
      let obj = Seq.index cs.P.queue sc in
      let wz = minor_scan_wosize minor obj in
      if Fl.fails_fields (FFP.fftal ph) minor cs obj 0 wz then
        fields_oom ph minor cs obj 0 wz (sc + 1) (fuel - 1) final
      else begin
        FC.fields_eq ph minor cs obj 0 wz;
        scan_oom ph minor (P.forward_fields (FFP.fftal ph) minor cs obj 0 wz) (sc + 1) (fuel - 1) final
      end
    end
#pop-options

/// **A failed promotion is akhil's `cheney_oom`**, at `gph ph`.
#push-options "--z3rlimit 40"
let failed_oom (ph: T.phase U64.t) (minor: minor_state) (major: heap) (fp: U64.t) (roots: seq U64.t)
  : Lemma (requires Fl.failed (FFP.fftal ph) minor major fp roots)
          (ensures CB.cheney_oom (FA.gph ph) minor major fp roots)
  = let cs0 : P.gstate U64.t = { P.major = major; P.st = fp; P.fwd = empty_forwarding; P.queue = Seq.empty } in
    let final = CB.cheney_promote_state (FA.gph ph) minor major fp roots in
    assert (FC.toc ph cs0 == ({ C.cs_major = major; C.cs_fp = fp; C.cs_fwd = empty_forwarding;
                                C.cs_queue = Seq.empty; C.cs_phase = FA.gph ph } <: C.cheney_state));
    C.cheney_fuel_eq minor;
    if Fl.fails_roots (FFP.fftal ph) minor cs0 roots 0 then
      roots_oom ph minor cs0 roots 0 (C.cheney_fuel minor) final
    else begin
      FC.roots_eq ph minor cs0 roots 0;
      scan_oom ph minor (P.forward_roots (FFP.fftal ph) minor cs0 roots 0) 0
        (Seq.length (minor_objects minor)) final
    end
#pop-options

/// ---------------------------------------------------------------------------
/// A promotion that did not fail is akhil's `cheney_no_oom`
/// ---------------------------------------------------------------------------

/// Every root covered: akhil's root conditions.
let roots_wf (minor: minor_state) (cs: P.gstate U64.t) (roots: seq U64.t)
  : Lemma (requires forall (i: nat). i < Seq.length roots ==> PR.covered minor cs (Seq.index roots i))
          (ensures CB.fwd_covers_roots minor cs.P.fwd roots /\ CB.fwd_covers_infix_roots minor cs.P.fwd roots)
  = let one (r: U64.t)
      : Lemma (Seq.mem r roots ==>
               (Seq.mem (resolve_minor minor r) (minor_objects minor) /\
                minor_wosize minor (resolve_minor minor r) > 0 ==> cs.P.fwd (resolve_minor minor r) <> 0UL) /\
               (is_infix_in_minor minor r ==> cs.P.fwd r <> 0UL))
      = if FStar.IndefiniteDescription.strong_excluded_middle (Seq.mem r roots) then begin
          let i = Seq.index_mem r roots in
          PR.covered_def minor cs (Seq.index roots i)
        end in
    FStar.Classical.forall_intro one

/// Every field of a forwarded nursery object is covered.
let field_covered (#s: Type0) (a: P.tal s) (minor: minor_state) (g0: heap) (st0: s) (cs: P.gstate s)
                  (x: U64.t) (i: nat)
  : Lemma (requires minor_wf minor /\ PR.qok a minor g0 st0 cs /\ PR.scanned minor cs (Seq.length cs.P.queue) /\
                    Seq.mem x (minor_objects minor) /\ cs.P.fwd x <> 0UL /\ i < minor_scan_wosize minor x)
          (ensures PR.covered minor cs (to_minor_offset (minor_read_field minor x i)))
  = minor_objects_not_infix minor x;
    let j = Seq.index_mem x cs.P.queue in
    PR.nsc_def minor x;
    PR.fld_def minor x i

/// The queue's invariant and the closure: akhil's map conditions.
#push-options "--z3rlimit 40"
let fields_wf (#s: Type0) (a: P.tal s) (minor: minor_state) (g0: heap) (st0: s) (cs: P.gstate s)
  : Lemma (requires minor_wf minor /\ PR.qok a minor g0 st0 cs /\ PR.scanned minor cs (Seq.length cs.P.queue))
          (ensures CB.fwd_closed minor cs.P.fwd /\ CB.fwd_covers_infix_fields minor cs.P.fwd)
  = let closed (x y: U64.t)
      : Lemma (Seq.mem x (minor_objects minor) /\ cs.P.fwd x <> 0UL /\
               Seq.mem y (RC.minor_successors minor x) /\ minor_wosize minor y > 0 ==> cs.P.fwd y <> 0UL)
      = if FStar.IndefiniteDescription.strong_excluded_middle
             (Seq.mem x (minor_objects minor) /\ cs.P.fwd x <> 0UL /\
              Seq.mem y (RC.minor_successors minor x) /\ minor_wosize minor y > 0) then begin
          RC.minor_successors_char minor x y;
          eliminate exists (i: nat). i < minor_scan_wosize minor x /\
                                     resolve_minor minor (to_minor_offset (minor_read_field minor x i)) == y /\
                                     is_minor_addr y /\ Seq.mem y (minor_objects minor)
          with begin
            field_covered a minor g0 st0 cs x i;
            PR.covered_def minor cs (to_minor_offset (minor_read_field minor x i))
          end
        end in
    let infix (x: U64.t) (j: nat)
      : Lemma (Seq.mem x (minor_objects minor) /\ cs.P.fwd x <> 0UL /\ j < minor_scan_wosize minor x /\
               is_infix_in_minor minor (to_minor_offset (minor_read_field minor x j)) ==>
               cs.P.fwd (to_minor_offset (minor_read_field minor x j)) <> 0UL)
      = if FStar.IndefiniteDescription.strong_excluded_middle
             (Seq.mem x (minor_objects minor) /\ cs.P.fwd x <> 0UL /\ j < minor_scan_wosize minor x) then begin
          field_covered a minor g0 st0 cs x j;
          PR.covered_def minor cs (to_minor_offset (minor_read_field minor x j))
        end in
    FStar.Classical.forall_intro_2 closed;
    FStar.Classical.forall_intro_2 infix
#pop-options

/// The trivial liveness: every address.
let all_live : U64.t -> prop = fun _ -> True

/// **A promotion that did not fail is akhil's `cheney_no_oom`**, at
/// `gph ph`.
#push-options "--z3rlimit 40"
let closure_no_oom (ph: T.phase U64.t) (minor: minor_state) (major: heap) (fp: U64.t) (roots: seq U64.t)
  : Lemma (requires PL.ctx_w (FFP.fftal ph) minor major /\ FW.fshape ph major fp /\
                    GC.Spec.Pages.Promote.Follow.roots_follow minor roots /\
                    ~(Fl.failed (FFP.fftal ph) minor major fp roots))
          (ensures CB.cheney_no_oom (FA.gph ph) minor major fp roots)
  = let a = FFP.fftal ph in
    assert (PR.live_ok minor all_live);
    assert (forall (i: nat). i < Seq.length roots ==> PR.justified minor all_live (Seq.index roots i));
    PF.promote_failed a minor all_live major fp roots;
    let cs = P.promote a minor major fp roots in
    roots_wf minor cs roots;
    fields_wf a minor major fp cs;
    FC.promote_all_eq ph minor major fp roots
#pop-options


/// ---------------------------------------------------------------------------
/// akhil's phase as the model's
/// ---------------------------------------------------------------------------

module Ph = GC.Spec.Phase
module GI = GC.Gen.Incremental
module FAO = GC.Spec.Top.FFAllocOk

/// The model's phase of akhil's.
let iph (ph: Ph.gc_phase) : T.phase U64.t =
  match ph with
  | Ph.Idle -> T.Idle
  | Ph.Marking -> T.Marking
  | Ph.Sweeping c -> T.Sweeping c

/// akhil's phase and his definition of free, back.
let iph_eq (ph: Ph.gc_phase)
  : Lemma (FA.gph (iph ph) == ph /\ FAO.ffree_of (iph ph) == GI.phase_free ph)
  = match ph with
    | Ph.Idle -> GI.phase_free_idle ()
    | Ph.Marking -> GI.phase_free_marking ()
    | Ph.Sweeping c -> GI.phase_free_sweeping c
