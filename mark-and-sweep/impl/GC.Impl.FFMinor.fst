/// ---------------------------------------------------------------------------
/// GC.Impl.FFMinor - our own first-fit minor collection
/// ---------------------------------------------------------------------------
///
/// Design doc §18.14 (option (c) of §18.11).  The pages minor collection
/// (`GC.Impl.Pages.Cheney`, `GC.Impl.Pages.Minor`) at the first-fit state:
/// the Cheney loops over `GC.Impl.FFForward.forward_if_minor` (every copy
/// allocated by akhil's `promote_one`), then akhil's pointer update in two
/// passes, the promoted objects and the remembered slots, and his root
/// rewriting (`GC.Gen.Impl.UpdatePtrs`, unchanged), then the nursery reset
/// (`GC.Gen.Impl.MinorHeap`, unchanged).
///
/// `minor_collect` is **exactly the model's minor collection**
/// `Promote.collect (FFPromote.fftal ph)` (major heap, free-list head,
/// nursery and roots), the phase record kept (the update writes no header,
/// `FFPromote.upd_heads`); `ok` is false exactly when an allocation failed
/// (`Promote.Fail.failed`).  It reads only what it follows (`Loop.cpre_w`,
/// the guards at the followed addresses): akhil's nursery conditions
/// (`minor_guards_complete`, `minor_infix_wf`), which his
/// `minor_collect_with` asks, are not asked.

module GC.Impl.FFMinor

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo
open GC.Spec.Base
open GC.Spec.Fields
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.Impl.MinorHeap
open GC.Gen.ForwardingArray
open GC.Gen.RefTable
open GC.Gen.Impl.UpdatePtrs
open GC.Impl.Heap
open GC.Spec.Pages.Promote
open GC.Impl.FFForward

module R = Pulse.Lib.Reference
module SZ = FStar.SizeT
module U64 = FStar.UInt64
module Seq = FStar.Seq
module T = GC.Spec.Top.Iface
module Sim = GC.Spec.Pages.Promote.Sim
module CSim = GC.Gen.Cheney.Sim
module L = GC.Spec.Pages.Promote.Loop
module FW = GC.Spec.Pages.Promote.Follow
module Fl = GC.Spec.Pages.Promote.Fail
module Gd = GC.Spec.Pages.Promote.Guard
module TwoPass = GC.Spec.Pages.Promote.TwoPass
module FFP = GC.Spec.Top.FFPromote
module FAl = GC.Spec.Top.FFAlloc
module Alloc = GC.Impl.Allocator
module GPr = GC.Gen.Impl.Promote
module GP = GC.Gen.Promote

#set-options "--fuel 0 --ifuel 0 --z3rlimit 20"

/// The address of field `i` of `obj`.
let field_addr_ok (obj wz i: nat)
  : Lemma (requires obj >= 8 /\ obj % 8 == 0 /\ obj + wz * 8 <= minor_heap_size /\ i < wz)
          (ensures obj < minor_heap_size /\ i < minor_heap_size /\ i * 8 < pow2 64 /\
                   obj + i * 8 < pow2 64 /\ obj + i * 8 + 8 <= minor_heap_size /\
                   (obj + i * 8) % 8 == 0 /\ i + 1 < pow2 64)
  = FStar.Math.Lemmas.lemma_mult_le_right 8 (i + 1) wz;
    FStar.Math.Lemmas.modulo_addition_lemma obj 8 i;
    assert_norm (pow2 57 < pow2 64)

/// **The fields `0 .. wz` of `obj`, forwarded**: exactly `forward_fields`.
#push-options "--z3rlimit 30"
fn fwd_fields (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (oom_ref: R.ref bool) (obj wz: U64.t)
  (#ph: erased (T.phase U64.t)) (#g0: erased heap) (#cs: erased (gstate U64.t))
  requires is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs ** R.pts_to oom_ref 'oom **
           pure (pre ph (mst 'md 'mb) g0 cs /\
                 U64.v obj >= 8 /\ U64.v obj % 8 == 0 /\ U64.v obj + U64.v wz * 8 <= minor_heap_size /\
                 Seq.mem obj (minor_objects (mst 'md 'mb)) /\ U64.v wz == minor_scan_wosize (mst 'md 'mb) obj)
  ensures exists* oom'. is_minor minor 'md 'mb **
          cst major fp_ref phase ph fwd_arr queue back (forward_fields (tl ph) (mst 'md 'mb) cs obj 0 (U64.v wz)) **
          R.pts_to oom_ref oom' **
          pure (pre ph (mst 'md 'mb) g0 (forward_fields (tl ph) (mst 'md 'mb) cs obj 0 (U64.v wz)) /\
                oom' == ('oom || Fl.fails_fields (tl ph) (mst 'md 'mb) cs obj 0 (U64.v wz)))
{
  let mut i = 0UL;
  while (U64.lt !i wz)
    invariant exists* iv cs_i oom_i.
      R.pts_to i iv ** is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs_i **
      R.pts_to oom_ref oom_i **
      pure (U64.v iv <= U64.v wz /\ pre ph (mst 'md 'mb) g0 cs_i /\
            forward_fields (tl ph) (mst 'md 'mb) cs_i obj (U64.v iv) (U64.v wz) ==
            forward_fields (tl ph) (mst 'md 'mb) cs obj 0 (U64.v wz) /\
            (oom_i || Fl.fails_fields (tl ph) (mst 'md 'mb) cs_i obj (U64.v iv) (U64.v wz)) ==
            ('oom || Fl.fails_fields (tl ph) (mst 'md 'mb) cs obj 0 (U64.v wz)))
    decreases (U64.v wz - U64.v !i)
  {
    let iv = !i;
    with cs_i. assert (cst major fp_ref phase ph fwd_arr queue back cs_i);
    field_addr_ok (U64.v obj) (U64.v wz) (U64.v iv);
    Sim.fields_step (tl ph) (mst 'md 'mb) cs_i obj (U64.v iv) (U64.v wz);
    Fl.fields_step (tl ph) (mst 'md 'mb) cs_i obj (U64.v iv) (U64.v wz);
    let raw = minor_read minor (U64.add obj (U64.mul iv 8UL));
    CSim.minor_read_eq_field (mst 'md 'mb) obj (U64.v iv);
    Sim.sim_facts (tl ph) (mst 'md 'mb) g0 cs_i;
    FW.fields_follow_elim (mst 'md 'mb) obj (U64.v iv);
    Gd.fields_gd_elim (mst 'md 'mb) obj (U64.v iv);
    let child = to_minor_offset_u64 raw;
    forward_if_minor minor major fp_ref phase fwd_arr queue back oom_ref child #ph #g0 #cs_i;
    i := U64.add iv 1UL
  };
  with cs_e. assert (cst major fp_ref phase ph fwd_arr queue back cs_e);
  Sim.fields_base (tl ph) (mst 'md 'mb) cs_e obj (U64.v wz) (U64.v wz);
  Fl.fields_base (tl ph) (mst 'md 'mb) cs_e obj (U64.v wz) (U64.v wz);
  rewrite (cst major fp_ref phase ph fwd_arr queue back cs_e)
       as (cst major fp_ref phase ph fwd_arr queue back (forward_fields (tl ph) (mst 'md 'mb) cs obj 0 (U64.v wz)))
}
#pop-options

/// The fields of queue entry `s` forwarded (the model's scan step).
let scan_entry (a: tal U64.t) (ms: minor_state) (cs: gstate U64.t) (s: nat) : GTot (gstate U64.t) =
  if s < Seq.length cs.queue
  then forward_fields a ms cs (Seq.index cs.queue s) 0 (minor_scan_wosize ms (Seq.index cs.queue s))
  else cs

/// Whether forwarding the fields of queue entry `s` failed.
let scan_entry_fails (a: tal U64.t) (ms: minor_state) (cs: gstate U64.t) (s: nat) : GTot bool =
  if s < Seq.length cs.queue
  then Fl.fails_fields a ms cs (Seq.index cs.queue s) 0 (minor_scan_wosize ms (Seq.index cs.queue s))
  else false

/// **One queue entry scanned**: its fields forwarded.
#push-options "--z3rlimit 30"
fn scan_one (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (oom_ref: R.ref bool) (s: SZ.t)
  (#ph: erased (T.phase U64.t)) (#g0: erased heap) (#cs: erased (gstate U64.t))
  requires is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs ** R.pts_to oom_ref 'oom **
           pure (pre ph (mst 'md 'mb) g0 cs /\ SZ.v s < Seq.length cs.queue)
  ensures exists* oom'. is_minor minor 'md 'mb **
          cst major fp_ref phase ph fwd_arr queue back (scan_entry (tl ph) (mst 'md 'mb) cs (SZ.v s)) **
          R.pts_to oom_ref oom' **
          pure (pre ph (mst 'md 'mb) g0 (scan_entry (tl ph) (mst 'md 'mb) cs (SZ.v s)) /\
                oom' == ('oom || scan_entry_fails (tl ph) (mst 'md 'mb) cs (SZ.v s)))
{
  let obj = get_queue major fp_ref phase fwd_arr queue back s;
  Sim.sim_facts (tl ph) (mst 'md 'mb) g0 cs;
  Sim.sim_queue (tl ph) (mst 'md 'mb) g0 cs (SZ.v s);
  minor_objects_valid (mst 'md 'mb) obj;
  minor_objects_body_bound (mst 'md 'mb) obj;
  minor_scan_wosize_cases (mst 'md 'mb) obj;
  let wz = GPr.read_minor_scan_wosize minor obj;
  fwd_fields minor major fp_ref phase fwd_arr queue back oom_ref obj wz #ph #g0 #cs;
  rewrite (cst major fp_ref phase ph fwd_arr queue back (forward_fields (tl ph) (mst 'md 'mb) cs obj 0 (U64.v wz)))
       as (cst major fp_ref phase ph fwd_arr queue back (scan_entry (tl ph) (mst 'md 'mb) cs (SZ.v s)))
}
#pop-options

/// **The queue scanned**: exactly `scan` from 0, with the fuel of the
/// model (the number of nursery objects).
#push-options "--z3rlimit 30"
fn scan_loop (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (oom_ref: R.ref bool)
  (#ph: erased (T.phase U64.t)) (#g0: erased heap) (#cs: erased (gstate U64.t))
  requires is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs ** R.pts_to oom_ref 'oom **
           pure (pre ph (mst 'md 'mb) g0 cs)
  ensures exists* oom'. is_minor minor 'md 'mb **
          cst major fp_ref phase ph fwd_arr queue back
            (scan (tl ph) (mst 'md 'mb) cs 0 (Seq.length (minor_objects (mst 'md 'mb)))) **
          R.pts_to oom_ref oom' **
          pure (pre ph (mst 'md 'mb) g0
                  (scan (tl ph) (mst 'md 'mb) cs 0 (Seq.length (minor_objects (mst 'md 'mb)))) /\
                oom' == ('oom || Fl.fails_scan (tl ph) (mst 'md 'mb) cs 0 (Seq.length (minor_objects (mst 'md 'mb)))))
{
  let mut sc = 0sz;
  while (
    let s = !sc;
    let b = get_back major fp_ref phase fwd_arr queue back;
    SZ.lt s b
  )
    invariant exists* sv cs_s oom_s.
      R.pts_to sc sv ** is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs_s **
      R.pts_to oom_ref oom_s **
      pure (pre ph (mst 'md 'mb) g0 cs_s /\
            SZ.v sv <= Seq.length (minor_objects (mst 'md 'mb)) /\
            scan (tl ph) (mst 'md 'mb) cs_s (SZ.v sv) (Seq.length (minor_objects (mst 'md 'mb)) - SZ.v sv) ==
            scan (tl ph) (mst 'md 'mb) cs 0 (Seq.length (minor_objects (mst 'md 'mb))) /\
            (oom_s || Fl.fails_scan (tl ph) (mst 'md 'mb) cs_s (SZ.v sv) (Seq.length (minor_objects (mst 'md 'mb)) - SZ.v sv)) ==
            ('oom || Fl.fails_scan (tl ph) (mst 'md 'mb) cs 0 (Seq.length (minor_objects (mst 'md 'mb)))))
    decreases (queue_size - SZ.v !sc)
  {
    let s = !sc;
    with cs_s. assert (cst major fp_ref phase ph fwd_arr queue back cs_s);
    Sim.sim_facts (tl ph) (mst 'md 'mb) g0 cs_s;
    Sim.scan_step (tl ph) (mst 'md 'mb) cs_s (SZ.v s) (Seq.length (minor_objects (mst 'md 'mb)) - SZ.v s);
    Fl.scan_step (tl ph) (mst 'md 'mb) cs_s (SZ.v s) (Seq.length (minor_objects (mst 'md 'mb)) - SZ.v s);
    scan_one minor major fp_ref phase fwd_arr queue back oom_ref s #ph #g0 #cs_s;
    sc := SZ.add s 1sz
  };
  with cs_e. assert (cst major fp_ref phase ph fwd_arr queue back cs_e);
  with sv. assert (R.pts_to sc sv);
  Sim.scan_base (tl ph) (mst 'md 'mb) cs_e (SZ.v sv) (Seq.length (minor_objects (mst 'md 'mb)) - SZ.v sv);
  Fl.scan_base (tl ph) (mst 'md 'mb) cs_e (SZ.v sv) (Seq.length (minor_objects (mst 'md 'mb)) - SZ.v sv);
  rewrite (cst major fp_ref phase ph fwd_arr queue back cs_e)
       as (cst major fp_ref phase ph fwd_arr queue back (scan (tl ph) (mst 'md 'mb) cs 0 (Seq.length (minor_objects (mst 'md 'mb)))))
}
#pop-options

/// **The roots forwarded**: exactly `forward_roots` from 0.
#push-options "--z3rlimit 30"
fn fwd_roots (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (oom_ref: R.ref bool)
  (roots: array U64.t) (nroots: SZ.t)
  (#ph: erased (T.phase U64.t)) (#g0: erased heap) (#cs: erased (gstate U64.t))
  requires is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs ** R.pts_to oom_ref 'oom **
           pts_to roots 'rs **
           pure (pre ph (mst 'md 'mb) g0 cs /\ SZ.v nroots == Seq.length 'rs /\
                 FW.roots_follow (mst 'md 'mb) 'rs /\ Gd.roots_gd (mst 'md 'mb) 'rs)
  ensures exists* oom'. is_minor minor 'md 'mb **
          cst major fp_ref phase ph fwd_arr queue back (forward_roots (tl ph) (mst 'md 'mb) cs 'rs 0) **
          R.pts_to oom_ref oom' ** pts_to roots 'rs **
          pure (pre ph (mst 'md 'mb) g0 (forward_roots (tl ph) (mst 'md 'mb) cs 'rs 0) /\
                oom' == ('oom || Fl.fails_roots (tl ph) (mst 'md 'mb) cs 'rs 0))
{
  let mut i = 0sz;
  while (SZ.lt !i nroots)
    invariant exists* iv cs_i oom_i.
      R.pts_to i iv ** is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs_i **
      R.pts_to oom_ref oom_i ** pts_to roots 'rs **
      pure (SZ.v iv <= SZ.v nroots /\ pre ph (mst 'md 'mb) g0 cs_i /\
            forward_roots (tl ph) (mst 'md 'mb) cs_i 'rs (SZ.v iv) == forward_roots (tl ph) (mst 'md 'mb) cs 'rs 0 /\
            (oom_i || Fl.fails_roots (tl ph) (mst 'md 'mb) cs_i 'rs (SZ.v iv)) ==
            ('oom || Fl.fails_roots (tl ph) (mst 'md 'mb) cs 'rs 0))
    decreases (SZ.v nroots - SZ.v !i)
  {
    let iv = !i;
    with cs_i. assert (cst major fp_ref phase ph fwd_arr queue back cs_i);
    Sim.roots_step (tl ph) (mst 'md 'mb) cs_i 'rs (SZ.v iv);
    Fl.roots_step (tl ph) (mst 'md 'mb) cs_i 'rs (SZ.v iv);
    let r = roots.(iv);
    forward_if_minor minor major fp_ref phase fwd_arr queue back oom_ref r #ph #g0 #cs_i;
    i := SZ.add iv 1sz
  };
  with cs_e. assert (cst major fp_ref phase ph fwd_arr queue back cs_e);
  Sim.roots_base (tl ph) (mst 'md 'mb) cs_e 'rs (SZ.v nroots);
  Fl.roots_base (tl ph) (mst 'md 'mb) cs_e 'rs (SZ.v nroots);
  rewrite (cst major fp_ref phase ph fwd_arr queue back cs_e)
       as (cst major fp_ref phase ph fwd_arr queue back (forward_roots (tl ph) (mst 'md 'mb) cs 'rs 0))
}
#pop-options

/// **The promotion**: the roots forwarded, then the queue scanned; exactly
/// the model's `promote (fftal ph)`, ending in the loop invariant, the
/// phase record kept.  `ok` is false exactly when an allocation failed.
/// The forwarding array must be zero on entry; the queue's contents do not
/// matter.
#push-options "--z3rlimit 30"
fn promote_all (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (roots: array U64.t) (nroots: SZ.t)
  (#ph: erased (T.phase U64.t))
  requires is_minor minor 'md 'mb ** is_heap major 'g ** R.pts_to fp_ref 'fp ** Alloc.is_phase phase 'g (FAl.gph ph) **
           pts_to fwd_arr 'farr ** pts_to queue 'qv ** pts_to roots 'rs **
           pure (L.cpre_w (tl ph) (mst 'md 'mb) 'g 'fp 'rs /\
                 Gd.fields_gd (mst 'md 'mb) /\ Gd.roots_gd (mst 'md 'mb) 'rs /\
                 Seq.length 'farr == fwd_array_size /\
                 (forall (i: nat). i < fwd_array_size ==> Seq.index 'farr i == 0UL) /\
                 Seq.length 'qv == queue_size /\ SZ.v nroots == Seq.length 'rs)
  returns ok: bool
  ensures exists* g' fp' farr' qv'. is_minor minor 'md 'mb ** is_heap major g' ** R.pts_to fp_ref fp' **
          Alloc.is_phase phase g' (FAl.gph ph) **
          pts_to fwd_arr farr' ** pts_to queue qv' ** pts_to roots 'rs **
          pure (let cs = promote (tl ph) (mst 'md 'mb) 'g 'fp 'rs in
                ok == not (Fl.failed (tl ph) (mst 'md 'mb) 'g 'fp 'rs) /\
                g' == cs.major /\ fp' == cs.st /\
                Seq.length farr' == fwd_array_size /\ represents_fwd farr' cs.fwd /\
                Sim.sim (tl ph) (mst 'md 'mb) 'g cs)
{
  let mut back = 0sz;
  let mut oom = false;
  Sim.matches_init #U64.t 'g 'fp 'farr 'qv;
  Sim.sim_init (tl ph) (mst 'md 'mb) 'g 'fp 'rs;
  fold (cst major fp_ref phase ph fwd_arr queue back (Sim.init #U64.t 'g 'fp));
  fwd_roots minor major fp_ref phase fwd_arr queue back oom roots nroots #ph #'g #(Sim.init #U64.t 'g 'fp);
  scan_loop minor major fp_ref phase fwd_arr queue back oom
    #ph #'g #(forward_roots (tl ph) (mst 'md 'mb) (Sim.init #U64.t 'g 'fp) 'rs 0);
  unfold cst;
  with g fp farr q bk. assert (is_heap major g ** R.pts_to fp_ref fp ** pts_to fwd_arr farr ** pts_to queue q **
                               R.pts_to back bk **
                               pure (Sim.matches (promote (tl ph) (mst 'md 'mb) 'g 'fp 'rs) g fp farr q (SZ.v bk)));
  Sim.matches_elim (promote (tl ph) (mst 'md 'mb) 'g 'fp 'rs) g fp farr q (SZ.v bk);
  let failed = !oom;
  not failed
}
#pop-options

/// The nursery after the reset is the model's.
let reset_is (ms: minor_state)
  : Lemma (mst (Seq.create minor_heap_size 0uy) 0UL == minor_reset ms)
  = let r = minor_reset ms in
    assert (r.bump == 0UL);
    assert (r == { data = r.data; bump = r.bump })

/// **The minor collection**: exactly the model's `collect (fftal ph)`, the
/// phase record kept.  The forwarding array must be zero on entry.
#push-options "--z3rlimit 30"
fn minor_collect (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (roots: array U64.t) (nroots: SZ.t) (fwd_arr queue: array U64.t) (slots: array U64.t) (nslots: SZ.t)
  (#ph: erased (T.phase U64.t))
  requires is_minor minor 'md 'mb ** is_heap major 'g ** R.pts_to fp_ref 'fp ** Alloc.is_phase phase 'g (FAl.gph ph) **
           pts_to roots 'rs ** pts_to fwd_arr 'farr ** pts_to queue 'qv ** pts_to slots 'sl **
           pure (L.cpre_w (tl ph) (mst 'md 'mb) 'g 'fp 'rs /\
                 Gd.fields_gd (mst 'md 'mb) /\ Gd.roots_gd (mst 'md 'mb) 'rs /\
                 Seq.length 'farr == fwd_array_size /\
                 (forall (i: nat). i < fwd_array_size ==> Seq.index 'farr i == 0UL) /\
                 Seq.length 'qv == queue_size /\ SZ.v nroots == Seq.length 'rs /\
                 ref_table_sound_with (tl ph).free 'g 'sl (SZ.v nslots) /\
                 ref_table_covers_with (tl ph).free 'g 'sl (SZ.v nslots))
  returns ok: bool
  ensures exists* d' b' g' fp' rs' farr' qv'.
          is_minor minor d' b' ** is_heap major g' ** R.pts_to fp_ref fp' ** Alloc.is_phase phase g' (FAl.gph ph) **
          pts_to roots rs' ** pts_to fwd_arr farr' ** pts_to queue qv' ** pts_to slots 'sl **
          pure (let r = collect (tl ph) (mst 'md 'mb) 'g 'fp 'rs in
                ok == not (Fl.failed (tl ph) (mst 'md 'mb) 'g 'fp 'rs) /\
                g' == r.rmajor /\ fp' == r.rst /\ mst d' b' == r.rminor /\ rs' == r.rroots /\
                rs' == GP.rewrite_roots 'rs (promote (tl ph) (mst 'md 'mb) 'g 'fp 'rs).fwd)
{
  let ok = promote_all minor major fp_ref phase fwd_arr queue roots nroots #ph;
  with g1 farr1. assert (is_heap major g1 ** pts_to fwd_arr farr1);
  TwoPass.two_pass (tl ph) (mst 'md 'mb) 'g 'fp 'rs farr1 'sl (SZ.v nslots);
  update_promoted_objects major fwd_arr #(promote (tl ph) (mst 'md 'mb) 'g 'fp 'rs).fwd;
  rewrite_heap_slots major fwd_arr slots nslots #(promote (tl ph) (mst 'md 'mb) 'g 'fp 'rs).fwd;
  FFP.upd_heads g1 (in_use (tl ph).free g1) (promote (tl ph) (mst 'md 'mb) 'g 'fp 'rs).fwd;
  with g2. assert (is_heap major g2);
  GPr.phase_heads phase g2;
  rewrite_roots_impl roots fwd_arr nroots #(promote (tl ph) (mst 'md 'mb) 'g 'fp 'rs).fwd;
  minor_heap_reset minor;
  reset_is (mst 'md 'mb);
  ok
}
#pop-options
