/// ---------------------------------------------------------------------------
/// GC.Impl.FFForward - the Cheney forwarding step with the first-fit allocator
/// ---------------------------------------------------------------------------
///
/// Design doc §18.14 (option (c) of §18.11).  `GC.Impl.Pages.Forward` at the
/// first-fit state: every copy is allocated by akhil's `promote_one`
/// (`GC.Gen.Impl.Promote`: his first-fit allocation at the phase the record
/// holds, then the field copy), which is the model's
/// `Promote.promote_object (FFPromote.fftal ph)` (`FFCheney.promote_eq`).
/// It computes exactly the model's step `Promote.forward_one (fftal ph)` and
/// keeps the loop invariant `Sim.sim`; the loops are in `GC.Impl.FFCheney`.
///
/// As in the pages promotion, the nursery is read only where the promotion
/// follows: its run-time guards are asked at the followed addresses
/// (`Guard.gd_ok`), infix addresses only when followed safely
/// (`Follow.follow_ok`).  akhil's `minor_guards_complete` and
/// `minor_infix_wf`, about every nursery word, are not asked.

module GC.Impl.FFForward

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo
open GC.Spec.Base
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.Impl.MinorHeap
open GC.Gen.ForwardingArray
open GC.Impl.Heap
open GC.Spec.Pages.Promote

module R = Pulse.Lib.Reference
module SZ = FStar.SizeT
module U64 = FStar.UInt64
module Seq = FStar.Seq
module T = GC.Spec.Top.Iface
module Sim = GC.Spec.Pages.Promote.Sim
module CSim = GC.Gen.Cheney.Sim
module FW = GC.Spec.Pages.Promote.Follow
module Fl = GC.Spec.Pages.Promote.Fail
module Gd = GC.Spec.Pages.Promote.Guard
module FFP = GC.Spec.Top.FFPromote
module FAl = GC.Spec.Top.FFAlloc
module FCh = GC.Spec.Top.FFCheney
module Own = GC.Spec.Top.CodeFFOwn
module Alloc = GC.Impl.Allocator
module GPr = GC.Gen.Impl.Promote

#set-options "--fuel 0 --ifuel 0 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The state
/// ---------------------------------------------------------------------------

/// The allocator of the promotion: first-fit at the phase `ph`.
let tl (ph: T.phase U64.t) : tal U64.t = FFP.fftal ph

/// The major heap, the free list's head, the forwarding array and the queue
/// are the model state `cs`; the phase record holds akhil's phase of `ph`,
/// its caches derived from the heap.
let cst (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state) (ph: T.phase U64.t)
        (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (cs: gstate U64.t) : slprop =
  exists* (g: heap_state) (fp: U64.t) (farr q: Seq.seq U64.t) (bk: SZ.t).
    is_heap major g ** R.pts_to fp_ref fp ** Alloc.is_phase phase g (FAl.gph ph) **
    pts_to fwd_arr farr ** pts_to queue q ** R.pts_to back bk **
    pure (Sim.matches cs g fp farr q (SZ.v bk))

/// What every step assumes: the nursery's guards hold at the scanned fields
/// (`Guard.fields_gd`), and the loop invariant holds.
let pre (ph: T.phase U64.t) (ms: minor_state) (g0: heap) (cs: gstate U64.t) : prop =
  Gd.fields_gd ms /\ Sim.sim (tl ph) ms g0 cs

/// The nursery's state.
let mst (d: minor_heap) (b: U64.t) : minor_state = {data = d; bump = b}

/// akhil's: an address and a size in the nursery, times eight, do not overflow.
let minor_arith_no_overflow (addr wosize: nat)
  : Lemma (requires addr < minor_heap_size /\ wosize < minor_heap_size)
          (ensures wosize * 8 < pow2 64 /\ addr + wosize * 8 < pow2 64)
  = FStar.Math.Lemmas.lemma_mult_le_right 8 wosize minor_heap_size;
    FStar.Math.Lemmas.lemma_mult_le_right 8 minor_heap_size (pow2 57);
    assert_norm (pow2 57 * 8 == pow2 60);
    assert_norm (pow2 57 + pow2 60 < pow2 64)

/// A queue index fits a `size_t`.
let fits_queue (n: nat)
  : Lemma (requires n <= queue_size) (ensures SZ.fits n)
  = assert_norm (pow2 57 < pow2 64);
    SZ.fits_u64_implies_fits n

/// The forwarding entry of a nursery address.
inline_for_extraction
fn get_fwd (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (addr: U64.t)
  (#ph: erased (T.phase U64.t)) (#cs: erased (gstate U64.t))
  requires cst major fp_ref phase ph fwd_arr queue back cs **
           pure (U64.v addr >= 8 /\ U64.v addr < minor_heap_size /\ U64.v addr % 8 == 0)
  returns f: U64.t
  ensures cst major fp_ref phase ph fwd_arr queue back cs ** pure (f == cs.fwd addr)
{
  unfold cst;
  with g fp farr q bk. assert (is_heap major g ** R.pts_to fp_ref fp ** pts_to fwd_arr farr ** pts_to queue q ** R.pts_to back bk ** pure (Sim.matches cs g fp farr q (SZ.v bk)));
  Sim.matches_fwd cs g fp farr q (SZ.v bk) addr;
  let f = fwd_arr.(SZ.uint64_to_sizet (U64.div addr 8UL));
  fold (cst major fp_ref phase ph fwd_arr queue back cs);
  f
}

/// The back of the queue.
inline_for_extraction
fn get_back (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t)
  (#ph: erased (T.phase U64.t)) (#cs: erased (gstate U64.t))
  requires cst major fp_ref phase ph fwd_arr queue back cs
  returns b: SZ.t
  ensures cst major fp_ref phase ph fwd_arr queue back cs **
          pure (SZ.v b == Seq.length cs.queue /\ SZ.v b <= queue_size)
{
  unfold cst;
  let b = !back;
  fold (cst major fp_ref phase ph fwd_arr queue back cs);
  b
}

/// The queue at `s`, below the back.
inline_for_extraction
fn get_queue (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (s: SZ.t)
  (#ph: erased (T.phase U64.t)) (#cs: erased (gstate U64.t))
  requires cst major fp_ref phase ph fwd_arr queue back cs ** pure (SZ.v s < Seq.length cs.queue)
  returns x: U64.t
  ensures cst major fp_ref phase ph fwd_arr queue back cs **
          pure (SZ.v s < Seq.length cs.queue /\ x == Seq.index cs.queue (SZ.v s))
{
  unfold cst;
  with g fp farr q bk. assert (is_heap major g ** R.pts_to fp_ref fp ** pts_to fwd_arr farr ** pts_to queue q ** R.pts_to back bk ** pure (Sim.matches cs g fp farr q (SZ.v bk)));
  Sim.matches_queue cs g fp farr q (SZ.v bk) (SZ.v s);
  let x = queue.(s);
  fold (cst major fp_ref phase ph fwd_arr queue back cs);
  x
}

/// ---------------------------------------------------------------------------
/// One promotion: akhil's `promote_one`
/// ---------------------------------------------------------------------------

/// **Promote the nursery object `obj`** of `wz > 0` words: akhil's
/// `promote_one`, which is the model's `promote_object (fftal ph)`.  The
/// free list is ascending: the allocator's invariant gives it.
#push-options "--z3rlimit 30"
fn promote_ff (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (obj: U64.t) (wz: U64.t{U64.v wz > 0})
  (#ph: erased (T.phase U64.t)) (#g: erased heap_state) (#fp: erased U64.t)
  requires is_minor minor 'md 'mb ** is_heap major g ** R.pts_to fp_ref fp ** Alloc.is_phase phase g (FAl.gph ph) **
           pure ((tl ph).inv g fp /\ U64.v obj >= 8 /\ U64.v obj < minor_heap_size /\ U64.v obj % 8 == 0 /\
                 U64.v wz == minor_wosize (mst 'md 'mb) obj /\
                 U64.v obj + U64.v wz * 8 <= minor_heap_size)
  returns o: U64.t
  ensures exists* g' fp'. is_minor minor 'md 'mb ** is_heap major g' ** R.pts_to fp_ref fp' **
          Alloc.is_phase phase g' (FAl.gph ph) **
          pure (promote_object (tl ph) (mst 'md 'mb) g obj fp (U64.v wz) == (g', fp', o))
{
  Own.fl_of ph g fp;
  let o = GPr.promote_one minor major fp_ref phase obj;
  with md2 mb2 g' fp'. assert (is_minor minor md2 mb2 ** is_heap major g' ** R.pts_to fp_ref fp');
  rewrite (is_minor minor md2 mb2) as (is_minor minor 'md 'mb);
  FCh.promote_eq ph (mst 'md 'mb) g obj fp (U64.v wz);
  o
}
#pop-options

/// ---------------------------------------------------------------------------
/// The forwarding step, by branch
/// ---------------------------------------------------------------------------

/// A nursery object not yet forwarded: promote it, record it, queue it.
#push-options "--z3rlimit 30"
fn fwd_normal (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (oom_ref: R.ref bool) (addr: U64.t) (wz: U64.t)
  (#ph: erased (T.phase U64.t)) (#g0: erased heap) (#cs: erased (gstate U64.t))
  requires is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs ** R.pts_to oom_ref 'oom **
           pure (pre ph (mst 'md 'mb) g0 cs /\
                 Seq.mem addr (minor_objects (mst 'md 'mb)) /\ cs.fwd addr == 0UL /\
                 U64.v wz == minor_wosize (mst 'md 'mb) addr)
  ensures exists* oom'. is_minor minor 'md 'mb **
          cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) (mst 'md 'mb) cs addr) **
          R.pts_to oom_ref oom' ** pure (oom' == ('oom || Fl.fails_one (tl ph) (mst 'md 'mb) cs addr))
{
  Sim.sim_facts (tl ph) (mst 'md 'mb) g0 cs;
  minor_objects_valid (mst 'md 'mb) addr;
  minor_objects_body_bound (mst 'md 'mb) addr;
  minor_objects_not_infix (mst 'md 'mb) addr;
  Sim.sim_strict_room (tl ph) (mst 'md 'mb) g0 cs addr;
  unfold cst;
  with g fp farr q bk. assert (is_heap major g ** R.pts_to fp_ref fp ** pts_to fwd_arr farr ** pts_to queue q **
                               R.pts_to back bk ** pure (Sim.matches cs g fp farr q (SZ.v bk)));
  Sim.matches_elim cs g fp farr q (SZ.v bk);
  let o = promote_ff minor major fp_ref phase addr wz #ph #g #fp;
  with g' fp'. assert (is_heap major g' ** R.pts_to fp_ref fp');
  if (U64.eq o 0UL) {
    Sim.step_normal_oom (tl ph) (mst 'md 'mb) cs g fp addr g' fp';
    Fl.one_normal (tl ph) (mst 'md 'mb) cs addr g' fp' o;
    oom_ref := true;
    fold (cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) (mst 'md 'mb) cs addr))
  } else {
    Sim.step_normal_ok (tl ph) (mst 'md 'mb) cs g fp farr q (SZ.v bk) addr g' fp' o;
    Fl.one_normal (tl ph) (mst 'md 'mb) cs addr g' fp' o;
    fwd_arr.(SZ.uint64_to_sizet (U64.div addr 8UL)) <- o;
    let b = !back;
    fits_queue (SZ.v b + 1);
    queue.(b) <- addr;
    back := SZ.add b 1sz;
    fold (cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) (mst 'md 'mb) cs addr))
  }
}
#pop-options

/// An infix address whose closure `p` is forwarded, to `pf`: the same
/// offset in the copy.
#push-options "--z3rlimit 30"
fn fwd_infix_done (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (addr p pf: U64.t)
  (#ph: erased (T.phase U64.t)) (#ms: erased minor_state) (#g0: erased heap) (#cs: erased (gstate U64.t))
  requires cst major fp_ref phase ph fwd_arr queue back cs **
           pure (Sim.sim (tl ph) ms g0 cs /\ FW.follow_ok ms addr /\ cs.fwd addr == 0UL /\ is_infix_in_minor ms addr /\
                 p == infix_parent ms addr /\ pf == cs.fwd p /\ pf <> 0UL)
  ensures cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) ms cs addr) **
          pure (Fl.fails_one (tl ph) ms cs addr == false)
{
  unfold cst;
  with g fp farr q bk. assert (is_heap major g ** R.pts_to fp_ref fp ** pts_to fwd_arr farr ** pts_to queue q ** R.pts_to back bk ** pure (Sim.matches cs g fp farr q (SZ.v bk)));
  Sim.step_infix_fwd (tl ph) ms g0 cs g fp farr q (SZ.v bk) addr;
  Fl.one_infix_done (tl ph) ms cs addr;
  let v = U64.add pf (U64.sub addr p);
  fwd_arr.(SZ.uint64_to_sizet (U64.div addr 8UL)) <- v;
  fold (cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) ms cs addr))
}
#pop-options

/// An infix address whose closure `p` is not forwarded: promote the
/// closure, record and queue it, and the address at the same offset.
#push-options "--z3rlimit 30"
fn fwd_infix_new (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (oom_ref: R.ref bool) (addr p: U64.t)
  (#ph: erased (T.phase U64.t)) (#g0: erased heap) (#cs: erased (gstate U64.t))
  requires is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs ** R.pts_to oom_ref 'oom **
           pure (pre ph (mst 'md 'mb) g0 cs /\ FW.follow_ok (mst 'md 'mb) addr /\
                 cs.fwd addr == 0UL /\ is_infix_in_minor (mst 'md 'mb) addr /\
                 p == infix_parent (mst 'md 'mb) addr /\ cs.fwd p == 0UL)
  ensures exists* oom'. is_minor minor 'md 'mb **
          cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) (mst 'md 'mb) cs addr) **
          R.pts_to oom_ref oom' ** pure (oom' == ('oom || Fl.fails_one (tl ph) (mst 'md 'mb) cs addr))
{
  Sim.sim_facts (tl ph) (mst 'md 'mb) g0 cs;
  FW.parent_facts_at (mst 'md 'mb) addr;
  minor_objects_valid (mst 'md 'mb) p;
  minor_objects_body_bound (mst 'md 'mb) p;
  minor_objects_not_infix (mst 'md 'mb) p;
  Sim.sim_strict_room (tl ph) (mst 'md 'mb) g0 cs p;
  let wz = GPr.read_minor_wosize minor p;
  unfold cst;
  with g fp farr q bk. assert (is_heap major g ** R.pts_to fp_ref fp ** pts_to fwd_arr farr ** pts_to queue q **
                               R.pts_to back bk ** pure (Sim.matches cs g fp farr q (SZ.v bk)));
  Sim.matches_elim cs g fp farr q (SZ.v bk);
  let o = promote_ff minor major fp_ref phase p wz #ph #g #fp;
  with g' fp'. assert (is_heap major g' ** R.pts_to fp_ref fp');
  if (U64.eq o 0UL) {
    Sim.step_infix_oom (tl ph) (mst 'md 'mb) g0 cs g fp addr g' fp';
    Fl.one_infix_new (tl ph) (mst 'md 'mb) cs addr g' fp' o;
    oom_ref := true;
    fold (cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) (mst 'md 'mb) cs addr))
  } else {
    Sim.step_infix_new (tl ph) (mst 'md 'mb) g0 cs g fp farr q (SZ.v bk) addr g' fp' o;
    Fl.one_infix_new (tl ph) (mst 'md 'mb) cs addr g' fp' o;
    fwd_arr.(SZ.uint64_to_sizet (U64.div p 8UL)) <- o;
    let b = !back;
    fits_queue (SZ.v b + 1);
    queue.(b) <- p;
    back := SZ.add b 1sz;
    let v = U64.add o (U64.sub addr p);
    fwd_arr.(SZ.uint64_to_sizet (U64.div addr 8UL)) <- v;
    fold (cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) (mst 'md 'mb) cs addr))
  }
}
#pop-options

/// Nothing to do: the state is the step's.
ghost
fn skip (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (addr: U64.t)
  (#ph: erased (T.phase U64.t)) (#ms: erased minor_state) (#cs: erased (gstate U64.t))
  requires cst major fp_ref phase ph fwd_arr queue back cs **
           pure (cs.fwd addr <> 0UL \/ (~(is_infix_in_minor ms addr) /\ ~(Seq.mem addr (minor_objects ms))))
  ensures cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) ms cs addr) **
          pure (Fl.fails_one (tl ph) ms cs addr == false)
{
  Sim.step_skip (tl ph) ms cs addr;
  Fl.one_skip (tl ph) ms cs addr;
  rewrite (cst major fp_ref phase ph fwd_arr queue back cs)
       as (cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) ms cs addr))
}

/// An infix address: through its closure.
#push-options "--z3rlimit 30"
fn fwd_infix (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (oom_ref: R.ref bool) (addr: U64.t)
  (#ph: erased (T.phase U64.t)) (#g0: erased heap) (#cs: erased (gstate U64.t))
  requires is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs ** R.pts_to oom_ref 'oom **
           pure (pre ph (mst 'md 'mb) g0 cs /\ FW.follow_ok (mst 'md 'mb) addr /\
                 cs.fwd addr == 0UL /\ is_infix_in_minor (mst 'md 'mb) addr)
  ensures exists* oom'. is_minor minor 'md 'mb **
          cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) (mst 'md 'mb) cs addr) **
          R.pts_to oom_ref oom' ** pure (oom' == ('oom || Fl.fails_one (tl ph) (mst 'md 'mb) cs addr))
{
  Sim.sim_facts (tl ph) (mst 'md 'mb) g0 cs;
  FW.infix_parent_value_at (mst 'md 'mb) addr;
  FW.parent_facts_at (mst 'md 'mb) addr;
  let wz = GPr.read_minor_wosize minor addr;
  let p = U64.sub addr (U64.mul wz 8UL);
  let pf = get_fwd major fp_ref phase fwd_arr queue back p;
  if (U64.eq pf 0UL) {
    fwd_infix_new minor major fp_ref phase fwd_arr queue back oom_ref addr p #ph #g0 #cs
  } else {
    fwd_infix_done major fp_ref phase fwd_arr queue back addr p pf #ph #(mst 'md 'mb) #g0 #cs
  }
}
#pop-options

/// **Forward `addr`**: exactly the model's `forward_one (fftal ph)`.
/// Always inlined in C, as the pages step (plan §30.6).
#push-options "--z3rlimit 30"
[@@FStar.Attributes.CPrologue "KRML_MUSTINLINE"]
fn forward_if_minor (minor: minor_heap_t) (major: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref Alloc.phase_state)
  (fwd_arr queue: array U64.t) (back: R.ref SZ.t) (oom_ref: R.ref bool) (addr: U64.t)
  (#ph: erased (T.phase U64.t)) (#g0: erased heap) (#cs: erased (gstate U64.t))
  requires is_minor minor 'md 'mb ** cst major fp_ref phase ph fwd_arr queue back cs ** R.pts_to oom_ref 'oom **
           pure (pre ph (mst 'md 'mb) g0 cs /\ FW.follow_ok (mst 'md 'mb) addr /\
                 Gd.gd_ok (mst 'md 'mb) addr)
  ensures exists* oom'. is_minor minor 'md 'mb **
          cst major fp_ref phase ph fwd_arr queue back (forward_one (tl ph) (mst 'md 'mb) cs addr) **
          R.pts_to oom_ref oom' **
          pure (oom' == ('oom || Fl.fails_one (tl ph) (mst 'md 'mb) cs addr)) **
          pure (pre ph (mst 'md 'mb) g0 (forward_one (tl ph) (mst 'md 'mb) cs addr))
{
  Sim.sim_forward_one (tl ph) (mst 'md 'mb) g0 cs addr;
  Sim.sim_facts (tl ph) (mst 'md 'mb) g0 cs;
  if (U64.lt addr 8UL || U64.gte addr minor_heap_size_u64 || U64.rem addr 8UL <> 0UL) {
    CSim.not_minor_if_guards_fail (mst 'md 'mb) addr;
    skip major fp_ref phase fwd_arr queue back addr #ph #(mst 'md 'mb) #cs
  } else {
    let f = get_fwd major fp_ref phase fwd_arr queue back addr;
    if (f <> 0UL) {
      skip major fp_ref phase fwd_arr queue back addr #ph #(mst 'md 'mb) #cs
    } else {
      let tag = GPr.read_minor_tag minor addr;
      if (U64.eq tag 249UL) {
        fwd_infix minor major fp_ref phase fwd_arr queue back oom_ref addr #ph #g0 #cs
      } else {
        let wz = GPr.read_minor_wosize minor addr;
        if (U64.eq wz 0UL || U64.gte wz minor_heap_size_u64) {
          FStar.Classical.move_requires (minor_objects_body_bound (mst 'md 'mb)) addr;
          skip major fp_ref phase fwd_arr queue back addr #ph #(mst 'md 'mb) #cs
        } else {
          minor_arith_no_overflow (U64.v addr) (U64.v wz);
          if (U64.gt (U64.add addr (U64.mul wz 8UL)) minor_heap_size_u64) {
            CSim.not_minor_if_wosize_bounds_fail (mst 'md 'mb) addr;
            skip major fp_ref phase fwd_arr queue back addr #ph #(mst 'md 'mb) #cs
          } else {
            fwd_normal minor major fp_ref phase fwd_arr queue back oom_ref addr wz #ph #g0 #cs
          }
        }
      }
    }
  }
}
#pop-options
