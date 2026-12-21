/// ---------------------------------------------------------------------------
/// GC.Impl.Pages.TopRt - the pages wrappers as the OCaml runtime calls them
/// ---------------------------------------------------------------------------
///
/// Design doc §18.22.  The runtime's pages mode drives the pages code
/// through `GC.Impl.Pages.TopMark` (`crep3 c sty es`: the code's state
/// represents the configuration after the events `es`), so the page
/// invariant of every phase is proved, not trusted.  Six entry points
/// adapt the wrappers to what the runtime can give; each keeps `crep3`
/// (the first establishes it):
///   - `init_rt`: the start (`init3`) without zeroing the heap; its
///     precondition is that the heap is zero (the runtime's `calloc`);
///   - `alloc_rt`: `EAlloc` with every field one word that is not a young
///     pointer (the runtime's `Val_unit`), so the Fill remembers nothing
///     and the table needs no room (`alloc3` asks for room for every
///     field, a million words for `Array.make` of a million);
///   - `grow_rt`: the remembered table moved to a bigger array the caller
///     gives (`caml_modify` cannot run a minor collection, so a full table
///     grows, as 4.14's does); the old array is the caller's again;
///   - `minor_rt`: `EMinor` (`minor_run3`), the rewritten young roots
///     copied back into the caller's array, the collection's vector freed;
///   - `sweep_rt`: up to `budget` sweep steps (`sweep3`), `EEnd` included;
///   - `full_rt`: a whole cycle at once (stop-the-world): `start3`, one
///     unbounded mark slice (`slice3`), then the sweep to its end;
/// and `phase_rt` reads the phase code (0 idle, 1 marking, 2 sweeping),
/// which tells the runtime which wrapper it may call.  `TopMark` is used as
/// it is.

module GC.Impl.Pages.TopRt

#lang-pulse

open Pulse.Lib.Pervasives
open GC.Spec.Base
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.Impl.MinorHeap
open GC.Impl.Heap
open GC.Impl.Stack
open GC.Impl.Pages.State
open GC.Spec.Pages.Params
open GC.Spec.Pages.Layout
open GC.Spec.Top.Run

module U64 = FStar.UInt64
module U8 = FStar.UInt8
module SZ = FStar.SizeT
module R = Pulse.Lib.Reference
module A = Pulse.Lib.Array
module V = Pulse.Lib.Vec
module Seq = FStar.Seq
module L = FStar.List.Tot
module SB = GC.Spec.Base
module M = GC.Spec.Top.Heap
module T = GC.Spec.Top.Iface
module W = GC.Spec.Top.Word
module Abs = GC.Spec.Top.Abs
module BF = GC.Spec.Top.ByteFacts
module PAl = GC.Spec.Top.PagesAlloc
module AT = GC.Spec.Pages.AllocTag
module CP = GC.Spec.Top.CodePages
module CR = GC.Spec.Top.CodeRun
module CM = GC.Spec.Top.CodeMinor
module PMk = GC.Spec.Top.CodePagesMark
module Ph = GC.Spec.Phase
module MP = GC.Spec.MarkPhase
module MSI = GC.Gen.Impl.MarkSlice
module GI = GC.Gen.Incremental
module Y = GC.Spec.Top.Young
module LV = GC.Spec.Top.PagesLive
module FG = GC.Spec.Top.CodeFFGen
module Gl = GC.Spec.Top.CodeFFGlue
module Dup = GC.Spec.Top.CodeFFDup
module Own = GC.Spec.Top.CodePagesOwn
module FM0 = GC.Spec.Top.FFWMinor0
module FA = GC.Gen.ForwardingArray
module PT = GC.Impl.Pages.Top
module II = GC.Impl.Pages.Init
module IA = GC.Impl.Pages.AllocInc
module PK = GC.Impl.Pages.TopMark
module RA = GC.Spec.Top.RunApp
module PSw = GC.Spec.Top.PagesSweep
module Incr = GC.Spec.Pages.Incr

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The phase
/// ---------------------------------------------------------------------------

/// The phase codes.
let phase_codes (ph: T.phase PAl.pprog)
  : Lemma ((CP.phase_code ph == 0uy <==> T.Idle? ph) /\ (CP.phase_code ph == 1uy <==> T.Marking? ph) /\
           (CP.phase_code ph == 2uy <==> T.Sweeping? ph))
  = ()

/// **The phase code** of the configuration: 0 idle, 1 marking, 2 sweeping.
fn phase_rt (c: PK.pcs) (#sty: erased style) (#es: erased (list event))
  requires PK.crep3 c sty es
  returns p: U8.t
  ensures PK.crep3 c sty es **
          pure (p == CP.phase_code (CP.xc es).ph /\
                (p == 0uy <==> T.Idle? (CP.xc es).ph) /\ (p == 1uy <==> T.Marking? (CP.xc es).ph) /\
                (p == 2uy <==> T.Sweeping? (CP.xc es).ph))
{
  unfold PK.crep3;
  with d b tv n. assert (is_minor c.PK.mh d b ** A.pts_to c.PK.tb tv ** R.pts_to c.PK.tn n);
  unfold PT.crep;
  with x cv. assert (is_heap c.PK.heap (CP.hof x) ** R.pts_to c.PK.cr cv);
  let p = !c.PK.pr;
  phase_codes x.ph;
  fold (PT.crep c.PK.heap c.PK.t c.PK.pr c.PK.cr sty es);
  fold (PK.crep3 c sty es);
  p
}

/// The run's good-run fact, from the representation.
ghost fn good_of (c: PK.pcs) (#sty: erased style) (#es: erased (list event))
  requires PK.crep3 c sty es
  ensures PK.crep3 c sty es ** pure (CP.good sty es)
{
  unfold PK.crep3;
  with d b tv n. assert (is_minor c.PK.mh d b ** A.pts_to c.PK.tb tv ** R.pts_to c.PK.tn n);
  fold (PK.crep3 c sty es)
}

/// ---------------------------------------------------------------------------
/// The start, on a zero heap
/// ---------------------------------------------------------------------------

/// **`Pages.Top.init_top` without its `zero_heap`**: the heap is zero on
/// entry, so the layout step `init`, `pr := 0` and `cr := 0` remain.  (Under
/// the runtime's NULL-base trick `zero_heap` would write every byte of the
/// process below the end of the major heap; the runtime's heap is
/// `calloc`'d instead.)
fn init_top_zero (heap: heap_t) (t: pstate_t) (pr: R.ref U8.t) (cr: R.ref U64.t) (sty: erased style)
  requires is_heap heap PAl.zero_heap ** pages_raw t ** R.pts_to pr 'p0 ** R.pts_to cr 'c0
  returns ok: bool
  ensures (if ok then PT.crep heap t pr cr sty []
           else is_heap heap PAl.zero_heap ** pages_raw t ** R.pts_to pr 'p0 ** R.pts_to cr 'c0)
{
  let np = n_pages_u64 ();
  if (U64.gt np 0UL) {
    II.init heap t;
    pr := 0uy;
    cr := 0UL;
    CP.init_cfg sty;
    with g' st'. assert (is_heap heap g' ** pages_st t st');
    rewrite (is_heap heap g') as (is_heap heap (CP.hof (CP.xc [])));
    rewrite (pages_st t st') as (pages_st t (CP.sof (CP.xc [])).ps);
    rewrite (R.pts_to pr 0uy) as (R.pts_to pr (CP.phase_code (CP.xc []).ph));
    fold (PT.crep heap t pr cr sty []);
    true
  } else {
    false
  }
}

/// **The start, as the runtime calls it** (design doc §18.22, option 2):
/// `TopMark.init3` on a heap that is zero on entry, without zeroing it.
/// When there is a page, the initial configuration, an empty nursery and
/// table; the mark state, set up off by the caller (stack empty, flag down,
/// no position), stays off.  That the heap is zero is the caller's
/// obligation (the runtime's `calloc`).
fn init_rt (c: PK.pcs) (sty: erased style)
  requires is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 'p0 ** R.pts_to c.PK.cr 'c0 **
           is_minor c.PK.mh 'd 'b ** A.pts_to c.PK.tb 'tv ** R.pts_to c.PK.tn 'n **
           PK.mstate c 'g Ph.Idle MP.scan_none ** pure (Seq.length 'tv == SZ.v c.PK.tcap)
  returns ok: bool
  ensures (if ok then PK.crep3 c sty []
           else is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 'p0 ** R.pts_to c.PK.cr 'c0 **
                is_minor c.PK.mh 'd 'b ** A.pts_to c.PK.tb 'tv ** R.pts_to c.PK.tn 'n **
                PK.mstate c 'g Ph.Idle MP.scan_none)
{
  let ok = init_top_zero c.PK.heap c.PK.t c.PK.pr c.PK.cr sty;
  if ok {
    rewrite (if ok then PT.crep c.PK.heap c.PK.t c.PK.pr c.PK.cr sty []
             else is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 'p0 ** R.pts_to c.PK.cr 'c0)
         as (PT.crep c.PK.heap c.PK.t c.PK.pr c.PK.cr sty []);
    unfold PT.crep;
    with x cv. assert (is_heap c.PK.heap (CP.hof x) ** R.pts_to c.PK.cr cv);
    fold (PT.crep c.PK.heap c.PK.t c.PK.pr c.PK.cr sty []);
    minor_heap_reset c.PK.mh;
    c.PK.tn := 0sz;
    PK.init_side3 sty 'tv;
    PK.ms_off c 'g (CP.hof (CP.xc [])) Ph.Idle (Own.pph (CP.xc []).ph) MP.scan_none;
    rewrite (PK.mstate c (CP.hof (CP.xc [])) (Own.pph (CP.xc []).ph) MP.scan_none)
         as (PK.mstate c (CP.hof (CP.xc [])) (Own.pph (CP.xc []).ph) (FG.spof (scan_of (CP.xc []))));
    fold (PK.mof c []);
    fold (PK.crep3 c sty []);
    rewrite (PK.crep3 c sty [])
         as (if ok then PK.crep3 c sty []
             else is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 'p0 ** R.pts_to c.PK.cr 'c0 **
                  is_minor c.PK.mh 'd 'b ** A.pts_to c.PK.tb 'tv ** R.pts_to c.PK.tn 'n **
                  PK.mstate c 'g Ph.Idle MP.scan_none);
    ok
  } else {
    rewrite (if ok then PT.crep c.PK.heap c.PK.t c.PK.pr c.PK.cr sty []
             else is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 'p0 ** R.pts_to c.PK.cr 'c0)
         as (is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 'p0 ** R.pts_to c.PK.cr 'c0);
    rewrite (is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 'p0 ** R.pts_to c.PK.cr 'c0 **
             is_minor c.PK.mh 'd 'b ** A.pts_to c.PK.tb 'tv ** R.pts_to c.PK.tn 'n **
             PK.mstate c 'g Ph.Idle MP.scan_none)
         as (if ok then PK.crep3 c sty []
             else is_heap c.PK.heap PAl.zero_heap ** pages_raw c.PK.t ** R.pts_to c.PK.pr 'p0 ** R.pts_to c.PK.cr 'c0 **
                  is_minor c.PK.mh 'd 'b ** A.pts_to c.PK.tb 'tv ** R.pts_to c.PK.tn 'n **
                  PK.mstate c 'g Ph.Idle MP.scan_none);
    ok
  }
}

/// ---------------------------------------------------------------------------
/// Allocation with a constant Fill
/// ---------------------------------------------------------------------------

/// `n` copies of `v`: the Fill of `alloc_rt`.
[@@noextract_to "krml"]
noextract
let rec rep (n: nat) (v: M.value) : Tot (list M.value) (decreases n) =
  if n = 0 then [] else v :: rep (n - 1) v

#push-options "--fuel 1"
let rec rep_len (n: nat) (v: M.value) : Lemma (ensures L.length (rep n v) == n) (decreases n)
  = if n = 0 then () else rep_len (n - 1) v

let rec rep_index (n: nat) (v: M.value) (i: nat)
  : Lemma (requires i < L.length (rep n v)) (ensures L.index (rep n v) i == v) (decreases n)
  = if i = 0 then () else rep_index (n - 1) v (i - 1)

/// A Fill with no young word remembers no field.
let rec ynew_const (m: nat) (sc: bool) (n: nat) (w: U64.t) (k: nat)
  : Lemma (requires not (W.is_young_w w))
          (ensures CM.ynew_s m sc (Seq.create n w) k == [])
          (decreases (if k >= n then 0 else n - k))
  = if k >= n then () else ynew_const m sc n w (k + 1)
#pop-options

/// The Fill's words and values.
let rep_words (n: nat) (v: M.value) (w: U64.t)
  : Lemma (requires w == W.concv v)
          (ensures L.length (rep n v) == n /\ Seq.length (Seq.create n w) == n /\
                   (forall (i: nat). i < n ==> Seq.index (Seq.create n w) i == W.concv (L.index (rep n v) i)) /\
                   (forall (i: nat). i < n ==> w == W.concv (L.index (rep n v) i)))
  = rep_len n v;
    let ix (i: nat) : Lemma (i < n ==> w == W.concv (L.index (rep n v) i))
      = if i < n then rep_index n v i in
    FStar.Classical.forall_intro ix

/// The Fill with one word: `w` into each field of the block whose first
/// field is at `o` (`Pages.Top.fill`, from a constant).
fn fill_const (heap: heap_t) (o: U64.t) (wz: U64.t) (w: U64.t) (m: erased nat) (vs: erased (list M.value))
  requires is_heap heap 'g **
           pure (Abs.pos m + 8 == U64.v o /\ U64.v o + 8 * U64.v wz <= SB.heap_size /\
                 L.length vs == U64.v wz /\
                 (forall (i: nat). i < U64.v wz ==> w == W.concv (L.index vs i)))
  ensures is_heap heap (CP.fill_from 'g m 0 vs)
{
  CP.ldrop_zero (reveal vs);
  let mut k = 0UL;
  while (U64.lt !k wz)
    invariant exists* vk g1.
      R.pts_to k vk ** is_heap heap g1 **
      pure (U64.v vk <= U64.v wz /\
            CP.fill_from g1 m (U64.v vk) (CP.ldrop (U64.v vk) vs) == CP.fill_from 'g m 0 vs)
    decreases (U64.v wz - U64.v !k)
  {
    let vk = !k;
    with g1. assert (is_heap heap g1);
    CP.fill_step g1 m (U64.v vk) vs;
    CP.field_addr (U64.v o) m (U64.v vk);
    let a : hp_addr = U64.add o (U64.mul 8UL vk);
    U64.v_inj a (Abs.hp (m + 1 + U64.v vk));
    write_word heap a w;
    k := U64.add vk 1UL
  };
  with g1. assert (is_heap heap g1);
  CP.fill_done g1 m vs;
  rewrite (is_heap heap g1) as (is_heap heap (CP.fill_from 'g m 0 vs))
}

/// `EAlloc` with a constant Fill (`Pages.Top.alloc_top`, from a constant).
fn alloc_top_const (heap: heap_t) (t: pstate_t) (pr: R.ref U8.t) (cr: R.ref U64.t)
  (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256}) (w: U64.t)
  (#sty: erased style) (#es: erased (list event)) (vs: erased (list M.value))
  requires PT.crep heap t pr cr sty es **
           pure (L.length vs == U64.v wz /\
                 (forall (i: nat). i < U64.v wz ==> w == W.concv (L.index vs i)) /\
                 CR.allowed CP.pc sty (CP.xc es) (EAlloc (U64.v wz) (U64.v tag) vs))
  returns o: U64.t
  ensures PT.crep heap t pr cr sty (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]) **
          pure (o == 0UL ==> CP.xc (L.append es [EAlloc (U64.v wz) (U64.v tag) vs]) == CP.xc es) **
          pure (let x = CP.xc es in
                let (_, _, o') = AT.alloc_tag (PAl.iph x.ph) (CP.hof x) (CP.sof x).ps (U64.v wz) (PAl.tg (U64.v tag)) in
                o == o')
{
  unfold PT.crep;
  with x c. assert (is_heap heap (CP.hof x) ** R.pts_to cr c);
  CP.good_inv sty es;
  CP.tg_eq tag;
  CP.marking_code x.ph;
  let phc = !pr;
  let o = IA.alloc_ph heap t wz tag (phc = 1uy) #(PAl.iph x.ph) #((CP.sof x).ps);
  with g' st'. assert (is_heap heap g' ** pages_st t st');
  if (o = 0UL) {
    CP.alloc_none sty es (U64.v wz) (U64.v tag) vs;
    CP.snoc sty es (EAlloc (U64.v wz) (U64.v tag) vs);
    rewrite (is_heap heap g') as (is_heap heap (CP.hof (CP.xc (L.append es [(EAlloc (U64.v wz) (U64.v tag) vs)]))));
    rewrite (pages_st t st') as (pages_st t (CP.sof (CP.xc (L.append es [(EAlloc (U64.v wz) (U64.v tag) vs)]))).ps);
    rewrite (R.pts_to pr (CP.phase_code x.ph)) as (R.pts_to pr (CP.phase_code (CP.xc (L.append es [(EAlloc (U64.v wz) (U64.v tag) vs)])).ph));
    fold (PT.crep heap t pr cr sty (L.append es [(EAlloc (U64.v wz) (U64.v tag) vs)]));
    o
  } else {
    CP.alloc_some sty es (U64.v wz) (U64.v tag) vs;
    fill_const heap o wz w (BF.maddr o) vs;
    CP.snoc sty es (EAlloc (U64.v wz) (U64.v tag) vs);
    rewrite (is_heap heap (CP.fill_from g' (BF.maddr o) 0 vs))
         as (is_heap heap (CP.hof (CP.xc (L.append es [(EAlloc (U64.v wz) (U64.v tag) vs)]))));
    rewrite (pages_st t st') as (pages_st t (CP.sof (CP.xc (L.append es [(EAlloc (U64.v wz) (U64.v tag) vs)]))).ps);
    rewrite (R.pts_to pr (CP.phase_code x.ph)) as (R.pts_to pr (CP.phase_code (CP.xc (L.append es [(EAlloc (U64.v wz) (U64.v tag) vs)])).ph));
    fold (PT.crep heap t pr cr sty (L.append es [(EAlloc (U64.v wz) (U64.v tag) vs)]));
    o
  }
}

/// The event of `alloc_rt`.
[@@noextract_to "krml"]
noextract
let ealloc (wz: M.size_t) (tag: M.tag_t) (v: M.value) : event = EAlloc wz tag (rep wz v)

/// **`EAlloc`, every field the word `w`** (not a young pointer: the
/// runtime's `Val_unit`): the page allocation of the phase and the Fill.
/// The Fill remembers nothing, so the table is not touched and needs no
/// room.  Returns the block's first-field address, or 0 when there is no
/// room in the heap (then the configuration does not change).
#push-options "--z3rlimit 40"
fn alloc_rt (c: PK.pcs) (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256}) (w: U64.t)
  (#sty: erased style) (#es: erased (list event)) (v: erased M.value)
  requires PK.crep3 c sty es **
           pure (w == W.concv v /\ not (W.is_young_w w) /\
                 CR.allowed CP.pc sty (CP.xc es) (ealloc (U64.v wz) (U64.v tag) v))
  returns o: U64.t
  ensures PK.crep3 c sty (L.append es [ealloc (U64.v wz) (U64.v tag) v]) **
          pure ((o == 0UL ==> CP.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v]) == CP.xc es) /\
                (let x = CP.xc es in
                 let (_, _, o') = AT.alloc_tag (PAl.iph x.ph) (CP.hof x) (CP.sof x).ps (U64.v wz) (PAl.tg (U64.v tag)) in
                 o == o'))
{
  unfold PK.crep3;
  with d b tv n. assert (is_minor c.PK.mh d b ** A.pts_to c.PK.tb tv ** R.pts_to c.PK.tn n);
  unfold PK.mof;
  unfold PK.mstate;
  with st ov cc f r mw. assert (is_gray_stack c.PK.stk st ** R.pts_to c.PK.ovr ov **
    R.pts_to c.PK.mcur cc ** R.pts_to c.PK.mfld f ** R.pts_to c.PK.mrc r ** R.pts_to c.PK.mwr mw);
  rep_words (U64.v wz) v w;
  PK.alloc_side3 sty es (U64.v wz) (U64.v tag) (rep (U64.v wz) v) (Seq.create (U64.v wz) w)
    d b tv (SZ.v n) st ov (MSI.pos cc f r);
  let o = alloc_top_const c.PK.heap c.PK.t c.PK.pr c.PK.cr wz tag w (rep (U64.v wz) v);
  fold (PK.mstate c (CP.hof (CP.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))
          (Own.pph (CP.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])).ph)
          (FG.spof (scan_of (CP.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))));
  fold (PK.mof c (L.append es [ealloc (U64.v wz) (U64.v tag) v]));
  if (o = 0UL) {
    fold (PK.crep3 c sty (L.append es [ealloc (U64.v wz) (U64.v tag) v]));
    o
  } else {
    ynew_const (BF.maddr o) (U64.v tag < 251) (U64.v wz) w 0;
    L.append_l_nil (CP.xc es).w.crem;
    fold (PK.crep3 c sty (L.append es [ealloc (U64.v wz) (U64.v tag) v]));
    o
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// A bigger table
/// ---------------------------------------------------------------------------

/// The table is its first `n` words.
let tbl_prefix (tv tv': Seq.seq U64.t) (n: nat) (rem: list M.slot)
  : Lemma (requires Gl.tbl_e tv n rem /\ n <= Seq.length tv' /\
                    (forall (j: nat). j < n ==> Seq.index tv' j == Seq.index tv j))
          (ensures Gl.tbl_e tv' n rem)
  = eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl rem
    with assert (Dup.tbl_d tv' n sl rem)

/// The state with another table.
let with_tbl (c: PK.pcs) (nt: A.array U64.t) (ncap: SZ.t) : PK.pcs =
  { PK.heap = c.PK.heap; PK.t = c.PK.t; PK.pr = c.PK.pr; PK.cr = c.PK.cr; PK.mh = c.PK.mh;
    PK.tb = nt; PK.tcap = ncap; PK.tn = c.PK.tn; PK.stk = c.PK.stk; PK.ovr = c.PK.ovr;
    PK.mcur = c.PK.mcur; PK.mfld = c.PK.mfld; PK.mrc = c.PK.mrc; PK.mwr = c.PK.mwr }

/// **The table moved to `nt`**, an array of `ncap` words, no fewer than
/// the table's: its slots copied, the configuration the same.  Returns the
/// state with the new table; the old array is the caller's.
fn grow_rt (c: PK.pcs) (nt: A.array U64.t) (ncap: SZ.t)
  (#nv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  requires PK.crep3 c sty es ** A.pts_to nt nv **
           pure (Seq.length nv == SZ.v ncap /\ SZ.v c.PK.tcap <= SZ.v ncap)
  returns c': PK.pcs
  ensures PK.crep3 c' sty es ** (exists* tv. A.pts_to c.PK.tb tv) ** pure (c' == with_tbl c nt ncap)
{
  unfold PK.crep3;
  with d b tv n. assert (is_minor c.PK.mh d b ** A.pts_to c.PK.tb tv ** R.pts_to c.PK.tn n);
  let nv0 = !c.PK.tn;
  Gl.tbl_e_len tv (SZ.v nv0) (CP.xc es).w.crem;
  PK.copy_into c.PK.tb nt 0sz nv0;
  with nv'. assert (A.pts_to nt nv');
  tbl_prefix tv nv' (SZ.v nv0) (CP.xc es).w.crem;
  let c' = with_tbl c nt ncap;
  rewrite (PT.crep c.PK.heap c.PK.t c.PK.pr c.PK.cr sty es)
       as (PT.crep c'.PK.heap c'.PK.t c'.PK.pr c'.PK.cr sty es);
  unfold PK.mof;
  unfold PK.mstate;
  with st ov cc f r mw. assert (is_gray_stack c.PK.stk st ** R.pts_to c.PK.ovr ov **
    R.pts_to c.PK.mcur cc ** R.pts_to c.PK.mfld f ** R.pts_to c.PK.mrc r ** R.pts_to c.PK.mwr mw);
  rewrite (is_gray_stack c.PK.stk st) as (is_gray_stack c'.PK.stk st);
  rewrite (R.pts_to c.PK.ovr ov) as (R.pts_to c'.PK.ovr ov);
  rewrite (R.pts_to c.PK.mcur cc) as (R.pts_to c'.PK.mcur cc);
  rewrite (R.pts_to c.PK.mfld f) as (R.pts_to c'.PK.mfld f);
  rewrite (R.pts_to c.PK.mrc r) as (R.pts_to c'.PK.mrc r);
  rewrite (R.pts_to c.PK.mwr mw) as (R.pts_to c'.PK.mwr mw);
  fold (PK.mstate c' (CP.hof (CP.xc es)) (Own.pph (CP.xc es).ph) (FG.spof (scan_of (CP.xc es))));
  fold (PK.mof c' es);
  rewrite (is_minor c.PK.mh d b) as (is_minor c'.PK.mh d b);
  rewrite (A.pts_to nt nv') as (A.pts_to c'.PK.tb nv');
  rewrite (R.pts_to c.PK.tn n) as (R.pts_to c'.PK.tn n);
  fold (PK.crep3 c' sty es);
  c'
}

/// ---------------------------------------------------------------------------
/// The minor collection
/// ---------------------------------------------------------------------------

/// The young roots after the collection: the first `kof es` words of the
/// collection's roots (`Own.roots_after`).
let roots_back (es: list event) (mr yv': Seq.seq U64.t) : prop =
  exists (rs2: Seq.seq U64.t). Own.roots_after es mr rs2 /\ yv' == Seq.slice rs2 0 (Own.kof es)

/// **`EMinor`** (`minor_run3`): the collection on the program's young roots
/// `yv` (in the model's order) and the table's slots, the table emptied;
/// when it succeeds, the rewritten young roots are copied back into `yr`,
/// in order.  Returns false when an allocation of the collection failed
/// (never on the empty nursery): the model's `OutOfRoom`, and the run has
/// stopped.  The forwarding array and the queue are scratch space.
#push-options "--z3rlimit 40"
fn minor_rt (c: PK.pcs) (fa q yr: A.array U64.t) (k0: SZ.t)
  (#yv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  (mr: erased (Seq.seq U64.t))
  requires PK.crep3 c sty es ** A.pts_to fa 'fv ** A.pts_to q 'qv ** A.pts_to yr yv **
           pure (Seq.length 'fv == FA.fwd_array_size /\ Seq.length 'qv == FA.queue_size /\
                 Seq.length yv == SZ.v k0 /\
                 yv == LV.yroots (Y.ycabs (CP.xc es).w.cyng) (CP.xc es).w.croots /\
                 SZ.fits (SZ.v k0 + SZ.v c.PK.tcap))
  returns ok: bool
  ensures (exists* fv' qv' yv'. A.pts_to fa fv' ** A.pts_to q qv' ** A.pts_to yr yv' **
             pure (Seq.length yv' == SZ.v k0 /\ (ok ==> roots_back es mr yv'))) **
          (if ok then PK.crep3 c sty (L.append es [EMinor]) else PK.stopped3 c sty (L.append es [EMinor])) **
          pure (((CP.xc es).w.cyng == FM0.ms0 ==> ok) /\
                (ok ==> CP.xc (L.append es [EMinor]) == step CP.pc (CP.xc es) EMinor /\
                        (CP.xc (L.append es [EMinor])).ph == (CP.xc es).ph /\
                        (CP.xc (L.append es [EMinor])).w.cyng == minor_reset (CP.xc es).w.cyng /\
                        (CP.xc (L.append es [EMinor])).w.crem == []))
{
  let mut okr = false;
  let rv = PK.minor_run3 c fa q yr k0 okr mr;
  with fv' qv' rs2 okv. assert (A.pts_to fa fv' ** A.pts_to q qv' ** R.pts_to okr okv ** V.pts_to rv rs2);
  let ok = !okr;
  if ok {
    rewrite (if okv then PK.crep3 c sty (L.append es [EMinor]) else PK.stopped3 c sty (L.append es [EMinor]))
         as (PK.crep3 c sty (L.append es [EMinor]));
    V.to_array_pts_to rv;
    PK.copy_into (V.vec_to_array rv) yr 0sz k0;
    with yv'. assert (A.pts_to yr yv');
    assert (pure (Seq.equal yv' (Seq.slice rs2 0 (SZ.v k0))));
    V.to_vec_pts_to rv;
    V.free rv;
    ok
  } else {
    rewrite (if okv then PK.crep3 c sty (L.append es [EMinor]) else PK.stopped3 c sty (L.append es [EMinor]))
         as (PK.stopped3 c sty (L.append es [EMinor]));
    V.free rv;
    ok
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// The sweep
/// ---------------------------------------------------------------------------

/// The next unit from the cursor is not before it (as
/// `CodePagesExample.nextu_ge`).
#push-options "--fuel 1"
let rec nextu_ge (pm: GC.Spec.Pages.Map.page_map) (c: nat)
  : Lemma (requires c <= n_pages) (ensures PSw.nextu pm c >= c)
          (decreases (n_pages - c))
  = if c >= n_pages then ()
    else if Incr.sweeps pm c then ()
    else nextu_ge pm (c + 1)
#pop-options

/// The last event of a run was allowed where it ran (as
/// `CodePagesExample.allowed_last`).
#push-options "--fuel 1"
let allowed_last (sty: style) (es: list event) (e: event)
  : Lemma (requires CP.good sty (L.append es [e])) (ensures CR.allowed CP.pc sty (CP.xc es) e)
  = let n = L.length es in
    let es' = L.append es [e] in
    L.append_length es [e];
    RA.take_app_le n es [e];
    CR.take_all es;
    L.append_l_nil es;
    RA.at_pre CP.pc W.msize W.ywords es' n [] n;
    RA.index_app_ge es [e] 0
#pop-options

/// The sweep's cursor.
let scur (x: config CP.pc) : GTot nat = match x.ph with T.Sweeping p -> p.cur | _ -> 0

/// **A sweep step moves the cursor past the unit it sweeps; the end makes
/// the run idle; from the last page on, the step is the end** (as
/// `CodePagesExample.sweep_moves`).
#push-options "--z3rlimit 40"
let sweep_moves (sty: style) (es: list event) (more: bool)
  : Lemma (requires CP.good sty es /\ T.Sweeping? (CP.xc es).ph /\
                    CP.good sty (L.append es [if more then ESweep else EEnd]) /\
                    CP.xc (L.append es [if more then ESweep else EEnd]) == step CP.pc (CP.xc es) (if more then ESweep else EEnd))
          (ensures (let x' = CP.xc (L.append es [if more then ESweep else EEnd]) in
                    (more ==> T.Sweeping? x'.ph /\ scur x' > scur (CP.xc es)) /\
                    (not more ==> T.Idle? x'.ph) /\
                    (scur (CP.xc es) >= n_pages ==> more == false)))
  = let x = CP.xc es in
    if more then begin
      let p = T.Sweeping?._0 x.ph in
      let pm = (CP.sof x).ps.pm in
      allowed_last sty es ESweep;
      CP.done_iff sty es;
      if p.cur >= n_pages then CP.nextu_end pm p.cur
      else begin
        nextu_ge pm p.cur;
        CP.sweep_cfg x
      end
    end
#pop-options

/// **Up to `budget` sweep steps** (`sweep3`): `ESweep`s, then `EEnd` when
/// the sweep is done.  Returns true when the sweep has ended (the run is
/// idle), false when the budget ran out first (the run still sweeps).  A
/// budget above the number of pages always ends it.
#push-options "--z3rlimit 40"
fn sweep_rt (c: PK.pcs) (budget: U64.t) (#sty: erased style) (#es: erased (list event))
  requires PK.crep3 c sty es ** pure (T.Sweeping? (CP.xc es).ph)
  returns fin: bool
  ensures exists* (tl: list event). PK.crep3 c sty (L.append es tl) **
          pure ((fin ==> T.Idle? (CP.xc (L.append es tl)).ph) /\
                (not fin ==> T.Sweeping? (CP.xc (L.append es tl)).ph) /\
                (U64.v budget > n_pages ==> fin))
{
  L.append_l_nil (reveal es);
  rewrite (PK.crep3 c sty es) as (PK.crep3 c sty (L.append es []));
  let mut more = true;
  let mut i = 0UL;
  while (!more && U64.lt !i budget)
    invariant exists* (mv: bool) (vi: U64.t) (tl: list event).
      R.pts_to more mv ** R.pts_to i vi ** PK.crep3 c sty (L.append es tl) **
      pure (U64.v vi <= U64.v budget /\
            (mv ==> T.Sweeping? (CP.xc (L.append es tl)).ph /\ scur (CP.xc (L.append es tl)) >= U64.v vi /\
                    U64.v vi <= n_pages) /\
            (not mv ==> T.Idle? (CP.xc (L.append es tl)).ph))
    decreases (U64.v budget - U64.v !i)
  {
    with tl. assert (PK.crep3 c sty (L.append es tl));
    let vi = !i;
    good_of c;
    let m = PK.sweep3 c;
    good_of c;
    sweep_moves sty (L.append es tl) m;
    L.append_assoc es tl [if m then ESweep else EEnd];
    rewrite (PK.crep3 c sty (L.append (L.append es tl) [if m then ESweep else EEnd]))
         as (PK.crep3 c sty (L.append es (L.append tl [if m then ESweep else EEnd])));
    more := m;
    i := U64.add vi 1UL
  };
  let m = !more;
  not m
}
#pop-options

/// ---------------------------------------------------------------------------
/// A whole cycle
/// ---------------------------------------------------------------------------

/// The all-ones budget is unbounded.
let unb (_: unit) : Lemma (GI.unbounded (U64.v 0xFFFFFFFFFFFFFFFFUL)) =
  assert_norm (pow2 64 - 1 == 0xFFFFFFFFFFFFFFFF)

/// The events after the cycle's start: the slice's (its moves, when it made
/// some), the hand-over, then the sweep's.
[@@noextract_to "krml"]
noextract
let rest_of (es: list event) (g2: SB.heap) (sp2: MP.scan_pos) (tl: list event) : GTot (list event) =
  let mvs = PMk.slice_mvs es g2 sp2 in
  L.append (L.append (if Cons? mvs then [ESlice mvs] else []) [EHandover]) tl

#push-options "--fuel 2 --ifuel 2"
let rest_eq (es: list event) (g2: SB.heap) (sp2: MP.scan_pos) (tl: list event)
  : Lemma (L.append (PK.slice_es es g2 sp2 true) tl == L.append es (rest_of es g2 sp2 tl) /\
           L.memP EHandover (rest_of es g2 sp2 tl))
  = let mvs = PMk.slice_mvs es g2 sp2 in
    let a = if Cons? mvs then [ESlice mvs] else [] in
    L.append_l_nil es;
    L.append_assoc es a [EHandover];
    L.append_assoc es (L.append a [EHandover]) tl;
    L.append_memP a [EHandover] EHandover;
    L.append_memP (L.append a [EHandover]) tl EHandover
#pop-options

/// The sweep, to its end: a budget above the number of pages.
fn sweep_all (c: PK.pcs) (#sty: erased style) (#es: erased (list event))
  requires PK.crep3 c sty es ** pure (T.Sweeping? (CP.xc es).ph)
  ensures exists* (tl: list event). PK.crep3 c sty (L.append es tl) ** pure (T.Idle? (CP.xc (L.append es tl)).ph)
{
  n_pages_small ();
  FStar.Math.Lemmas.pow2_lt_compat 64 54;
  let np = n_pages_u64 ();
  let fin = sweep_rt c (U64.add np 1UL);
  ()
}

/// The run after the cycle's start.
let started (es: list event) : GTot (list event) = L.append (L.append es [EMinor]) [EStart]

/// What a whole cycle ends with: the run after the start, then the rest of
/// the cycle up to its end (a hand-over on the way), idle again.
let cycled (c: PK.pcs) (sty: style) (es: list event) : slprop =
  exists* (rest: list event).
    PK.crep3 c sty (L.append (started es) rest) **
    pure (L.memP EHandover rest /\ T.Idle? (CP.xc (L.append (started es) rest)).ph)

/// **A whole cycle, stop-the-world** (idle only): `start3` (`EMinor` on the
/// young roots `yv` and the table, then `EStart` on the rewritten young
/// roots and the major roots `mrv`), one unbounded mark slice, which ends
/// marking and hands over to the sweep, then the sweep to its end.  Returns
/// false when an allocation of the minor collection failed (never on the
/// empty nursery): the model's `OutOfRoom`, and the run has stopped.
#push-options "--z3rlimit 40"
fn full_rt (c: PK.pcs) (fa q yr: A.array U64.t) (k0: SZ.t) (mra: A.array U64.t) (km: SZ.t)
  (#p #pm: perm) (#yv #mrv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  requires PK.crep3 c sty es ** A.pts_to fa 'fv ** A.pts_to q 'qv ** A.pts_to yr #p yv ** A.pts_to mra #pm mrv **
           pure (Seq.length 'fv == FA.fwd_array_size /\ Seq.length 'qv == FA.queue_size /\
                 Seq.length yv == SZ.v k0 /\
                 yv == LV.yroots (Y.ycabs (CP.xc es).w.cyng) (CP.xc es).w.croots /\
                 SZ.fits (SZ.v k0 + SZ.v c.PK.tcap) /\ SZ.fits (SZ.v k0 + SZ.v km) /\
                 Seq.length mrv == SZ.v km /\ Own.mr_ok es mrv /\ T.Idle? (CP.xc es).ph)
  returns ok: bool
  ensures (exists* fv' qv'. A.pts_to fa fv' ** A.pts_to q qv') ** A.pts_to yr #p yv ** A.pts_to mra #pm mrv **
          (if ok then cycled c sty es else PK.stopped3 c sty (L.append es [EMinor])) **
          pure ((CP.xc es).w.cyng == FM0.ms0 ==> ok)
{
  let ok = PK.start3 c fa q yr k0 mra km;
  if ok {
    rewrite (if ok then PK.crep3 c sty (L.append (L.append es [EMinor]) [EStart])
             else PK.stopped3 c sty (L.append es [EMinor]))
         as (PK.crep3 c sty (started es));
    let fin = PK.slice3 c 0xFFFFFFFFFFFFFFFFUL;
    with g2 sp2. assert (PK.crep3 c sty (PK.slice_es (started es) g2 sp2 fin));
    unb ();
    rewrite (PK.crep3 c sty (PK.slice_es (started es) g2 sp2 fin))
         as (PK.crep3 c sty (PK.slice_es (started es) g2 sp2 true));
    sweep_all c;
    with tl. assert (PK.crep3 c sty (L.append (PK.slice_es (started es) g2 sp2 true) tl));
    rest_eq (started es) g2 sp2 tl;
    rewrite (PK.crep3 c sty (L.append (PK.slice_es (started es) g2 sp2 true) tl))
         as (PK.crep3 c sty (L.append (started es) (rest_of (started es) g2 sp2 tl)));
    fold (cycled c sty es);
    rewrite (cycled c sty es) as (if ok then cycled c sty es else PK.stopped3 c sty (L.append es [EMinor]));
    ok
  } else {
    rewrite (if ok then PK.crep3 c sty (L.append (L.append es [EMinor]) [EStart])
             else PK.stopped3 c sty (L.append es [EMinor]))
         as (if ok then cycled c sty es else PK.stopped3 c sty (L.append es [EMinor]));
    ok
  }
}
#pop-options
