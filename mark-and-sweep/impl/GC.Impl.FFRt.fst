/// ---------------------------------------------------------------------------
/// GC.Impl.FFRt - the first-fit generational wrappers as the OCaml runtime
/// calls them
/// ---------------------------------------------------------------------------
///
/// Design doc §18.21 (route D, checkpoint D2).  The runtime's first-fit
/// mode is to drive the major heap only through `GC.Impl.FFGen`, whose
/// `crepg c sty es` (the code's state represents the configuration after
/// the events `es`) is the precondition of every wrapper and the
/// postcondition of the one before, so every runtime event is a run of the
/// top model.  The entry points here adapt FFGen to what the runtime can
/// give; each keeps `crepg` (on the model of pgc-pinc's
/// `GC.Impl.Pages.TopRt`):
///   - `init_rt`: the start (`FFGen.initg`) without zeroing the heap; its
///     precondition is that the heap is zero (the runtime's `calloc`);
///   - `alloc_rt`: `EAlloc` with every field one word that is not a young
///     pointer (the runtime's `Val_unit`), so the Fill remembers nothing and
///     the table needs no room (`allocg` asks for room for every field);
///   - `grow_rt`: the remembered table moved to a bigger array the caller
///     gives (`caml_modify` cannot run a minor collection, so a full table
///     grows and `writeg` is retried); the old array is the caller's again;
///   - `minor_rt`: `EMinor` (`FFGen.minor_run`), the rewritten young roots
///     copied back into the caller's array in order;
///   - `start_rt`: `EMinor` then `EStart` (`FFGen.startg`);
///   - `sweep_rt`: a sweep slice (`FFGen.sweepg`), and whether the sweep
///     has ended;
///   - `finish_rt`: the cycle in progress to its end, from any phase: mark
///     slices until marking ends, then sweep slices until the sweep ends;
///   - `full_rt`: a whole cycle at once (stop-the-world): `start_rt`, then
///     `finish_rt`;
/// and `phase_rt` reads akhil's phase record (0 idle, 1 sweeping, 2 or more
/// marking).  `FFGen` is used as it is; no incremental-GC module changes.

module GC.Impl.FFRt

#lang-pulse

open Pulse.Lib.Pervasives
open GC.Spec.Base
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.Impl.MinorHeap
open GC.Impl.Heap
open GC.Impl.Stack
open GC.Spec.Top.Run

module U64 = FStar.UInt64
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
module FAl = GC.Spec.Top.FFAlloc
module PAl = GC.Spec.Top.PagesAlloc
module CF = GC.Spec.Top.CodeFF
module CP = GC.Spec.Top.CodePages
module CR = GC.Spec.Top.CodeRun
module CM = GC.Spec.Top.CodeMinor
module RA = GC.Spec.Top.RunApp
module FGs = GC.Spec.Top.CodeFFGen
module Gl = GC.Spec.Top.CodeFFGlue
module Dup = GC.Spec.Top.CodeFFDup
module Ph = GC.Spec.Phase
module MP = GC.Spec.MarkPhase
module MS = GC.Gen.MarkState
module FS = GC.Spec.FusedSweep
module SL = GC.Spec.SweepPhase.Slice
module SPI = GC.Spec.SweepPhase.Intrinsic
module Obj = GC.Impl.Object
module Hdr = GC.Lib.Header
module GI = GC.Gen.Impl
module MSI = GC.Gen.Impl.MarkSlice
module AI = GC.Impl.Allocator
module FT = GC.Impl.FFTop
module FG = GC.Impl.FFGen
module Y = GC.Spec.Top.Young
module LV = GC.Spec.Top.PagesLive
module FM0 = GC.Spec.Top.FFWMinor0
module FA = GC.Gen.ForwardingArray
module AC2 = Pulse.Lib.Array.Core

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The run's facts
/// ---------------------------------------------------------------------------

/// The run's good-run fact, from the representation.
ghost fn good_of (c: FG.gcs) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es
  ensures FG.crepg c sty es ** pure (CF.good sty es)
{
  unfold FG.crepg;
  with d b tv n. assert (GI.is_gen_heap c.FG.gh d b (CF.hof (CF.xc es)) (CF.sof (CF.xc es)).FAl.fp **
                         A.pts_to c.FG.tb tv ** R.pts_to c.FG.tn n);
  fold (FG.crepg c sty es)
}

/// The last event of a run was allowed where it ran (as
/// `CodePagesExample.allowed_last`).
#push-options "--fuel 1"
let allowed_last (sty: style) (es: list event) (e: event)
  : Lemma (requires CF.good sty (L.append es [e])) (ensures CR.allowed CF.fc sty (CF.xc es) e)
  = let n = L.length es in
    let es' = L.append es [e] in
    L.append_length es [e];
    RA.take_app_le n es [e];
    CR.take_all es;
    L.append_l_nil es;
    RA.at_pre CF.fc W.msize W.ywords es' n [] n;
    RA.index_app_ge es [e] 0
#pop-options

/// **The last event of a run is the model's step.**
let last_step (sty: style) (es: list event) (e: event)
  : Lemma (requires CF.good sty es /\ CF.good sty (L.append es [e]))
          (ensures CF.xc (L.append es [e]) == step CF.fc (CF.xc es) e)
  = allowed_last sty es e;
    CF.components ();
    CR.snoc CF.fc sty W.msize W.ywords es e

/// ---------------------------------------------------------------------------
/// The phase
/// ---------------------------------------------------------------------------

/// akhil's kind is the configuration's phase.
let kind_eq (v: AI.phase_state) (ph: T.phase U64.t)
  : Lemma (requires AI.phase_of v == FAl.gph ph)
          (ensures (v.AI.ps_kind == 0UL <==> T.Idle? ph) /\ (v.AI.ps_kind == 1UL <==> T.Sweeping? ph) /\
                   (U64.v v.AI.ps_kind >= 2 <==> T.Marking? ph))
  = ()

/// **The phase record's kind**: 0 idle, 1 sweeping, 2 or more marking
/// (akhil's `ps_kind`).
fn phase_rt (c: FG.gcs) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es
  returns k: U64.t
  ensures FG.crepg c sty es **
          pure ((k == 0UL <==> T.Idle? (CF.xc es).ph) /\ (k == 1UL <==> T.Sweeping? (CF.xc es).ph) /\
                (U64.v k >= 2 <==> T.Marking? (CF.xc es).ph))
{
  unfold FG.crepg;
  with d b tv n. assert (GI.is_gen_heap c.FG.gh d b (CF.hof (CF.xc es)) (CF.sof (CF.xc es)).FAl.fp **
                         A.pts_to c.FG.tb tv ** R.pts_to c.FG.tn n);
  unfold GI.gen_phase;
  unfold AI.is_phase;
  with v. assert (R.pts_to c.FG.gh.GI.phase_ref v);
  let pv = !c.FG.gh.GI.phase_ref;
  kind_eq pv (CF.xc es).ph;
  fold (AI.is_phase c.FG.gh.GI.phase_ref (CF.hof (CF.xc es)) (FAl.gph (CF.xc es).ph));
  fold (GI.gen_phase c.FG.gh (CF.hof (CF.xc es)) (FAl.gph (CF.xc es).ph));
  fold (FG.crepg c sty es);
  pv.AI.ps_kind
}

/// ---------------------------------------------------------------------------
/// The start, on a zero heap
/// ---------------------------------------------------------------------------

/// **The model's initial heap from a zero heap**: `FFTop.initf` after its
/// `zero_heap`.  The heap must already be zero: the runtime's major heap
/// comes from `calloc` (zero on `[zero_addr, heap_size)`, the only part the
/// collector reads or writes; under the bridge's NULL-base trick the bytes
/// below `zero_addr` are not memory of the heap, and the model's initial
/// heap calls them zero).  That precondition is the start's only trusted
/// part.
fn initf_zero (heap: heap_t) (fp_ref: R.ref U64.t) (phase: R.ref AI.phase_state) (sty: erased style)
  requires is_heap heap PAl.zero_heap ** R.pts_to fp_ref 'f0 ** R.pts_to phase 'v0
  ensures FT.crepf heap fp_ref phase sty []
{
  FT.init_words ();
  let w = U64.sub (U64.div (U64.sub heap_size_u64 SB.zero_addr) 8UL) 1UL;
  FT.init_hdr w;
  let hdr = Obj.makeHeader w Hdr.Blue 0UL;
  write_word heap SB.zero_addr hdr;
  let a1 : hp_addr = U64.add SB.zero_addr 8UL;
  write_word heap a1 0UL;
  fp_ref := a1;
  phase := { AI.ps_kind = 0UL; AI.ps_cursor = 0UL; AI.ps_swept_tail = 0UL; AI.ps_last_fragment = 0UL };
  CF.init_cfg sty;
  with g'. assert (is_heap heap g');
  assert (pure (g' == FAl.init_heap));
  rewrite (is_heap heap g') as (is_heap heap (CF.hof (CF.xc [])));
  rewrite (R.pts_to fp_ref a1) as (R.pts_to fp_ref (CF.sof (CF.xc [])).FAl.fp);
  fold (FT.crepf heap fp_ref phase sty [])
}

/// **The start** (`FFGen.initg`, the heap already zero): the model's
/// initial heap, an empty nursery and table, the mark state off.
fn init_rt (c: FG.gcs) (sty: erased style)
  requires GI.is_gen_heap c.FG.gh 'd 'b PAl.zero_heap 'f0 ** R.pts_to c.FG.gh.GI.phase_ref 'v0 **
           GI.mark_state c.FG.gh PAl.zero_heap Ph.Idle MP.scan_none ** A.pts_to c.FG.tb 'tv ** R.pts_to c.FG.tn 'n **
           pure (Seq.length 'tv == SZ.v c.FG.tcap)
  ensures FG.crepg c sty []
{
  unfold GI.is_gen_heap;
  initf_zero c.FG.gh.GI.major c.FG.gh.GI.fp_ref c.FG.gh.GI.phase_ref sty;
  unfold FT.crepf;
  with x v. assert (is_heap c.FG.gh.GI.major (CF.hof x) ** R.pts_to c.FG.gh.GI.phase_ref v);
  Gl.init_g sty;
  minor_heap_reset c.FG.gh.GI.minor;
  c.FG.tn := 0sz;
  Gl.tbl_e_nil 'tv;
  rewrite (is_heap c.FG.gh.GI.major (CF.hof x)) as (is_heap c.FG.gh.GI.major (CF.hof (CF.xc [])));
  rewrite (R.pts_to c.FG.gh.GI.fp_ref (CF.sof x).FAl.fp) as (R.pts_to c.FG.gh.GI.fp_ref (CF.sof (CF.xc [])).FAl.fp);
  fold (GI.is_gen_heap c.FG.gh (Seq.create minor_heap_size 0uy) 0UL (CF.hof (CF.xc [])) (CF.sof (CF.xc [])).FAl.fp);
  fold (AI.is_phase c.FG.gh.GI.phase_ref (CF.hof (CF.xc [])) (FAl.gph (CF.xc []).ph));
  fold (GI.gen_phase c.FG.gh (CF.hof (CF.xc [])) (FAl.gph (CF.xc []).ph));
  FG.ms_off c.FG.gh PAl.zero_heap (CF.hof (CF.xc [])) Ph.Idle (FAl.gph (CF.xc []).ph) MP.scan_none;
  FG.ms_eq c.FG.gh (CF.hof (CF.xc [])) (CF.hof (CF.xc [])) (FAl.gph (CF.xc []).ph) (FAl.gph (CF.xc []).ph)
    MP.scan_none (FGs.spof (scan_of (CF.xc [])));
  fold (FG.crepg c sty [])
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

/// The event of `alloc_rt`.
[@@noextract_to "krml"]
noextract
let ealloc (wz: M.size_t) (tag: M.tag_t) (v: M.value) : event = EAlloc wz tag (rep wz v)

/// The table after a constant Fill that is not young: the remembered set
/// grows by nothing.
let tbl_const (rem: list M.slot) (tv: Seq.seq U64.t) (n: nat) (m: nat) (sc: bool) (wz: nat) (w: U64.t)
  : Lemma (requires Gl.tbl_e tv n rem /\ not (W.is_young_w w))
          (ensures Gl.tbl_e tv n (L.append rem (CM.ynew_s m sc (Seq.create wz w) 0)))
  = ynew_const m sc wz w 0;
    L.append_l_nil rem

/// **`EAlloc`, every field the word `w`** (not a young pointer: the
/// runtime's `Val_unit`): akhil's first-fit allocation at the phase and the
/// Fill.  The Fill remembers nothing, so the table is not touched and needs
/// no room.  Returns the block's first-field address, or 0 when there is no
/// room in the heap (then the configuration does not change).
#push-options "--z3rlimit 40"
fn alloc_rt (c: FG.gcs) (wz: U64.t{U64.v wz >= 1}) (tag: U64.t{U64.v tag < 256}) (w: U64.t)
  (#sty: erased style) (#es: erased (list event)) (v: erased M.value)
  requires FG.crepg c sty es **
           pure (w == W.concv v /\ not (W.is_young_w w) /\
                 CR.allowed CF.fc sty (CF.xc es) (ealloc (U64.v wz) (U64.v tag) v))
  returns o: U64.t
  ensures FG.crepg c sty (L.append es [ealloc (U64.v wz) (U64.v tag) v]) **
          pure (o == 0UL ==> CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v]) == CF.xc es)
{
  unfold FG.crepg;
  with d b tv n. assert (GI.is_gen_heap c.FG.gh d b (CF.hof (CF.xc es)) (CF.sof (CF.xc es)).FAl.fp **
                         A.pts_to c.FG.tb tv ** R.pts_to c.FG.tn n);
  unfold GI.is_gen_heap;
  unfold GI.gen_phase;
  unfold AI.is_phase;
  with pv. assert (R.pts_to c.FG.gh.GI.phase_ref pv);
  unfold GI.mark_state;
  with st ov cc f r mw. assert (is_gray_stack c.FG.gh.GI.mark_stack st ** R.pts_to c.FG.gh.GI.mark_overflow ov **
    R.pts_to c.FG.gh.GI.mark_cur cc ** R.pts_to c.FG.gh.GI.mark_field f ** R.pts_to c.FG.gh.GI.mark_rescan r **
    R.pts_to c.FG.gh.GI.mark_words mw);
  rep_words (U64.v wz) v w;
  CF.alloc_ready sty es;
  FT.tg_eq tag;
  FT.alloc_side sty es (U64.v wz) (U64.v tag) (rep (U64.v wz) v) pv;
  Gl.alloc_g sty es (U64.v wz) (U64.v tag) (rep (U64.v wz) v) (Seq.create (U64.v wz) w) st ov (MSI.pos cc f r);
  fold (AI.is_phase c.FG.gh.GI.phase_ref (CF.hof (CF.xc es)) (FAl.gph (CF.xc es).ph));
  let o = AI.allocate c.FG.gh.GI.major c.FG.gh.GI.fp_ref c.FG.gh.GI.phase_ref wz tag;
  unfold AI.is_phase;
  with g' v'. assert (is_heap c.FG.gh.GI.major g' ** R.pts_to c.FG.gh.GI.phase_ref v');
  with fp2. assert (R.pts_to c.FG.gh.GI.fp_ref fp2);
  if (o = 0UL) {
    rewrite (is_heap c.FG.gh.GI.major g')
         as (is_heap c.FG.gh.GI.major (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v]))));
    rewrite (R.pts_to c.FG.gh.GI.fp_ref fp2)
         as (R.pts_to c.FG.gh.GI.fp_ref (CF.sof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v]))).FAl.fp);
    fold (AI.is_phase c.FG.gh.GI.phase_ref (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))
            (FAl.gph (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])).ph));
    fold (GI.gen_phase c.FG.gh (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))
            (FAl.gph (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])).ph));
    fold (GI.is_gen_heap c.FG.gh d b (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))
            (CF.sof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v]))).FAl.fp);
    fold (GI.mark_state c.FG.gh (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))
            (FAl.gph (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])).ph)
            (FGs.spof (scan_of (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))));
    fold (FG.crepg c sty (L.append es [ealloc (U64.v wz) (U64.v tag) v]));
    o
  } else {
    fill_const c.FG.gh.GI.major o wz w (BF.maddr o) (rep (U64.v wz) v);
    rewrite (is_heap c.FG.gh.GI.major (CP.fill_from g' (BF.maddr o) 0 (rep (U64.v wz) v)))
         as (is_heap c.FG.gh.GI.major (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v]))));
    rewrite (R.pts_to c.FG.gh.GI.fp_ref fp2)
         as (R.pts_to c.FG.gh.GI.fp_ref (CF.sof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v]))).FAl.fp);
    fold (AI.is_phase c.FG.gh.GI.phase_ref (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))
            (FAl.gph (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])).ph));
    fold (GI.gen_phase c.FG.gh (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))
            (FAl.gph (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])).ph));
    fold (GI.is_gen_heap c.FG.gh d b (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))
            (CF.sof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v]))).FAl.fp);
    fold (GI.mark_state c.FG.gh (CF.hof (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))
            (FAl.gph (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])).ph)
            (FGs.spof (scan_of (CF.xc (L.append es [ealloc (U64.v wz) (U64.v tag) v])))));
    tbl_const (CF.xc es).w.crem tv (SZ.v n) (BF.maddr o) (U64.v tag < 251) (U64.v wz) w;
    fold (FG.crepg c sty (L.append es [ealloc (U64.v wz) (U64.v tag) v]));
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
let with_tbl (c: FG.gcs) (nt: A.array U64.t) (ncap: SZ.t) : FG.gcs =
  { FG.gh = c.FG.gh; FG.tb = nt; FG.tcap = ncap; FG.tn = c.FG.tn }

/// **The table moved to `nt`**, an array of `ncap` words, no fewer than
/// the table's: its slots copied, the configuration the same.  Returns the
/// state with the new table; the old array is the caller's.
fn grow_rt (c: FG.gcs) (nt: A.array U64.t) (ncap: SZ.t)
  (#nv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es ** A.pts_to nt nv **
           pure (Seq.length nv == SZ.v ncap /\ SZ.v c.FG.tcap <= SZ.v ncap)
  returns c': FG.gcs
  ensures FG.crepg c' sty es ** (exists* tv. A.pts_to c.FG.tb tv) ** pure (c' == with_tbl c nt ncap)
{
  unfold FG.crepg;
  with d b tv n. assert (GI.is_gen_heap c.FG.gh d b (CF.hof (CF.xc es)) (CF.sof (CF.xc es)).FAl.fp **
                         A.pts_to c.FG.tb tv ** R.pts_to c.FG.tn n);
  let nv0 = !c.FG.tn;
  Gl.tbl_e_len tv (SZ.v nv0) (CF.xc es).w.crem;
  FG.copy_into c.FG.tb nt 0sz nv0;
  with nv'. assert (A.pts_to nt nv');
  tbl_prefix tv nv' (SZ.v nv0) (CF.xc es).w.crem;
  let c' = with_tbl c nt ncap;
  rewrite (GI.is_gen_heap c.FG.gh d b (CF.hof (CF.xc es)) (CF.sof (CF.xc es)).FAl.fp)
       as (GI.is_gen_heap c'.FG.gh d b (CF.hof (CF.xc es)) (CF.sof (CF.xc es)).FAl.fp);
  rewrite (GI.gen_phase c.FG.gh (CF.hof (CF.xc es)) (FAl.gph (CF.xc es).ph))
       as (GI.gen_phase c'.FG.gh (CF.hof (CF.xc es)) (FAl.gph (CF.xc es).ph));
  rewrite (GI.mark_state c.FG.gh (CF.hof (CF.xc es)) (FAl.gph (CF.xc es).ph) (FGs.spof (scan_of (CF.xc es))))
       as (GI.mark_state c'.FG.gh (CF.hof (CF.xc es)) (FAl.gph (CF.xc es).ph) (FGs.spof (scan_of (CF.xc es))));
  rewrite (A.pts_to nt nv') as (A.pts_to c'.FG.tb nv');
  rewrite (R.pts_to c.FG.tn n) as (R.pts_to c'.FG.tn n);
  fold (FG.crepg c' sty es);
  c'
}

/// ---------------------------------------------------------------------------
/// The minor collection
/// ---------------------------------------------------------------------------

/// The young roots after the collection: the first `kof es` words of the
/// collection's roots (`CodeFFGlue.roots_after`).
let roots_back (es: list event) (mr yv': Seq.seq U64.t) : prop =
  exists (rs2: Seq.seq U64.t). Gl.roots_after es mr rs2 /\ yv' == Seq.slice rs2 0 (Gl.kof es)

/// **`EMinor`** (`FFGen.minor_run`): the collection on the program's young
/// roots `yv` (in the model's order) and the table's slots, the table
/// emptied; when it succeeds, the rewritten young roots are copied back
/// into `yr`, in order.  Returns false when an allocation of the
/// collection failed (never on the empty nursery): the model's
/// `OutOfRoom`, and the run has stopped.  The forwarding array and the
/// queue are scratch space.
#push-options "--z3rlimit 40"
fn minor_rt (c: FG.gcs) (fa: A.array U64.t) (q: AC2.larray U64.t FA.queue_size) (yr: A.array U64.t) (k0: SZ.t)
  (#yv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  (mr: erased (Seq.seq U64.t))
  requires FG.crepg c sty es ** A.pts_to fa 'fv ** A.pts_to q 'qv ** A.pts_to yr yv **
           pure (Seq.length 'fv == FA.fwd_array_size /\ Seq.length yv == SZ.v k0 /\
                 yv == LV.yroots (Y.ycabs (CF.xc es).w.cyng) (CF.xc es).w.croots /\
                 SZ.fits (SZ.v k0 + SZ.v c.FG.tcap))
  returns ok: bool
  ensures (exists* fv' qv' yv'. A.pts_to fa fv' ** A.pts_to q qv' ** A.pts_to yr yv' **
             pure (Seq.length yv' == SZ.v k0 /\ (ok ==> roots_back es mr yv'))) **
          (if ok then FG.crepg c sty (L.append es [EMinor]) else FG.stoppedg c sty (L.append es [EMinor])) **
          pure (((CF.xc es).w.cyng == FM0.ms0 ==> ok) /\
                (ok ==> (CF.xc (L.append es [EMinor])).ph == (CF.xc es).ph /\
                        (CF.xc (L.append es [EMinor])).w.cyng == minor_reset (CF.xc es).w.cyng /\
                        (CF.xc (L.append es [EMinor])).w.crem == []))
{
  let mut okr = false;
  let rv = FG.minor_run c fa q yr k0 okr mr;
  with fv' qv' rs2 okv. assert (A.pts_to fa fv' ** A.pts_to q qv' ** R.pts_to okr okv ** V.pts_to rv rs2);
  let ok = !okr;
  if ok {
    rewrite (if okv then FG.crepg c sty (L.append es [EMinor]) else FG.stoppedg c sty (L.append es [EMinor]))
         as (FG.crepg c sty (L.append es [EMinor]));
    V.to_array_pts_to rv;
    FG.copy_into (V.vec_to_array rv) yr 0sz k0;
    with yv'. assert (A.pts_to yr yv');
    assert (pure (Seq.equal yv' (Seq.slice rs2 0 (SZ.v k0))));
    V.to_vec_pts_to rv;
    V.free rv;
    ok
  } else {
    rewrite (if okv then FG.crepg c sty (L.append es [EMinor]) else FG.stoppedg c sty (L.append es [EMinor]))
         as (FG.stoppedg c sty (L.append es [EMinor]));
    V.free rv;
    ok
  }
}
#pop-options

/// ---------------------------------------------------------------------------
/// The start of a cycle
/// ---------------------------------------------------------------------------

/// The run after the cycle's start.
let started (es: list event) : GTot (list event) = L.append (L.append es [EMinor]) [EStart]

/// **`EMinor`, then `EStart`** (`FFGen.startg`), idle only: the collection
/// on the young roots `yv` and the table, then akhil's `start_cycle` on the
/// rewritten young roots and the major roots `mrv`.  The runtime calls it
/// after `minor_rt`, with no young root: the nursery is then empty, and
/// the collection does not fail.
fn start_rt (c: FG.gcs) (fa: A.array U64.t) (q: AC2.larray U64.t FA.queue_size) (yr: A.array U64.t) (k0: SZ.t)
  (mra: A.array U64.t) (km: SZ.t)
  (#p #pm: perm) (#yv #mrv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es ** A.pts_to fa 'fv ** A.pts_to q 'qv ** A.pts_to yr #p yv ** A.pts_to mra #pm mrv **
           pure (Seq.length 'fv == FA.fwd_array_size /\ Seq.length yv == SZ.v k0 /\
                 yv == LV.yroots (Y.ycabs (CF.xc es).w.cyng) (CF.xc es).w.croots /\
                 SZ.fits (SZ.v k0 + SZ.v c.FG.tcap) /\ SZ.fits (SZ.v k0 + SZ.v km) /\
                 Seq.length mrv == SZ.v km /\ Gl.mr_ok es mrv /\ T.Idle? (CF.xc es).ph)
  returns ok: bool
  ensures (exists* fv' qv'. A.pts_to fa fv' ** A.pts_to q qv') ** A.pts_to yr #p yv ** A.pts_to mra #pm mrv **
          (if ok then FG.crepg c sty (started es) else FG.stoppedg c sty (L.append es [EMinor])) **
          pure ((CF.xc es).w.cyng == FM0.ms0 ==> ok)
{
  let ok = FG.startg c fa q yr k0 mra km;
  rewrite (if ok then FG.crepg c sty (L.append (L.append es [EMinor]) [EStart]) else FG.stoppedg c sty (L.append es [EMinor]))
       as (if ok then FG.crepg c sty (started es) else FG.stoppedg c sty (L.append es [EMinor]));
  ok
}

/// ---------------------------------------------------------------------------
/// The sweep
/// ---------------------------------------------------------------------------

/// The events a sweep slice adds: its `ESweep`s, then `EEnd` when it ended.
[@@noextract_to "krml"]
noextract
let sw_tl (es: list event) (budget: nat) (fin: bool) : GTot (list event) =
  let x = CF.xc es in
  let a = match x.ph with
          | T.Sweeping c -> CF.sweeps (SL.slice_count (CF.hof x) (CF.sof x).FAl.fp (SPI.state_at (CF.hof x) c) c budget)
          | _ -> [] in
  if fin then L.append a [EEnd] else a

#push-options "--ifuel 2"
let sw_eq (es: list event) (budget: nat) (fin: bool)
  : Lemma (requires T.Sweeping? (CF.xc es).ph)
          (ensures (if fin then L.append (FT.slice_evs es budget) [EEnd] else FT.slice_evs es budget) ==
                   L.append es (sw_tl es budget fin))
  = let x = CF.xc es in
    let c = T.Sweeping?._0 x.ph in
    let a = CF.sweeps (SL.slice_count (CF.hof x) (CF.sof x).FAl.fp (SPI.state_at (CF.hof x) c) c budget) in
    L.append_assoc es a [EEnd]
#pop-options

/// **After a sweep slice, the run is not marking**: still sweeping, or idle
/// after `EEnd` (`step`: `EEnd` makes the phase idle).
#push-options "--z3rlimit 40"
let sw_phase (sty: style) (es: list event) (budget: nat) (fin: bool)
  : Lemma (requires CF.good sty es /\ T.Sweeping? (CF.xc es).ph /\
                    CF.good sty (if fin then L.append (FT.slice_evs es budget) [EEnd] else FT.slice_evs es budget))
          (ensures ~(T.Marking? (CF.xc (if fin then L.append (FT.slice_evs es budget) [EEnd] else FT.slice_evs es budget)).ph))
  = CF.slice_cfg sty es budget;
    if fin then last_step sty (FT.slice_evs es budget) EEnd
#pop-options

/// **A sweep slice** (`FFGen.sweepg`) with the budget: `ESweep`s, then
/// `EEnd` when the sweep is done.  Returns true when the run is idle, false
/// when it still sweeps.
#push-options "--z3rlimit 40"
fn sweep_rt (c: FG.gcs) (budget: U64.t) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es ** pure (T.Sweeping? (CF.xc es).ph)
  returns fin: bool
  ensures exists* (tl: list event). FG.crepg c sty (L.append es tl) **
          pure ((fin ==> T.Idle? (CF.xc (L.append es tl)).ph) /\
                (not fin ==> T.Sweeping? (CF.xc (L.append es tl)).ph))
{
  good_of c;
  let f = FG.sweepg c budget;
  sw_eq es (U64.v budget) f;
  rewrite (FG.crepg c sty (if f then L.append (FT.slice_evs es (U64.v budget)) [EEnd] else FT.slice_evs es (U64.v budget)))
       as (FG.crepg c sty (L.append es (sw_tl es (U64.v budget) f)));
  good_of c;
  sw_phase sty es (U64.v budget) f;
  let k = phase_rt c;
  (k = 0UL)
}
#pop-options

/// ---------------------------------------------------------------------------
/// A whole cycle
/// ---------------------------------------------------------------------------

/// The events a mark slice adds: `ESlice` of its moves (when it made
/// some), then `EHandover` when it ended marking.
[@@noextract_to "krml"]
noextract
let sl_tl (es: list event) (g2: SB.heap) (sp2: MP.scan_pos) (fin: bool) : GTot (list event) =
  let mvs = GC.Spec.Top.CodeFFMark.slice_mvs es g2 sp2 in
  let a = if Cons? mvs then [ESlice mvs] else [] in
  if fin then L.append a [EHandover] else a

#push-options "--ifuel 2"
let sl_eq (es: list event) (g2: SB.heap) (sp2: MP.scan_pos) (fin: bool)
  : Lemma (FG.slice_es es g2 sp2 fin == L.append es (sl_tl es g2 sp2 fin))
  = let mvs = GC.Spec.Top.CodeFFMark.slice_mvs es g2 sp2 in
    let a = if Cons? mvs then [ESlice mvs] else [] in
    L.append_l_nil es;
    L.append_assoc es a [EHandover]
#pop-options

/// A run longer by `s`.
let ext_eq (st tl s: list event)
  : Lemma (L.append (L.append st tl) s == L.append st (L.append tl s))
  = L.append_assoc st tl s

/// The all-ones budget.
let ones : U64.t = 0xFFFFFFFFFFFFFFFFUL

/// **Marking to its end**, from any phase: while the run is marking, mark
/// slices with an unbounded budget, until one ends marking (`EHandover`).
/// Termination is not proved (design doc §18.13 item 6): the slice with the
/// all-ones budget ends marking.
divergent
fn mark_all (c: FG.gcs) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es
  ensures exists* (tl: list event). FG.crepg c sty (L.append es tl) ** pure (~(T.Marking? (CF.xc (L.append es tl)).ph))
{
  L.append_l_nil (reveal es);
  rewrite (FG.crepg c sty es) as (FG.crepg c sty (L.append es []));
  let k0 = phase_rt c;
  let mut more = U64.gte k0 2UL;
  while (!more)
    invariant exists* (mv: bool) (tl: list event).
      R.pts_to more mv ** FG.crepg c sty (L.append es tl) **
      pure (mv == T.Marking? (CF.xc (L.append es tl)).ph)
  {
    with tl. assert (FG.crepg c sty (L.append es tl));
    let fin = FG.sliceg c ones;
    with g2 sp2. assert (FG.crepg c sty (FG.slice_es (L.append es tl) g2 sp2 fin));
    sl_eq (L.append es tl) g2 sp2 fin;
    ext_eq es tl (sl_tl (L.append es tl) g2 sp2 fin);
    rewrite (FG.crepg c sty (FG.slice_es (L.append es tl) g2 sp2 fin))
         as (FG.crepg c sty (L.append es (L.append tl (sl_tl (L.append es tl) g2 sp2 fin))));
    let k = phase_rt c;
    more := U64.gte k 2UL
  };
  ()
}

/// **The sweep to its end**, from a phase other than marking: while the
/// run sweeps, sweep slices, until it is idle.  Termination is not proved
/// (design doc §18.13 item 6).
divergent
fn sweep_all (c: FG.gcs) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es ** pure (~(T.Marking? (CF.xc es).ph))
  ensures exists* (tl: list event). FG.crepg c sty (L.append es tl) ** pure (T.Idle? (CF.xc (L.append es tl)).ph)
{
  L.append_l_nil (reveal es);
  rewrite (FG.crepg c sty es) as (FG.crepg c sty (L.append es []));
  let k0 = phase_rt c;
  let mut more = (k0 = 1UL);
  while (!more)
    invariant exists* (mv: bool) (tl: list event).
      R.pts_to more mv ** FG.crepg c sty (L.append es tl) **
      pure ((mv ==> T.Sweeping? (CF.xc (L.append es tl)).ph) /\
            (not mv ==> T.Idle? (CF.xc (L.append es tl)).ph))
  {
    with tl. assert (FG.crepg c sty (L.append es tl));
    let fin = sweep_rt c ones;
    with tl2. assert (FG.crepg c sty (L.append (L.append es tl) tl2));
    ext_eq es tl tl2;
    rewrite (FG.crepg c sty (L.append (L.append es tl) tl2))
         as (FG.crepg c sty (L.append es (L.append tl tl2)));
    more := not fin
  };
  ()
}

/// **The cycle in progress to its end**, from any phase: marking to its
/// end, then the sweep to its end; idle after.  (Idle already: nothing.)
divergent
fn finish_rt (c: FG.gcs) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es
  ensures exists* (tl: list event). FG.crepg c sty (L.append es tl) ** pure (T.Idle? (CF.xc (L.append es tl)).ph)
{
  mark_all c;
  with tl1. assert (FG.crepg c sty (L.append es tl1));
  sweep_all c;
  with tl2. assert (FG.crepg c sty (L.append (L.append es tl1) tl2));
  ext_eq es tl1 tl2;
  rewrite (FG.crepg c sty (L.append (L.append es tl1) tl2))
       as (FG.crepg c sty (L.append es (L.append tl1 tl2)));
  ()
}

/// What a whole cycle ends with: the run after the start, then the rest of
/// the cycle, idle again.
let cycled (c: FG.gcs) (sty: style) (es: list event) : slprop =
  exists* (rest: list event).
    FG.crepg c sty (L.append (started es) rest) ** pure (T.Idle? (CF.xc (L.append (started es) rest)).ph)

/// **A whole cycle, stop-the-world** (idle only): `start_rt` (`EMinor` on
/// the young roots `yv` and the table, then `EStart` on the rewritten young
/// roots and the major roots `mrv`), then the cycle to its end
/// (`finish_rt`).  Returns false when an allocation of the minor
/// collection failed (never on the empty nursery): the model's
/// `OutOfRoom`, and the run has stopped.
#push-options "--z3rlimit 40"
divergent
fn full_rt (c: FG.gcs) (fa: A.array U64.t) (q: AC2.larray U64.t FA.queue_size) (yr: A.array U64.t) (k0: SZ.t)
  (mra: A.array U64.t) (km: SZ.t)
  (#p #pm: perm) (#yv #mrv: erased (Seq.seq U64.t)) (#sty: erased style) (#es: erased (list event))
  requires FG.crepg c sty es ** A.pts_to fa 'fv ** A.pts_to q 'qv ** A.pts_to yr #p yv ** A.pts_to mra #pm mrv **
           pure (Seq.length 'fv == FA.fwd_array_size /\ Seq.length yv == SZ.v k0 /\
                 yv == LV.yroots (Y.ycabs (CF.xc es).w.cyng) (CF.xc es).w.croots /\
                 SZ.fits (SZ.v k0 + SZ.v c.FG.tcap) /\ SZ.fits (SZ.v k0 + SZ.v km) /\
                 Seq.length mrv == SZ.v km /\ Gl.mr_ok es mrv /\ T.Idle? (CF.xc es).ph)
  returns ok: bool
  ensures (exists* fv' qv'. A.pts_to fa fv' ** A.pts_to q qv') ** A.pts_to yr #p yv ** A.pts_to mra #pm mrv **
          (if ok then cycled c sty es else FG.stoppedg c sty (L.append es [EMinor])) **
          pure ((CF.xc es).w.cyng == FM0.ms0 ==> ok)
{
  let ok = start_rt c fa q yr k0 mra km;
  if ok {
    rewrite (if ok then FG.crepg c sty (started es) else FG.stoppedg c sty (L.append es [EMinor]))
         as (FG.crepg c sty (started es));
    finish_rt c;
    fold (cycled c sty es);
    rewrite (cycled c sty es) as (if ok then cycled c sty es else FG.stoppedg c sty (L.append es [EMinor]));
    ok
  } else {
    rewrite (if ok then FG.crepg c sty (started es) else FG.stoppedg c sty (L.append es [EMinor]))
         as (if ok then cycled c sty es else FG.stoppedg c sty (L.append es [EMinor]));
    ok
  }
}
#pop-options
