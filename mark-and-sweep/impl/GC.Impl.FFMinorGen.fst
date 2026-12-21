/// ---------------------------------------------------------------------------
/// GC.Impl.FFMinorGen - our first-fit minor collection under akhil's
/// contract
/// ---------------------------------------------------------------------------
///
/// Design doc §18.20.  `minor_collect` runs our minor collection
/// (`GC.Impl.FFMinor.minor_collect`, exactly the model's
/// `collect (fftal ph)`) on akhil's collector state (`GC.Gen.Impl.gc_state`)
/// and gives his `GC.Gen.Impl.minor_collect` contract: the same
/// precondition, the same postcondition (`minor_collect_post_with` at the
/// phase, the collector state kept, the marking roots condition), so the C
/// bridge can call either.
///
/// **One extra condition** (option B+): first-fit's invariant at the phase,
/// `FFWrite.fshape (iph ph) s fp`, which akhil's state does not state: every
/// block in use has a field (`FFAlloc.nz`) and, idle, the sweep's invariant
/// at a finished cursor (no two adjacent free blocks).  The collection
/// keeps it (the promotion's contract), so it is in the postcondition too.
/// It is a trusted condition of the bridge (design doc §18.20, checked at
/// run time under `VERGC_CHECK_HEAP`); proving that akhil's other entry
/// points keep it (B++) removes it.
///
/// The flag: our `ok` is `not failed`; a failed promotion is his
/// `cheney_oom` and one that did not fail his `cheney_no_oom`
/// (`GC.Spec.Top.FFMinorGen`).  The collector-state lemmas below
/// (`keeps_shape`, `mark_cache_minor_at`, `mark_state_minor`,
/// `isomorphism_post`) are copies of akhil's private ones in
/// `GC.Gen.Impl.fst` (`minor_collect_keeps_shape`, `mark_cache_minor_at`,
/// `mark_state_minor`, `minor_collect_with_isomorphism_post`).

module GC.Impl.FFMinorGen

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo
open GC.Spec.Base
open GC.Spec.Fields
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.Impl.MinorHeap
open GC.Gen.RefTable
open GC.Impl.Heap

module R = Pulse.Lib.Reference
module SZ = FStar.SizeT
module U64 = FStar.UInt64
module Seq = FStar.Seq
module A = Pulse.Lib.Array
module Ph = GC.Spec.Phase
module GImpl = GC.Gen.Impl
module GI = GC.Gen.Incremental
module GenInv = GC.Gen.HeapInvariant
module CheneySpec = GC.Gen.Cheney
module CheneyBFS = GC.Gen.CheneyBFS
module PromoteSpec = GC.Gen.Promote
module CE = GC.Gen.CheneyGeneric
module CheneyPres = GC.Gen.CheneyPreservation
module MinorFwd = GC.Gen.MinorCollectForwarding
module MCFH = GC.Gen.MinorCollectForwarding.Helpers
module MP = GC.Spec.MarkPhase
module GMM = GC.Gen.MarkPhase.Minor
module MS = GC.Gen.MarkState
module MSI = GC.Gen.Impl.MarkSlice
module FA = GC.Gen.ForwardingArray
module Alloc = GC.Impl.Allocator
module P = GC.Spec.Pages.Promote
module PL = GC.Spec.Pages.Promote.Loop
module Fl = GC.Spec.Pages.Promote.Fail
module Gd = GC.Spec.Pages.Promote.Guard
module Col = GC.Spec.Pages.Promote.Collect
module FFP = GC.Spec.Top.FFPromote
module FAl = GC.Spec.Top.FFAlloc
module FW = GC.Spec.Top.FFWrite
module FC = GC.Spec.Top.FFCheney
module FMG = GC.Spec.Top.FFMinorGen
module FFM = GC.Impl.FFMinor

#set-options "--fuel 0 --ifuel 0 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The precondition
/// ---------------------------------------------------------------------------

/// akhil's collector state, the collection's arguments and first-fit's
/// invariant give what our collection reads, and the whole of the
/// collection's precondition (`Loop.cpre`).
#push-options "--z3rlimit 40 --ifuel 1"
let pre_of (ph: Ph.gc_phase) (minor: minor_state) (s: heap) (fp: U64.t) (sp: MP.scan_pos)
           (rs farr sl: Seq.seq U64.t) (n: nat)
  : Lemma (requires GI.phase_shape minor s fp ph sp /\ GImpl.minor_slots_ok ph minor s sp rs farr sl n /\
                    FW.fshape (FMG.iph ph) s fp)
          (ensures (let a = FFP.fftal (FMG.iph ph) in
                    PL.cpre a minor s fp /\ PL.cpre_w a minor s fp rs /\ PL.ctx_w a minor s /\
                    Gd.fields_gd minor /\ Gd.roots_gd minor rs /\
                    a.P.free == GI.phase_free ph /\ FAl.gph (FMG.iph ph) == ph /\
                    ref_table_sound_with a.P.free s sl n /\ ref_table_covers_with a.P.free s sl n))
  = let a = FFP.fftal (FMG.iph ph) in
    FMG.iph_eq ph;
    GI.phase_shape_collection minor s fp ph sp;
    GenInv.collection_shape_with_elim ph (GI.phase_free ph) minor s fp;
    GenInv.minor_heap_shape_elim minor;
    FFP.ff_contract (FMG.iph ph);
    assert (a.P.inv s fp);
    assert (PL.cpre a minor s fp);
    PL.cpre_weaken a minor s fp rs;
    P.contract_wf a s fp;
    Gd.gd_of_complete minor rs
#pop-options

/// ---------------------------------------------------------------------------
/// The postcondition
/// ---------------------------------------------------------------------------

/// akhil's: the collection is a reachable-subgraph isomorphism when it
/// succeeds (copy of `GC.Gen.Impl.minor_collect_with_isomorphism_post`).
#push-options "--z3rlimit 10 --fuel 0 --ifuel 1"
let isomorphism_post (ph: Ph.gc_phase)
  (minor: minor_state) (major: heap) (fp: U64.t) (free: free_def)
  (roots slots: Seq.seq U64.t) (n: nat) (ok: bool)
  (post_major: heap) (post_roots: Seq.seq U64.t)
  : Lemma
    (requires
      GenInv.collection_shape_with ph free minor major fp /\
      ref_table_covers_with free major slots n /\
      post_major == (CheneySpec.cheney_collect_spec_with ph free minor major fp roots).mc_major /\
      post_roots == MCFH.resolve_roots post_major
        (PromoteSpec.rewrite_roots roots
          (CheneySpec.cheney_promote ph minor major fp roots).fwd_map) /\
      MinorFwd.remembered_targets_in_roots major roots slots n /\
      MinorFwd.roots_valid_with free minor major roots /\
      (ok ==> CheneyBFS.cheney_no_oom ph minor major fp roots))
    (ensures
      (ok ==>
       MinorFwd.normal_result_reachable_subgraph_isomorphism_prop ph
         minor major fp free roots post_major post_roots /\
       MinorFwd.normal_result_non_pointer_fields_preserved_prop ph
         minor major fp free roots post_major))
  =
    if ok
    then begin
      MCFH.roots_valid_with_implies_not_free free minor major roots;
      MCFH.major_fields_covered_from_slots minor major free roots slots n;
      MinorFwd.normal_post_reachable_subgraph_isomorphism ph
        minor major fp free roots slots n;
      MinorFwd.normal_post_reachable_subgraph_isomorphism_to_result ph
        minor major fp free roots post_major post_roots;
      MinorFwd.normal_post_non_pointer_fields_preserved ph
        minor major fp free roots slots n;
      MinorFwd.normal_post_non_pointer_fields_preserved_to_result ph
        minor major fp free roots post_major
    end
#pop-options

/// Our collection's result is akhil's collection's (`FFCheney.collect_eq`),
/// which keeps his shape; it keeps first-fit's invariant
/// (`Collect.collect_inv`).
#push-options "--z3rlimit 40 --ifuel 1"
let post_eqs (ph: Ph.gc_phase) (minor: minor_state) (s: heap) (fp: U64.t) (sp: MP.scan_pos)
             (rs farr sl: Seq.seq U64.t) (n: nat)
             (d2: minor_heap) (b2: U64.t) (s2: heap) (fp2: U64.t) (rs2: Seq.seq U64.t)
  : Lemma (requires GI.phase_shape minor s fp ph sp /\ GImpl.minor_slots_ok ph minor s sp rs farr sl n /\
                    FW.fshape (FMG.iph ph) s fp /\
                    (let a = FFP.fftal (FMG.iph ph) in
                     let r = P.collect a minor s fp rs in
                     s2 == r.P.rmajor /\ fp2 == r.P.rst /\ ({ data = d2; bump = b2 } <: minor_state) == r.P.rminor /\
                     rs2 == PromoteSpec.rewrite_roots rs (P.promote a minor s fp rs).P.fwd))
          (ensures (let prom = CheneySpec.cheney_promote ph minor s fp rs in
                    s2 == (CheneySpec.cheney_collect_spec_with ph (GI.phase_free ph) minor s fp rs).mc_major /\
                    fp2 == prom.fp_final /\
                    rs2 == PromoteSpec.rewrite_roots rs prom.fwd_map /\
                    U64.v b2 == 0 /\
                    ({ data = d2; bump = b2 } <: minor_state) == minor_reset minor /\
                    GenInv.collection_shape_with ph (GI.phase_free ph) ({ data = d2; bump = b2 } <: minor_state) s2 fp2 /\
                    FW.fshape (FMG.iph ph) s2 fp2))
  = let a = FFP.fftal (FMG.iph ph) in
    pre_of ph minor s fp sp rs farr sl n;
    FC.collect_eq (FMG.iph ph) minor s fp rs;
    FC.promote_all_eq (FMG.iph ph) minor s fp rs;
    Col.collect_inv a minor s fp rs;
    GI.phase_shape_collection minor s fp ph sp;
    CE.cheney_collect_with_preserves_shape ph (GI.phase_free ph) minor s fp rs
#pop-options

/// The flag: a failed promotion is akhil's `cheney_oom`, one that did not
/// fail his `cheney_no_oom` and so the isomorphism.
#push-options "--z3rlimit 40 --ifuel 1"
let post_flag (ph: Ph.gc_phase) (minor: minor_state) (s: heap) (fp: U64.t) (sp: MP.scan_pos)
              (rs farr sl: Seq.seq U64.t) (n: nat) (ok: bool) (s2: heap) (rs2: Seq.seq U64.t)
  : Lemma (requires GI.phase_shape minor s fp ph sp /\ GImpl.minor_slots_ok ph minor s sp rs farr sl n /\
                    FW.fshape (FMG.iph ph) s fp /\
                    ok == not (Fl.failed (FFP.fftal (FMG.iph ph)) minor s fp rs) /\
                    s2 == (CheneySpec.cheney_collect_spec_with ph (GI.phase_free ph) minor s fp rs).mc_major /\
                    rs2 == PromoteSpec.rewrite_roots rs (CheneySpec.cheney_promote ph minor s fp rs).fwd_map)
          (ensures (not ok ==> CheneyBFS.cheney_oom ph minor s fp rs) /\
                   (ok ==>
                    CheneyBFS.cheney_no_oom ph minor s fp rs /\
                    MinorFwd.normal_result_reachable_subgraph_isomorphism_prop ph
                      minor s fp (GI.phase_free ph) rs s2 (MCFH.resolve_roots s2 rs2) /\
                    MinorFwd.normal_result_non_pointer_fields_preserved_prop ph
                      minor s fp (GI.phase_free ph) rs s2))
  = pre_of ph minor s fp sp rs farr sl n;
    if not ok then FMG.failed_oom (FMG.iph ph) minor s fp rs
    else FMG.closure_no_oom (FMG.iph ph) minor s fp rs;
    GI.phase_shape_collection minor s fp ph sp;
    isomorphism_post ph minor s fp (GI.phase_free ph) rs sl n ok s2 (MCFH.resolve_roots s2 rs2)
#pop-options

/// **akhil's postcondition, and first-fit's invariant kept.**
#push-options "--z3rlimit 40 --ifuel 1"
let post_of (ph: Ph.gc_phase) (minor: minor_state) (s: heap) (fp: U64.t) (sp: MP.scan_pos)
            (rs farr sl: Seq.seq U64.t) (n: nat) (ok: bool)
            (d2: minor_heap) (b2: U64.t) (s2: heap) (fp2: U64.t) (rs2: Seq.seq U64.t)
  : Lemma (requires GI.phase_shape minor s fp ph sp /\ GImpl.minor_slots_ok ph minor s sp rs farr sl n /\
                    FW.fshape (FMG.iph ph) s fp /\
                    (let a = FFP.fftal (FMG.iph ph) in
                     let r = P.collect a minor s fp rs in
                     ok == not (Fl.failed a minor s fp rs) /\
                     s2 == r.P.rmajor /\ fp2 == r.P.rst /\ ({ data = d2; bump = b2 } <: minor_state) == r.P.rminor /\
                     rs2 == PromoteSpec.rewrite_roots rs (P.promote a minor s fp rs).P.fwd))
          (ensures GImpl.minor_collect_post_with ph (GI.phase_free ph) minor s fp rs ok d2 b2 s2 fp2 rs2 /\
                   FW.fshape (FMG.iph ph) s2 fp2)
  = post_eqs ph minor s fp sp rs farr sl n d2 b2 s2 fp2 rs2;
    post_flag ph minor s fp sp rs farr sl n ok s2 rs2
#pop-options

/// ---------------------------------------------------------------------------
/// The collector's state (copies of akhil's)
/// ---------------------------------------------------------------------------

/// The collection keeps the phase's shape (copy of
/// `GC.Gen.Impl.minor_collect_keeps_shape`).
#push-options "--z3rlimit 30 --fuel 0 --ifuel 1"
let keeps_shape (minor: minor_state) (s: heap) (fp: U64.t) (ph: Ph.gc_phase) (sp: MP.scan_pos)
    (rs: Seq.seq U64.t) (ok: bool)
    (d2: minor_heap) (b2: U64.t) (s2: heap) (fp2: U64.t) (rs2: Seq.seq U64.t)
  : Lemma (requires GI.phase_shape minor s fp ph sp /\
                    MCFH.roots_valid_for_minor_collection minor s rs /\
                    (Ph.Marking? ph ==> MP.outside_refs_reached s sp (GMM.root_refs s rs)) /\
                    GImpl.minor_collect_post_with ph (GI.phase_free ph) minor s fp rs ok d2 b2 s2 fp2 rs2)
          (ensures GI.phase_shape ({ data = d2; bump = b2 } <: minor_state) s2 fp2 ph sp /\
                   (Ph.Marking? ph ==> MP.outside_refs_reached s2 sp (GMM.root_refs s2 rs2)))
  = match ph with
    | Ph.Idle ->
        GI.phase_free_idle ();
        CE.cheney_collect_spec_with_stw minor s fp rs;
        GI.phase_shape_idle minor s fp sp;
        CheneyPres.cheney_collect_preserves_collection_heap_shape minor s fp rs;
        GI.phase_shape_idle ({ data = d2; bump = b2 } <: minor_state) s2 fp2 sp
    | Ph.Marking ->
        GI.phase_free_marking ();
        GI.minor_keeps_marking_shape minor s fp rs sp
    | Ph.Sweeping c ->
        GI.phase_free_sweeping c;
        GI.minor_keeps_phase_shape minor s fp c rs sp
#pop-options

/// The collection keeps the mark cache (copy of
/// `GC.Gen.Impl.mark_cache_minor_at`).
let mark_cache_minor_at (minor: minor_state) (s: heap) (fp: U64.t) (ph: Ph.gc_phase) (sp: MP.scan_pos)
    (rs: Seq.seq U64.t) (s2: heap) (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos)
  : Lemma (requires GI.phase_shape minor s fp ph sp /\ MS.mark_cache_ok s ph st ov p /\
                    s2 == (CheneySpec.cheney_collect_spec_with ph (GI.phase_free ph) minor s fp rs).mc_major)
          (ensures MS.mark_cache_ok s2 ph st ov p)
  = if Ph.Marking? ph then begin
      GI.phase_free_marking ();
      GI.phase_shape_collection minor s fp ph sp;
      MS.mark_cache_minor minor s fp rs st ov p
    end else
      MS.mark_cache_off s s2 ph ph st ov p

/// (Copy of `GC.Gen.Impl.mark_state_minor`.)
ghost
fn mark_state_minor (gh: GImpl.gen_heap_t) (minor: minor_state) (s: heap_state) (fp: U64.t)
    (ph: Ph.gc_phase) (sp: MP.scan_pos) (rs: Seq.seq U64.t) (s2: heap_state)
  requires GImpl.mark_state gh s ph sp **
           pure (GI.phase_shape minor s fp ph sp /\
                 s2 == (CheneySpec.cheney_collect_spec_with ph (GI.phase_free ph) minor s fp rs).mc_major)
  ensures GImpl.mark_state gh s2 ph sp
{
  unfold GImpl.mark_state;
  with st ov c f r mw. _;
  mark_cache_minor_at minor s fp ph sp rs s2 st ov (MSI.pos c f r);
  fold (GImpl.mark_state gh s2 ph sp)
}

/// ---------------------------------------------------------------------------
/// The minor collection
/// ---------------------------------------------------------------------------

/// **The minor collection**: akhil's `GC.Gen.Impl.minor_collect` contract,
/// with first-fit's invariant at the phase before and after.
#push-options "--z3rlimit 30 --fuel 0 --ifuel 1"
fn minor_collect (gh: GImpl.gen_heap_t)
                 (roots: array U64.t) (nroots: SZ.t)
                 (fwd_arr: array U64.t)
                 (queue: larray U64.t FA.queue_size)
                 (slots: array U64.t) (nslots: SZ.t)
  requires GImpl.gc_state gh 'd 'b 's 'fp 'ph 'sp **
           pts_to roots 'rs **
           pts_to fwd_arr 'farr **
           pts_to queue 'qv **
           pts_to slots 'sl **
           pure (SZ.v nroots == Seq.length 'rs /\
                 GImpl.minor_slots_ok 'ph ({ data = 'd; bump = 'b } <: minor_state) 's 'sp
                   'rs 'farr 'sl (SZ.v nslots) /\
                 FW.fshape (FMG.iph 'ph) 's 'fp)
  returns ok: bool
  ensures exists* d2 b2 s2 fp2 rs2 farr2 qv2.
    GImpl.gc_state gh d2 b2 s2 fp2 'ph 'sp **
    pts_to roots rs2 **
    pts_to fwd_arr farr2 **
    pts_to queue qv2 **
    pts_to slots 'sl **
    pure (GImpl.minor_collect_post_with 'ph (GI.phase_free 'ph) ({ data = 'd; bump = 'b } <: minor_state)
            's 'fp 'rs ok d2 b2 s2 fp2 rs2 /\
          (Ph.Marking? 'ph ==> MP.outside_refs_reached s2 'sp (GMM.root_refs s2 rs2)) /\
          FW.fshape (FMG.iph 'ph) s2 fp2)
{
  unfold GImpl.gc_state;
  unfold GImpl.is_gen_heap;
  unfold GImpl.gen_phase;
  pre_of 'ph ({ data = 'd; bump = 'b } <: minor_state) 's 'fp 'sp 'rs 'farr 'sl (SZ.v nslots);
  rewrite (Alloc.is_phase gh.phase_ref 's 'ph)
       as (Alloc.is_phase gh.phase_ref 's (FAl.gph (FMG.iph 'ph)));
  A.pts_to_len queue;
  let ok = FFM.minor_collect gh.minor gh.major gh.fp_ref gh.phase_ref roots nroots fwd_arr queue slots nslots
             #(FMG.iph 'ph);
  with d2 b2. assert (is_minor gh.minor d2 b2);
  with s2. assert (is_heap gh.major s2);
  with fp2. assert (R.pts_to gh.fp_ref fp2);
  with rs2. assert (pts_to roots rs2);
  post_of 'ph ({ data = 'd; bump = 'b } <: minor_state) 's 'fp 'sp 'rs 'farr 'sl (SZ.v nslots) ok
    d2 b2 s2 fp2 rs2;
  rewrite (Alloc.is_phase gh.phase_ref s2 (FAl.gph (FMG.iph 'ph)))
       as (Alloc.is_phase gh.phase_ref s2 'ph);
  keeps_shape ({ data = 'd; bump = 'b } <: minor_state) 's 'fp 'ph 'sp 'rs ok d2 b2 s2 fp2 rs2;
  mark_state_minor gh ({ data = 'd; bump = 'b } <: minor_state) 's 'fp 'ph 'sp 'rs s2;
  fold (GImpl.gen_phase gh s2 'ph);
  fold (GImpl.is_gen_heap gh d2 b2 s2 fp2);
  fold (GImpl.gc_state gh d2 b2 s2 fp2 'ph 'sp);
  ok
}
#pop-options

/// ---------------------------------------------------------------------------
/// A witness: the initial heap meets the precondition
/// ---------------------------------------------------------------------------

/// The empty nursery (a spec value, so not extracted).
noextract
let m_empty : minor_state = minor_reset (minor_init (Seq.create minor_heap_size 0uy))

/// Nothing is in the empty sequence.
let not_mem_empty (x: U64.t) : Lemma (~(Seq.mem x (Seq.empty #U64.t)))
  = FStar.Classical.move_requires (Seq.Properties.mem_index x) (Seq.empty #U64.t)

/// The initial heap's one block is free: the remembered set may be empty.
#push-options "--z3rlimit 20 --ifuel 1"
let init_slots (_: unit)
  : Lemma (ref_table_sound_with free_stw FAl.init_heap Seq.empty 0 /\
           ref_table_covers_with free_stw FAl.init_heap Seq.empty 0 /\
           MinorFwd.remembered_targets_in_roots FAl.init_heap Seq.empty Seq.empty 0 /\
           MinorFwd.roots_valid_with free_stw m_empty FAl.init_heap Seq.empty)
  = GC.Spec.Top.FFInit.objs ();
    MCFH.remembered_targets_in_roots_intro_by_slots FAl.init_heap Seq.empty Seq.empty 0;
    FStar.Classical.forall_intro not_mem_empty
#pop-options

/// **The initial heap, idle, with an empty nursery, no roots and no
/// remembered slots, meets `minor_collect`'s precondition**: akhil's
/// collector state (its pure part, `GI.phase_shape`) and the collection's
/// arguments (`minor_slots_ok`), and first-fit's invariant (`fshape`).
/// (The rest of `gc_state` -- the heap's, the nursery's and the phase
/// record's cells, and the mark state with the stack empty -- is what the
/// bridge's heap set-up allocates.)
#push-options "--z3rlimit 20 --ifuel 1"
let init_pre (_: unit)
  : Lemma (let farr = Seq.create FA.fwd_array_size 0UL in
           GI.phase_shape m_empty FAl.init_heap FAl.init_fp Ph.Idle MP.scan_none /\
           GImpl.minor_slots_ok Ph.Idle m_empty FAl.init_heap MP.scan_none Seq.empty farr Seq.empty 0 /\
           FW.fshape (FMG.iph Ph.Idle) FAl.init_heap FAl.init_fp)
  = GC.Spec.Top.FFInit.idle ();
    GC.Spec.Top.CodeFFGen.idle_major FAl.init_heap FAl.init_fp;
    GenInv.collection_heap_shape_after_minor_reset (minor_init (Seq.create minor_heap_size 0uy))
      FAl.init_heap FAl.init_fp;
    GI.phase_shape_idle m_empty FAl.init_heap FAl.init_fp MP.scan_none;
    GI.phase_free_idle ();
    init_slots ()
#pop-options
