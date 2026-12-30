/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.WitnessFF - Theorem 1 is not vacuous for the first-fit
/// collector: a run that satisfies every hypothesis of `steady_bound_local`
/// ---------------------------------------------------------------------------
///
/// The collector is `FFComps.fc`, on a heap of `msize` words with a nursery of
/// `ywords`, both abstract; the only hypothesis is `FFWState.ff_room`
/// (32 <= msize, 4 <= ywords), as for the witness runs of GC.Spec.Top.  The
/// steps are theirs (FFWStep, FFWRun).  The run `es`, 33 events, o = 120
/// (OCaml's default), lv = 8, d = 2; words with headers:
///
///   0-4    A (3 words), B (2), C (2, C.0 = B), K (4, a closure); roots K, C
///   5-15   cycle 1: 11 words in use, 8 live (B, C, K), frees A
///   16-17  D (2 words, D.0 = B) allocated; roots D, K
///   18-29  cycle 2: 10 words in use, 8 live (B, D, K), frees C
///   30-32  two young blocks, and the minor collection that promotes them:
///          12 words in use
///
/// B is reachable only through C, then only through D.  The second sweep
/// passes over A, already free: that step is not in the runs of GC.Spec.Top
/// (`sweep_free`).

module GC.Spec.Pacing.WitnessFF

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Low
open GC.Spec.Top.ByteRep
open GC.Spec.Top.ByteFacts
open GC.Spec.Top.Run
open GC.Spec.Top.RunFacts
open GC.Spec.Top.FFAlloc
open GC.Spec.Top.FFWModel
open GC.Spec.Top.FFWState
open GC.Spec.Top.FFWOps
open GC.Spec.Top.FFWStep
open GC.Spec.Top.FFWRun
module M = GC.Spec.Top.Heap
module R = GC.Spec.Top.Rep
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module C = FStar.Classical
module U64 = FStar.UInt64
module TM = GC.Spec.Top.ToyMark
module BM = GC.Spec.Top.ByteMark
module FWA = GC.Spec.Top.FFWAlloc
module FWS = GC.Spec.Top.FFWSweep
module FSw = GC.Spec.Top.FFSweep
module FS = GC.Spec.FusedSweep
module FL = GC.Spec.FreeList
module SPI = GC.Spec.SweepPhase.Intrinsic
module Header = GC.Lib.Header
module FM0 = GC.Spec.Top.FFWMinor0
module FM2 = GC.Spec.Top.FFWMinor2
module MK = GC.Spec.Top.FFWMark
module OK = GC.Spec.Top.FFWOk
module YW = GC.Spec.Top.FFWYoung
module SQ = GC.Spec.Top.FFWSeq
module FC = GC.Spec.Top.FFComps
module W = GC.Spec.Pacing.Words
module S = GC.Spec.Pacing.Steady
module A = GC.Spec.Pacing.Arith
module W2 = GC.Spec.Pacing.WitnessTwo

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The sweep at a block already free, not after a free block
/// ---------------------------------------------------------------------------

/// No free block ends at `o`.
let none_before (m: M.mheap) (o: nat) : prop =
  forall (b: nat). M.is_block m b /\ M.col_of m b == M.Blue ==> b + M.wz_of m b + 1 <> o

/// So the last cell behind the cursor does not end there.
#push-options "--z3rlimit 40"
let cell_end (g: heap) (m: M.mheap) (o: nat) (y: U64.t)
  : Lemma (requires brepr m g /\ none_before m o /\ FL.fl_cell g y)
          (ensures U64.v y + FS.wosize_at g y * 8 <> pos o)
  = let x : obj_addr = y in
    obj_maddr g x;
    let b = maddr x in
    mblock m g b;
    mhdr m g b;
    wosize_of_object_spec x g

let not_after_free (g: heap) (m: M.mheap) (o: nat)
  : Lemma (requires brepr m g /\ brep_ok m /\ M.is_block m o /\ o > 0 /\ none_before m o /\ o <= msize)
          (ensures FS.prev_free g (SPI.state_at g (FWS.cur o)) == false)
  = base_facts ();
    FWS.cur_v o;
    FWS.no_frag g m o;
    SPI.max_cell_below_spec g (pos o - 1);
    C.move_requires (cell_end g m o) (SPI.last_cell_behind g (pos o))
#pop-options

/// **A free block is left alone.**
#push-options "--z3rlimit 40"
let sweep_free (h: heap) (s: ffst) (m: M.mheap) (o: nat)
  : Lemma (requires brepr m h /\ brep_ok m /\ M.is_block m o /\ o > 0 /\ M.col_of m o == M.Blue /\ none_before m o)
          (ensures (let (c', h', s', _) = FSw.ffstep (FWS.cur o) h s in
                    U64.v c' == pos (o + M.wz_of m o + 1) /\ s'.fp == s.fp /\ brepr m h'))
  = let g = gl h s in
    cabs_set_low h s.lo;
    base_facts ();
    FWS.hdr_read g m o;
    FWS.col_read (read_word g (hp o)) Header.Blue;
    msize_pos (o + M.wz_of m o);
    FWS.cur_v o;
    U64.v_inj (FWS.cur o) (hp o);
    not_after_free g m o
#pop-options

let step_sweep_free (x: config fc) (d: dsc) (o: nat)
  : Lemma (requires holds x d /\ d.dph == T.Sweeping (FWS.cur o) /\ M.is_block (mk d.dst) o /\ o > 0 /\
                    M.col_of (mk d.dst) o == M.Blue /\ none_before (mk d.dst) o /\
                    o + M.wz_of (mk d.dst) o + 1 <= msize)
          (ensures holds (step fc x ESweep)
                         ({ d with dph = T.Sweeping (FWS.cur (o + M.wz_of (mk d.dst) o + 1)) }))
  = reveal_holds ();
    let m = mk d.dst in
    sweep_free x.w.T.cmaj x.ast m o;
    let (c', _, _, _) = FSw.ffstep (FWS.cur o) x.w.T.cmaj x.ast in
    FWS.cur_v (o + M.wz_of m o + 1);
    U64.v_inj c' (FWS.cur (o + M.wz_of m o + 1))

/// ---------------------------------------------------------------------------
/// The run
/// ---------------------------------------------------------------------------

let vA = SQ.vA
let vB = SQ.vB
let vC = SQ.vC
let vK = SQ.vK
let vK2 = SQ.vK2
let vD : M.value = M.VPtr (M.Major xD)
let i1 = SQ.i1
let iw = SQ.iw
let y1 = SQ.y1
let y2 = SQ.y2

let sl_C : list T.move = BM.obj_moves xC 1 true
let sl_D : list T.move = BM.obj_moves xD 1 true

let es : list event = [
  EAlloc 2 0 [i1; i1]; EAlloc 1 0 [i1]; EAlloc 1 0 [vB]; EAlloc 3 M.closure_tag [i1; iw; i1]; ERoots [vK; vC];  (* 0-4 *)
  EStart; ESlice sl_C; ESlice MK.sl_B; ESlice MK.sl_K; EHandover;                                                (* 5-9 *)
  ESweep; ESweep; ESweep; ESweep; ESweep; EEnd;                                                                  (* 10-15 *)
  EAlloc 1 0 [vB]; ERoots [vD; vK];                                                                              (* 16-17 *)
  EStart; ESlice sl_D; ESlice MK.sl_B; ESlice MK.sl_K; EHandover;                                                (* 18-22 *)
  ESweep; ESweep; ESweep; ESweep; ESweep; ESweep; EEnd;                                                          (* 23-29 *)
  EYoungAlloc 1 0 [vK2]; EYoungAlloc 1 0 [iw]; EMinor                                                            (* 30-32 *)
]

let len () : Lemma (L.length es == 33) = assert_norm (L.length es == 33)

let cs (i: nat) : GTot (config fc) = at fc msize ywords es i

/// The first `n` events are allowed (sealed).
[@@"opaque_to_smt"]
let oks (n: nat) : prop = forall (i: nat). i < n ==> i < L.length es /\ ok_at Sequential (cs i) (ev es i)

/// After event `i`: `d` describes the configuration.
let go (i: nat) (d: dsc) : prop = oks (i + 1) /\ holds (cs (i + 1)) d

/// Before event `i`, `e`.
let pt (i: nat) (e: event) (d: dsc) : prop = ff_room /\ oks i /\ i < L.length es /\ ev es i == e /\ holds (cs i) d

let oks_next (i: nat)
  : Lemma (requires oks i /\ i < L.length es /\ ok_at Sequential (cs i) (ev es i)) (ensures oks (i + 1))
  = reveal_opaque (`%oks) oks

let gone (i: nat) (e: event) (d: dsc)
  : Lemma (requires oks i /\ i < L.length es /\ ev es i == e /\ ok_at Sequential (cs i) e /\ holds (step fc (cs i) e) d)
          (ensures go i d)
  = oks_next i; at_succ fc msize ywords es i

/// ---------------------------------------------------------------------------
/// The heaps
/// ---------------------------------------------------------------------------

let s1 = SQ.st1
let s2 = SQ.st2
let s3 = SQ.st3
let s4 = SQ.st4
let s5 = { s4 with cc = Some M.Grey; ck = Some M.Grey }
let s6 = { s5 with cc = Some M.Black; cb = Some M.Grey }
let s7 = { s6 with cb = Some M.Black }
let s8 = { s7 with ck = Some M.Black }
let s9 = { s8 with ck = Some M.White }
let s10 = { s9 with cc = Some M.White }
let s11 = { s10 with cb = Some M.White }
let s12 = { s11 with ca = Some M.Blue; a0 = s11.lk; lk = vA }
let s13 = { s12 with f = sub msize 14; cd = Some M.White; d0 = vB }
let s14 = { s13 with cd = Some M.Grey; ck = Some M.Grey }
let s15 = { s14 with cd = Some M.Black; cb = Some M.Grey }
let s16 = { s15 with cb = Some M.Black }
let s17 = { s16 with ck = Some M.Black }
let s18 = { s17 with cd = Some M.White }
let s19 = { s18 with ck = Some M.White }
let s20 = { s19 with cc = Some M.Blue; c0 = s19.lk; lk = vC }
let s21 = { s20 with cb = Some M.White }
let s22 = { s21 with f = sub msize 18; cp1 = Some M.White; cp2 = Some M.White }

let ym0 : M.mheap = M.empty_heap ywords
let de (ph: T.phase U64.t) (st: wst) (rs: list M.value) : dsc =
  { dph = ph; dst = st; dys = FM0.ms0; dym = ym0; drt = rs }
let sw (o: nat) : T.phase U64.t = T.Sweeping (FWS.cur o)
let r1 : list M.value = [vK; vC]
let r2 : list M.value = [vD; vK]
let dy1 () : GTot dsc = { de T.Idle s21 r2 with dys = YW.ms1 vK2; dym = YW.ym1 vK2; drt = y1 :: r2 }
let dy2 () : GTot dsc = { de T.Idle s21 r2 with dys = YW.ms2 vK2 iw; dym = YW.ym2 vK2 iw; drt = y2 :: y1 :: r2 }
let dend : dsc = de T.Idle s22 (M.VPtr (M.Major xP1) :: M.VPtr (M.Major xP2) :: r2)

/// ---------------------------------------------------------------------------
/// Freeing A
/// ---------------------------------------------------------------------------

#push-options "--z3rlimit 40"
let free_A (st: wst)
  : Lemma (requires ff_room /\ Some? st.ca)
          (ensures R.heq (FWS.freed (mk st) xA) (mk ({ st with ca = Some M.Blue; a0 = st.lk; lk = vA })))
  = xs ()

let free_A_ok (st: wst)
  : Lemma (requires ff_room /\ OK.ok st /\ Some? st.ca /\ st.f >= 1)
          (ensures OK.ok ({ st with ca = Some M.Blue; a0 = st.lk; lk = vA }))
  = okm_def (mk st);
    xs ();
    let m = mk st in
    blk st xA;
    brep_block m xA;
    rehd_shape m xA ({ M.wz = M.wz_of m xA; M.tag = 0; M.col = M.Blue });
    same_shape_ok m (FWS.freed1 m xA);
    assert (M.covers (FWS.freed1 m xA) xA (xA + 1));
    brep_size m; brep_block m 0;
    assert (M.covers m 0 1);
    brep_store m 1;
    setb_shape (FWS.freed1 m xA) (xA + 1) (m.M.body 1);
    same_shape_ok (FWS.freed1 m xA) (FWS.freed2 m xA);
    assert (M.covers (FWS.freed2 m xA) 0 1);
    major_storable xA;
    setb_shape (FWS.freed2 m xA) 1 vA;
    same_shape_ok (FWS.freed2 m xA) (FWS.freed m xA);
    free_A st;
    let st' = { st with ca = Some M.Blue; a0 = st.lk; lk = vA } in
    brep_of_heq (FWS.freed m xA) (mk st');
    okm_def (mk st')
#pop-options

/// ---------------------------------------------------------------------------
/// The mark: the start, and the block that points to B
/// ---------------------------------------------------------------------------

/// C, or D, pointing to B.
let to_B (st: wst) (t: nat) : prop =
  Some? st.cb /\ ((t == xC /\ Some? st.cc /\ st.c0 == vB) \/ (t == xD /\ Some? st.cd /\ st.d0 == vB))

#push-options "--fuel 2 --z3rlimit 40"
let edge_to_B (st: wst) (t x: nat)
  : Lemma (requires ff_room /\ to_B st t) (ensures TM.edge_b (mk st) t x == (x = xB))
  = xs (); MK.pm_ptr st xB x
#pop-options

let slice_to_B (st: wst) (t: nat)
  : Lemma (requires ff_room /\ to_B st t /\ st.cb == Some M.White)
          (ensures R.heq (TM.tmslice_with (mk st) t) (mk (recol (recol st t M.Black) xB M.Grey)))
  = xs ();
    C.forall_intro (C.move_requires (edge_to_B st t))

/// At a cycle's start: B, C, D, K white where allocated, C and D pointing to B.
let ready (st: wst) : prop =
  st.cb == Some M.White /\ st.cc == Some M.White /\ st.ck == Some M.White /\ st.c0 == vB /\
  (st.cd == None \/ (st.cd == Some M.White /\ st.d0 == vB)) /\ st.ce == None /\
  st.cp1 == None /\ st.cp2 == None /\ st.cp3 == None /\ st.cp4 == None /\
  (st.ca == Some M.White \/ st.ca == Some M.Blue)

let in_S (st: wst) (x: nat) : prop = x == xB \/ x == xC \/ x == xK \/ (x == xD /\ Some? st.cd)

let two_w (st: wst) (a b: nat) : M.world =
  { M.maj = mk st; M.yng = ym0; M.roots = [M.VPtr (M.Major a); M.VPtr (M.Major b)]; M.rem = [] }

#push-options "--fuel 3"
let out_two (st: wst) (a b x: nat)
  : Lemma (requires ff_room /\ present st a /\ present st b)
          (ensures TM.outside_b (two_w st a b) x == (x = a || x = b))
  = MK.young_none (two_w st a b) x;
    MK.pm_ptr st a x; MK.pm_ptr st b x
#pop-options

let edge_S (st: wst) (x x': nat)
  : Lemma (requires ff_room /\ ready st /\ in_S st x /\ M.major_edge (mk st) x x') (ensures in_S st x')
  = xs ();
    TM.edge_b_iff (mk st) x x';
    if x = xB then MK.edge_B st x' else if x = xK then MK.edge_K st x' else edge_to_B st x x'

let out_S (st: wst) (a b x: nat)
  : Lemma (requires ff_room /\ present st a /\ present st b /\ in_S st a /\ in_S st b /\ M.outside_ref (two_w st a b) x)
          (ensures in_S st x)
  = TM.outside_b_iff (two_w st a b) x; out_two st a b x

let white_S (st: wst) (a b o: nat)
  : Lemma (requires ff_room /\ ready st /\ present st a /\ present st b /\ in_S st a /\ in_S st b)
          (ensures M.reachable (two_w st a b) o ==> M.is_block (mk st) o /\ M.col_of (mk st) o == M.White)
  = xs ();
    C.forall_intro (C.move_requires (out_S st a b));
    C.forall_intro_2 (C.move_requires_2 (edge_S st));
    let r () : Lemma (requires M.reachable (two_w st a b) o) (ensures in_S st o)
      = eliminate exists (r: M.reach (two_w st a b) o). True
        with GC.Spec.Top.ToyComps.reach_within (two_w st a b) (in_S st) o r in
    C.move_requires r ()

let no_dark_S (st: wst) (o: nat)
  : Lemma (requires ff_room /\ ready st) (ensures M.is_block (mk st) o ==> not (M.dark (M.col_of (mk st) o)))
  = xs ()

let start_pre (st: wst) (a b: nat)
  : Lemma (requires ff_room /\ ready st /\ present st a /\ present st b /\ in_S st a /\ in_S st b /\ okm (mk st))
          (ensures T.mark_start_pre (two_w st a b))
  = okm_def (mk st);
    GC.Spec.Top.FFWStart.brep_wf (mk st);
    C.forall_intro (C.move_requires (no_dark_S st));
    C.forall_intro (C.move_requires (white_S st a b))

#push-options "--z3rlimit 40"
let start_two (st: wst) (a b: nat)
  : Lemma (requires ff_room /\ ready st /\ present st a /\ present st b /\ in_S st a /\ in_S st b)
          (ensures R.heq (TM.tmstart (two_w st a b)) (mk (recol (recol st b M.Grey) a M.Grey)))
  = xs ();
    C.forall_intro (C.move_requires (out_two st a b))
#pop-options

/// ---------------------------------------------------------------------------
/// One lemma per kind of event in the cycles
/// ---------------------------------------------------------------------------

let start_go (i a b: nat) (st st': wst)
  : Lemma (requires pt i EStart (de T.Idle st [M.VPtr (M.Major a); M.VPtr (M.Major b)]) /\
                    ready st /\ present st a /\ present st b /\ in_S st a /\ in_S st b /\
                    st' == recol (recol st b M.Grey) a M.Grey)
          (ensures go i (de T.Marking st' [M.VPtr (M.Major a); M.VPtr (M.Major b)]))
  = let d = de T.Idle st [M.VPtr (M.Major a); M.VPtr (M.Major b)] in
    holds_brep (cs i) d;
    start_pre st a b; start_two st a b;
    xs ();
    OK.recol_ok st b M.Grey; OK.recol_ok (recol st b M.Grey) a M.Grey;
    step_start (cs i) d st'; ok_start Sequential (cs i) d;
    gone i EStart (de T.Marking st' [M.VPtr (M.Major a); M.VPtr (M.Major b)])

let slice_go (i t: nat) (mvs: list T.move) (st st': wst) (rs: list M.value)
  : Lemma (requires pt i (ESlice mvs) (de T.Marking st rs) /\
                    present st t /\ M.col_of (mk st) t == M.Grey /\ mvs == BM.obj_mv (mk st) t /\
                    R.heq (TM.tmslice_with (mk st) t) (mk st') /\ okm (mk st'))
          (ensures go i (de T.Marking st' rs))
  = let d = de T.Marking st rs in
    blk st t;
    step_slice (cs i) d t st' mvs; ok_slice Sequential (cs i) d t mvs;
    gone i (ESlice mvs) (de T.Marking st' rs)

/// The three slices: the block pointing to B, B, and K.
let slice_B_go (i t: nat) (mvs: list T.move) (st st': wst) (rs: list M.value)
  : Lemma (requires pt i (ESlice mvs) (de T.Marking st rs) /\
                    to_B st t /\ st.cb == Some M.White /\ M.col_of (mk st) t == M.Grey /\ mvs == BM.obj_moves t 1 true /\
                    st' == recol (recol st t M.Black) xB M.Grey)
          (ensures go i (de T.Marking st' rs))
  = holds_brep (cs i) (de T.Marking st rs);
    xs ();
    slice_to_B st t;
    OK.recol_ok st t M.Black; OK.recol_ok (recol st t M.Black) xB M.Grey;
    slice_go i t mvs st st' rs

let slice_leaf_go (i t: nat) (mvs: list T.move) (st st': wst) (rs: list M.value)
  : Lemma (requires pt i (ESlice mvs) (de T.Marking st rs) /\
                    ((t == xB /\ mvs == MK.sl_B) \/ (t == xK /\ mvs == MK.sl_K)) /\ present st t /\
                    M.col_of (mk st) t == M.Grey /\ st' == recol st t M.Black)
          (ensures go i (de T.Marking st' rs))
  = holds_brep (cs i) (de T.Marking st rs);
    xs ();
    (if t = xB then (MK.slice_B st; MK.mv_B st) else (MK.slice_K st; MK.mv_K st));
    OK.recol_ok st t M.Black;
    slice_go i t mvs st st' rs

let hand_go (i: nat) (st: wst) (rs: list M.value)
  : Lemma (requires pt i EHandover (de T.Marking st rs) /\
                    T.no_grey (mk st))
          (ensures go i (de (sw 0) st rs))
  = let d = de T.Marking st rs in
    step_handover (cs i) d; ok_handover Sequential (cs i) d;
    gone i EHandover (de (sw 0) st rs)

/// The sweep's steps: at the bottom block, at a survivor, at a free block.
let head_go (i: nat) (st: wst) (rs: list M.value)
  : Lemma (requires pt i ESweep (de (sw 0) st rs) /\ st.f + 1 <= msize)
          (ensures go i (de (sw (st.f + 1)) st rs))
  = let d = de (sw 0) st rs in
    step_sweep_head (cs i) d; ok_sweep Sequential (cs i) d 0;
    gone i ESweep (de (sw (st.f + 1)) st rs)

let keep_go (i o n: nat) (st st': wst) (rs: list M.value)
  : Lemma (requires pt i ESweep (de (sw o) st rs) /\ present st o /\
                    M.col_of (mk st) o == M.Black /\ n == o + M.wz_of (mk st) o + 1 /\ o + 1 < msize /\ n <= msize /\
                    st' == recol st o M.White)
          (ensures go i (de (sw n) st' rs))
  = let d = de (sw o) st rs in
    blk st o; recol_eq st o M.White;
    step_sweep_black (cs i) d o st'; ok_sweep Sequential (cs i) d o;
    gone i ESweep (de (sw n) st' rs)

let end_go (i: nat) (st: wst) (rs: list M.value)
  : Lemma (requires pt i EEnd (de (sw msize) st rs))
          (ensures go i (de T.Idle st rs))
  = let d = de (sw msize) st rs in
    step_end (cs i) d; ok_end Sequential (cs i) d;
    gone i EEnd (de T.Idle st rs)

let free_go (i o n: nat) (st st': wst) (rs: list M.value)
  : Lemma (requires pt i ESweep (de (sw o) st rs) /\ present st o /\
                    M.col_of (mk st) o == M.White /\ o > st.f + 1 /\ st.f >= 1 /\ FWS.blue_below (mk st) o /\
                    n == o + M.wz_of (mk st) o + 1 /\ o + 1 < msize /\ n <= msize /\
                    R.heq (FWS.freed (mk st) o) (mk st') /\ okm (mk st'))
          (ensures go i (de (sw n) st' rs))
  = let d = de (sw o) st rs in
    blk st o;
    step_sweep_white (cs i) d o st'; ok_sweep Sequential (cs i) d o;
    gone i ESweep (de (sw n) st' rs)

/// At C, garbage, all blocks below it kept.
let free_C_go (i: nat) (st: wst) (rs: list M.value)
  : Lemma (requires pt i ESweep (de (sw xC) st rs) /\ st.cc == Some M.White /\ st.ck == Some M.White /\ st.cd == Some M.White /\
                    st.ce == None /\ st.cp1 == None /\ st.cp2 == None /\ st.cp3 == None /\ st.cp4 == None /\
                    st.f == sub msize 14)
          (ensures go i (de (sw xB) ({ st with cc = Some M.Blue; c0 = st.lk; lk = vC }) rs))
  = holds_brep (cs i) (de (sw xC) st rs);
    xs (); free_C st; OK.freed_ok st;
    free_go i xC xB st ({ st with cc = Some M.Blue; c0 = st.lk; lk = vC }) rs

/// At A, free since the last cycle: A's lower neighbour B is live.
let skip_go (i: nat) (st: wst) (rs: list M.value)
  : Lemma (requires pt i ESweep (de (sw xA) st rs) /\ st.ca == Some M.Blue /\ st.cb == Some M.White /\ st.f + 1 < xA)
          (ensures go i (de (sw msize) st rs))
  = xs ();
    step_sweep_free (cs i) (de (sw xA) st rs) xA; ok_sweep Sequential (cs i) (de (sw xA) st rs) xA;
    gone i ESweep (de (sw msize) st rs)

/// ---------------------------------------------------------------------------
/// The run, event by event
/// ---------------------------------------------------------------------------

let alloc_go (i: nat) (sz: M.size_t) (tag: M.tag_t) (vs: list M.value) (o: nat) (st st': wst) (rs: list M.value)
  : Lemma (requires pt i (EAlloc sz tag vs) (de T.Idle st rs) /\ sz + 2 <= st.f /\ o == st.f - sz /\ st.f < msize /\ tag <> M.infix_tag /\
                    L.length vs == sz /\ R.storable_all byte_rep vs /\ no_young vs == true /\
                    fill_ok (wd (de T.Idle st rs)) tag vs /\
                    R.heq (M.fill (FWA.split (mk st) st.f sz tag M.White) (st.f - sz) vs) (mk st'))
          (ensures go i (de T.Idle st' (M.VPtr (M.Major o) :: rs)))
  = let d = de T.Idle st rs in
    step_alloc (cs i) d sz tag vs st'; ok_alloc Sequential (cs i) d sz tag vs;
    gone i (EAlloc sz tag vs) (de T.Idle st' (M.VPtr (M.Major o) :: rs))

/// The roots become the blocks `a` and `b`, both roots before.
#push-options "--fuel 3"
let roots_go (i a b: nat) (st: wst) (rs: list M.value)
  : Lemma (requires pt i (ERoots [M.VPtr (M.Major a); M.VPtr (M.Major b)]) (de T.Idle st rs) /\
                    present st a /\ present st b /\ L.memP (M.VPtr (M.Major a)) rs /\ L.memP (M.VPtr (M.Major b)) rs)
          (ensures go i (de T.Idle st [M.VPtr (M.Major a); M.VPtr (M.Major b)]))
  = let d = de T.Idle st rs in
    let rs' = [M.VPtr (M.Major a); M.VPtr (M.Major b)] in
    xs (); blk st a; blk st b; st_maj a; st_maj b;
    reach_root (wd d) a a; reach_root (wd d) b b;
    vmaj_ok (wd d) a a; vmaj_ok (wd d) b b;
    step_roots (cs i) d rs'; ok_roots Sequential (cs i) d rs';
    gone i (ERoots rs') (de T.Idle st rs')
#pop-options

#push-options "--z3rlimit 40"
let run_ABC () : Lemma (requires ff_room) (ensures holds (cs 3) (de T.Idle s3 [vC; vB; vA]) /\ oks 3)
  = len (); init_holds es; reveal_opaque (`%oks) (oks 0); xs (); SQ.stores (); SQ.ints (); SQ.mems ();
    assert_norm (ev es 0 == EAlloc 2 0 [i1; i1] /\ ev es 1 == EAlloc 1 0 [i1] /\ ev es 2 == EAlloc 1 0 [vB]);
    SQ.fill_ints (wd (de T.Idle st0 [])) 0 [i1; i1]; alloc_A st0 M.White;
    alloc_go 0 2 0 [i1; i1] xA st0 s1 [];
    SQ.fill_ints (wd (de T.Idle s1 [vA])) 0 [i1]; alloc_B s1 M.White;
    alloc_go 1 1 0 [i1] xB s1 s2 [vA];
    let w2 = wd (de T.Idle s2 [vB; vA]) in
    blk s2 xB; reach_root w2 xB xB; vmaj_ok w2 xB xB;
    SQ.fill_one w2 0 vB; alloc_C s2 M.White vB;
    alloc_go 2 1 0 [vB] xC s2 s3 [vB; vA]

let run_allocs () : Lemma (requires ff_room) (ensures holds (cs 4) (de T.Idle s4 [vK; vC; vB; vA]) /\ oks 4)
  = run_ABC (); len (); xs (); SQ.stores (); SQ.ints ();
    assert_norm (ev es 3 == EAlloc 3 M.closure_tag [i1; iw; i1]);
    SQ.fill_ints (wd (de T.Idle s3 [vC; vB; vA])) M.closure_tag [i1; iw; i1]; alloc_K s3 M.White;
    alloc_go 3 3 M.closure_tag [i1; iw; i1] xK s3 s4 [vC; vB; vA]

let run_mark1 () : Lemma (requires ff_room) (ensures holds (cs 5) (de T.Idle s4 r1) /\ holds (cs 10) (de (sw 0) s8 r1) /\ oks 10)
  = run_allocs (); len (); xs (); SQ.mems ();
    assert_norm (ev es 4 == ERoots r1 /\ ev es 5 == EStart /\ ev es 6 == ESlice sl_C /\ ev es 7 == ESlice MK.sl_B /\
                 ev es 8 == ESlice MK.sl_K /\ ev es 9 == EHandover /\ L.memP vC [vK; vC; vB; vA]);
    roots_go 4 xK xC s4 [vK; vC; vB; vA];
    start_go 5 xK xC s4 s5;
    slice_B_go 6 xC sl_C s5 s6 r1;
    slice_leaf_go 7 xB MK.sl_B s6 s7 r1;
    slice_leaf_go 8 xK MK.sl_K s7 s8 r1;
    hand_go 9 s8 r1

let run_sweep1 () : Lemma (requires ff_room) (ensures holds (cs 16) (de T.Idle s12 r1) /\ oks 16)
  = run_mark1 (); len (); xs ();
    assert_norm (ev es 10 == ESweep /\ ev es 11 == ESweep /\ ev es 12 == ESweep /\ ev es 13 == ESweep /\
                 ev es 14 == ESweep /\ ev es 15 == EEnd);
    head_go 10 s8 r1;
    keep_go 11 xK xC s8 s9 r1; keep_go 12 xC xB s9 s10 r1; keep_go 13 xB xA s10 s11 r1;
    holds_brep (cs 14) (de (sw xA) s11 r1);
    free_A s11; free_A_ok s11;
    free_go 14 xA msize s11 s12 r1;
    end_go 15 s12 r1

/// The program may store B in D: it reaches B through C.
let may_B () : Lemma (requires ff_room) (ensures fill_ok (wd (de T.Idle s12 r1)) 0 [vB])
  = xs (); assert_norm (L.memP vC r1);
    let w = wd (de T.Idle s12 r1) in
    assert (s12.cc == Some M.White /\ s12.cb == Some M.White /\ s12.c0 == vB);
    blk s12 xC; blk s12 xB;
    reach_root w xC xC; reach_edge w xC 0 xB xB; vmaj_ok w xB xB;
    SQ.fill_one w 0 vB

let alloc_D_go (i: nat) (st: wst) (rs: list M.value)
  : Lemma (requires pt i (EAlloc 1 0 [vB]) (de T.Idle st rs) /\ st.f == sub msize 12 /\ st.cd == None /\
                    fill_ok (wd (de T.Idle st rs)) 0 [vB])
          (ensures go i (de T.Idle ({ st with f = sub msize 14; cd = Some M.White; d0 = vB }) (vD :: rs)))
  = xs (); SQ.stores (); alloc_D st M.White vB;
    alloc_go i 1 0 [vB] xD st ({ st with f = sub msize 14; cd = Some M.White; d0 = vB }) rs

let run_D () : Lemma (requires ff_room) (ensures holds (cs 17) (de T.Idle s13 (vD :: r1)) /\ oks 17)
  = run_sweep1 (); len (); may_B ();
    assert_norm (ev es 16 == EAlloc 1 0 [vB]);
    assert (s12.f == sub msize 12 /\ s12.cd == None);
    alloc_D_go 16 s12 r1

let run_between () : Lemma (requires ff_room) (ensures holds (cs 18) (de T.Idle s13 r2) /\ oks 18)
  = run_D (); len (); xs ();
    assert_norm (ev es 17 == ERoots r2 /\ L.memP vD (vD :: r1) /\ L.memP vK (vD :: r1));
    roots_go 17 xD xK s13 (vD :: r1)

let run_mark2 () : Lemma (requires ff_room) (ensures holds (cs 23) (de (sw 0) s17 r2) /\ oks 23)
  = run_between (); len (); xs ();
    assert_norm (ev es 18 == EStart /\ ev es 19 == ESlice sl_D /\ ev es 20 == ESlice MK.sl_B /\ ev es 21 == ESlice MK.sl_K /\
                 ev es 22 == EHandover);
    start_go 18 xD xK s13 s14;
    slice_B_go 19 xD sl_D s14 s15 r2;
    slice_leaf_go 20 xB MK.sl_B s15 s16 r2;
    slice_leaf_go 21 xK MK.sl_K s16 s17 r2;
    hand_go 22 s17 r2

let run_to_C () : Lemma (requires ff_room) (ensures holds (cs 27) (de (sw xB) s20 r2) /\ oks 27)
  = run_mark2 (); len (); xs ();
    assert_norm (ev es 23 == ESweep /\ ev es 24 == ESweep /\ ev es 25 == ESweep /\ ev es 26 == ESweep);
    head_go 23 s17 r2;
    keep_go 24 xD xK s17 s18 r2; keep_go 25 xK xC s18 s19 r2;
    free_C_go 26 s19 r2

let run_sweep2 () : Lemma (requires ff_room) (ensures holds (cs 30) (de T.Idle s21 r2) /\ oks 30)
  = run_to_C (); len (); xs ();
    assert_norm (ev es 27 == ESweep /\ ev es 28 == ESweep /\ ev es 29 == EEnd);
    keep_go 27 xB xA s20 s21 r2;
    skip_go 28 s21 r2;
    end_go 29 s21 r2

let run_young () : Lemma (requires ff_room) (ensures holds (cs 32) (dy2 ()) /\ oks 32)
  = run_sweep2 (); len (); xs (); SQ.stores (); SQ.ints ();
    assert_norm (ev es 30 == EYoungAlloc 1 0 [vK2] /\ ev es 31 == EYoungAlloc 1 0 [iw] /\ L.memP vK r2);
    let d = de T.Idle s21 r2 in
    blk s21 xK; res_k2 s21; reach_root (wd d) xK xK; vmaj_ok (wd d) (xK + 2) xK;
    SQ.fill_one (wd d) 0 vK2; YW.yal1 vK2;
    step_yalloc (cs 30) d 1 0 [vK2]; ok_yalloc Sequential (cs 30) d 1 0 [vK2];
    gone 30 (EYoungAlloc 1 0 [vK2]) (dy1 ());
    SQ.fill_ints (wd (dy1 ())) 0 [iw]; YW.yal2 vK2 iw;
    step_yalloc (cs 31) (dy1 ()) 1 0 [iw]; ok_yalloc Sequential (cs 31) (dy1 ()) 1 0 [iw];
    gone 31 (EYoungAlloc 1 0 [iw]) (dy2 ())

let hv_s21 () : Lemma (FM2.st_hv s21)
  = assert_norm (FM2.hv s21.lk == true); assert_norm (FM2.hv s21.a0 == true); assert_norm (FM2.hv s21.a1 == true);
    assert_norm (FM2.hv s21.c0 == true); assert_norm (FM2.hv s21.d0 == true)

let promo_s21 () : Lemma (requires ff_room)
  (ensures s21.f == sub msize 14 /\ R.heq (FM2.m2 T.Idle vK2 iw (mk s21) s21.f) (mk s22))
  = xs ();
    assert_norm (s21.f == sub msize 14); assert_norm (s21.cp1 == None /\ s21.cp2 == None);
    promo_M s21 M.White M.White

let minor_go (x: config fc) (st st': wst) (rs: list M.value)
  : Lemma (requires ff_room /\ no_young rs == true /\ FM2.body_hv (mk st) /\ st.f == sub msize 14 /\
                    holds x ({ de T.Idle st rs with dys = YW.ms2 vK2 iw; dym = YW.ym2 vK2 iw; drt = y2 :: y1 :: rs }) /\
                    R.heq (FM2.m2 T.Idle vK2 iw (mk st) st.f) (mk st'))
          (ensures holds (step fc x EMinor) (de T.Idle st' (M.VPtr (M.Major xP1) :: M.VPtr (M.Major xP2) :: rs)) /\
                   ok_at Sequential x EMinor)
  = let d = { de T.Idle st rs with dys = YW.ms2 vK2 iw; dym = YW.ym2 vK2 iw; drt = y2 :: y1 :: rs } in
    xs (); SQ.stores ();
    assert_norm (FM2.hv iw == true /\ FM2.hv vK2 == true);
    FM2.step_minor2 x d vK2 iw rs st'; ok_minor Sequential x d

let run_all () : Lemma (requires ff_room) (ensures holds (cs 33) dend /\ oks 33)
  = run_young (); len (); hv_s21 (); FM2.mk_hv s21; promo_s21 ();
    assert_norm (ev es 32 == EMinor /\ no_young r2 == true);
    minor_go (cs 32) s21 s22 r2;
    gone 32 EMinor dend
#pop-options

/// ---------------------------------------------------------------------------
/// The words in use
/// ---------------------------------------------------------------------------

let wd_ (c: option M.colour) (w: nat) : nat = if None? c || c = Some M.Blue then 0 else w

/// The blocks, with the words in use.
let bs (st: wst) : list (nat & nat) =
  [(xA, wd_ st.ca 3); (xB, wd_ st.cb 2); (xC, wd_ st.cc 2); (xK, wd_ st.ck 4); (xD, wd_ st.cd 2);
   (xP1, wd_ st.cp1 2); (xP2, wd_ st.cp2 2)]

let wu (h: option M.header) : nat = match h with Some h -> if h.M.col = M.Blue then 0 else h.M.wz + 1 | None -> 0

let used_one (x: config fc) (d: dsc) (o: nat)
  : Lemma (requires holds x d) (ensures W.used_at x o == wu (mhd d.dst o))
  = mj_wd x d

#push-options "--fuel 8 --z3rlimit 40"
let bs_look (st: wst) (o: nat)
  : Lemma (requires ff_room /\ st.ce == None /\ st.cp3 == None /\ st.cp4 == None) (ensures wu (mhd st o) == W2.look (bs st) o)
  = xs ()

let bs_apart (st: wst) : Lemma (requires ff_room) (ensures W2.apart msize (bs st) == true) = xs ()

let used_is (i: nat) (st: wst) (rs: list M.value)
  : Lemma (requires ff_room /\ holds (cs i) (de T.Idle st rs) /\ st.ce == None /\ st.cp3 == None /\ st.cp4 == None)
          (ensures W.used_words (cs i) == W2.all_words (bs st))
  = mj_wd (cs i) (de T.Idle st rs);
    C.forall_intro (C.move_requires (used_one (cs i) (de T.Idle st rs)));
    C.forall_intro (C.move_requires (bs_look st));
    bs_apart st;
    W2.sum_look msize (bs st) (W.used_at (cs i))

let used_vals ()
  : Lemma (W2.all_words (bs s4) == 11 /\ W2.all_words (bs s12) == 8 /\ W2.all_words (bs s13) == 10 /\
           W2.all_words (bs s21) == 8 /\ W2.all_words (bs s22) == 12) = ()
#pop-options

/// ---------------------------------------------------------------------------
/// Theorem 1
/// ---------------------------------------------------------------------------

let shape_ok () : Lemma (W2.planned es 5 15 16 32 18 29 2)
  = len ();
    assert_norm (W2.kinds (W2.kind 5 15 16 32 18 29 2) es 0 == true);
    W2.two_planned es 5 15 16 32 18 29 2

let used_points ()
  : Lemma (requires ff_room)
          (ensures W.used_words (cs 5) == 11 /\ W.used_words (cs 16) == 8 /\ W.used_words (cs 18) == 10 /\
                   W.used_words (cs 30) == 8 /\ W.used_words (cs 33) == 12)
  = run_mark1 (); run_sweep1 (); run_between (); run_sweep2 (); run_all (); used_vals ();
    used_is 5 s4 r1; used_is 16 s12 r1; used_is 18 s13 r2; used_is 30 s21 r2;
    used_is 33 s22 dend.drt

let ok_run () : Lemma (requires ff_room) (ensures run_ok fc Sequential msize ywords es)
  = run_all (); len (); reveal_opaque (`%oks) (oks 33)

let first_within () : Lemma (A.within 120 ywords 2 8 3) = ()

/// **The hypotheses of `steady_bound_local`**, at o = 120, d = 2, lv = 8,
/// from cycle 1 on; the cycle frees 3 words.
let witness_hyps ()
  : Lemma (requires ff_room) (ensures W2.theorem_hyps fc msize ywords es 5 15 8 120 2 /\ W.freed_words fc msize ywords es 5 15 == 3)
  = FC.ff_components_ok (); ok_run (); shape_ok (); used_points (); first_within ();
    W2.two_hyps fc msize ywords es 120 5 15 16 32 18 29 2 8 3

/// **Theorem 1 applied to the run.**
let witness_bound () : Lemma (requires ff_room) (ensures S.bounded_after fc msize ywords es 15 8 120 2)
  = witness_hyps (); W2.two_bound fc msize ywords es 5 15 8 120 2

/// **How close**: the run ends with 12 words in use; the bound allows
/// 19 + 4 * ywords, so at least 35.  (That the bound can be reached is
/// `Witness.bound_reached`, for the toy, whose sizes are concrete.)
let bound_gap ()
  : Lemma (requires ff_room)
          (ensures W.used_words (cs (33)) == 12 /\ A.used_bound 120 ywords 2 8 (19 + 4 * ywords) /\
                   ~(A.used_bound 120 ywords 2 8 (20 + 5 * ywords)))
  = used_points ()
