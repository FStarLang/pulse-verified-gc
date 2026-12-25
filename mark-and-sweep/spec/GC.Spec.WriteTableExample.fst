/// ---------------------------------------------------------------------------
/// GC.Spec.WriteTableExample - a write that remembers nothing, on a full
/// table that holds a remembered slot (vacuity rule)
/// ---------------------------------------------------------------------------
///
/// The hypotheses of `WriteTable.write_g_any` and `write_tbl_any` hold, with
/// the table full and the write remembering nothing, at a run of each
/// collector:
///   - the witness run's first seven events (`CodeExample.pre 7`,
///     `CodePagesExample.pre 7`): A, B, C, K allocated and filled, A.0 := B,
///     A.1 := an infix pointer into K, roots [A].  There A, B and K are
///     reachable and C is in use and unreachable (`nontrivial`);
///   - a young block y holding 1 is allocated, and A.0 := y.  The slot
///     (A, 0) is remembered, and a table of capacity 1 is full;
///   - the write is A.1 := 1: not young, so nothing is remembered.
/// The original lemmas do not apply there: their room is `1 < 1`.

module GC.Spec.WriteTableExample

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.MinorHeap
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Run
module M = GC.Spec.Top.Heap
module R = GC.Spec.Top.Rep
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module U64 = FStar.UInt64
module Seq = FStar.Seq
module MS = GC.Gen.MarkState
module Y = GC.Spec.Top.Young
module BM = GC.Spec.Top.ByteMark
module BB = GC.Spec.Top.ByteBarrier
module FAl = GC.Spec.Top.FFAlloc
module CF = GC.Spec.Top.CodeFF
module CP = GC.Spec.Top.CodePages
module CR = GC.Spec.Top.CodeRun
module CM = GC.Spec.Top.CodeMinor
module FMi = GC.Spec.Top.CodeFFMinor
module FWr = GC.Spec.Top.CodeFFWrite
module Gl = GC.Spec.Top.CodeFFGlue
module PD = GC.Spec.Top.CodePagesDup
module PW = GC.Spec.Top.CodePagesWrite
module Own = GC.Spec.Top.CodePagesOwn
module GBr = GC.Gen.Barrier
module FM0 = GC.Spec.Top.FFWMinor0
module EX = GC.Spec.Top.CodeExample
module FE = GC.Spec.Top.FFRtExample
module FS = GC.Spec.Top.FFWState
module FO = GC.Spec.Top.FFWOps
module St = GC.Spec.Top.FFWStep
module I = GC.Spec.Top.FFWInc
module PE = GC.Spec.Top.CodePagesExample
module PRE = GC.Spec.Top.PagesRtExample
module PP = GC.Spec.Top.PWPre
module PDe = GC.Spec.Top.PWDesc
module PH = GC.Spec.Top.PWHyps
module WT = GC.Spec.WriteTable

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// The integer 1, the young block at the nursery's start, and the events.
let i1 : M.value = M.VInt 1
let y0 : M.value = M.VPtr (M.Young 0)
let ey : event = EYoungAlloc 1 0 [i1]
let ew0 (o: nat) : event = EWrite (M.Major o) 0 y0
let ew1 (o: nat) : event = EWrite (M.Major o) 1 i1

/// ---------------------------------------------------------------------------
/// The model world: A a root with two fields, y a root
/// ---------------------------------------------------------------------------

/// A block of two scannable fields.
let two (m: M.mheap) (o: nat) : prop = M.is_block m o /\ M.wz_of m o == 2 /\ M.tag_of m o == 0

let two_heq (m m': M.mheap) (o: nat)
  : Lemma (requires two m o /\ R.heq m m') (ensures two m' o) = ()

/// Both roots.
let rs (o: nat) : list M.value = [y0; M.VPtr (M.Major o)]

#push-options "--fuel 2"
let rs_mem (o: nat) : Lemma (L.memP y0 (rs o) /\ L.memP (M.VPtr (M.Major o)) (rs o)) = ()
#pop-options

/// A is reachable, y a value of the program's.
let world_ok (w: M.world) (o: nat)
  : Lemma (requires w.M.roots == rs o /\ M.is_block w.M.maj o /\ M.resolve w.M.yng 0 == Some 0)
          (ensures M.reachable w o /\ value_ok w y0)
  = rs_mem o;
    assert (M.resolve w.M.maj o == Some o);
    assert (M.root_ref w o);
    FStar.Classical.exists_intro (fun (_: M.reach w o) -> True) (M.RBase o ());
    FStar.Classical.exists_intro (fun (_: M.yreach w 0) -> True) (M.YRoot 0 0 ());
    assert (M.yreachable w 0)

/// The words stored.
let words (_: unit)
  : Lemma (requires 4 <= ywords) (ensures storable_w y0 /\ storable_w i1 /\ M.scannable 0 == true)
  = young_storable 0; odd_storable 1

/// The empty nursery has room for it.
let ms0_room (ms: minor_state)
  : Lemma (requires ms == FM0.ms0)
          (ensures U64.v ms.bump == 0 /\ U64.v ms.bump % 8 == 0 /\ 1 <= GC.Gen.Base.max_young_wosize /\
                   U64.v ms.bump + 8 * (1 + 1) <= GC.Gen.Base.minor_heap_size)
  = GC.Gen.Base.minor_heap_size_at_least_two_one_field_objects ();
    FStar.Math.Lemmas.small_mod 0 8

/// The first allocation of an empty nursery, and its pointer.
#push-options "--z3rlimit 40"
let young0 (m: M.mheap)
  : Lemma (requires Y.yrepr m FM0.ms0)
          (ensures (match Y.yalloc FM0.ms0 1 0 [i1] with
                    | Some (a, ms') -> a == 0 /\ M.resolve (Y.ycabs ms') 0 == Some 0
                    | None -> False))
  = ms0_room FM0.ms0;
    let Some (a, ms') = Y.yalloc FM0.ms0 1 0 [i1] in
    FE.fresh_block m FM0.ms0 ms' a
#pop-options

/// ---------------------------------------------------------------------------
/// The table: one slot, capacity 1
/// ---------------------------------------------------------------------------

let tv1 (o: nat) : GTot (Seq.seq U64.t) = Seq.create 1 (CM.slot_word (o, 0))

let tbl1 (o: nat) : Lemma (Gl.tbl_e (tv1 o) 1 [(o, 0)] /\ Seq.length (tv1 o) == 1)
  = let t0 = Seq.create 1 0UL in
    Gl.tbl_e_nil t0;
    assert_norm (L.append ([] <: list M.slot) [(o, 0)] == [(o, 0)]);
    assert_norm (L.mem (o, 0) ([] <: list M.slot) == false);
    Gl.tbl_e_snoc t0 0 [] (o, 0);
    Seq.lemma_eq_elim (Seq.upd t0 0 (CM.slot_word (o, 0))) (tv1 o)

/// The first write remembers its slot.
let rem1 (g: heap) (o: nat)
  : Lemma (requires M.is_block (cabs g) o /\ M.tag_of (cabs g) o == 0)
          (ensures BB.remember g [] o 0 y0 == [(o, 0)])
  = assert_norm (L.append ([] <: list M.slot) [(o, 0)] == [(o, 0)]);
    assert_norm (L.mem (o, 0) ([] <: list M.slot) == false);
    assert_norm (M.scannable 0 == true)

/// The integer is not young: the second write remembers nothing.
let not_young (g: heap) (a: hp_addr)
  : Lemma (requires storable_w i1) (ensures GBr.modify_records g a (concv i1) == false)
  = CM.young_concv i1;
    FMi.young_eq (concv i1)

/// ---------------------------------------------------------------------------
/// First-fit
/// ---------------------------------------------------------------------------

/// The hypotheses of `WriteTable.write_g_any`.
let hyps_g (sty: style) (es: list event) (o i: nat) (v: M.value) (tv: Seq.seq U64.t) (n: nat)
    (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos) (cap: nat) : prop =
  CF.good sty es /\ CR.allowed CF.fc sty (CF.xc es) (EWrite (M.Major o) i v) /\
  FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem /\
  MS.mark_cache_ok (CF.hof (CF.xc es)) (FAl.gph (CF.xc es).ph) st ov p /\ Seq.length st <= cap

/// One of the program's events used here keeps the run good and idle.
#push-options "--z3rlimit 40"
let good_step (es: list event) (e: event)
  : Lemma (requires CF.good Incremental es /\ T.Idle? (CF.xc es).ph /\ CR.allowed CF.fc Incremental (CF.xc es) e /\
                    (EAlloc? e \/ ERoots? e \/ (EWrite? e /\ M.Major? (EWrite?.p e))))
          (ensures CF.good Incremental (L.append es [e]) /\ T.Idle? (CF.xc (L.append es [e])).ph)
  = let x = CF.xc es in
    match e with
    | EAlloc sz tag vs ->
      let r = GC.Spec.Allocator.Cursor.alloc_phase (CF.hof x) (CF.sof x).FAl.fp (FAl.gph x.ph) sz (FAl.tg tag) in
      if r.GC.Spec.Allocator.obj_out = 0UL then CF.alloc_none Incremental es sz tag vs
      else CF.alloc_some Incremental es sz tag vs;
      CF.snoc Incremental es e
    | ERoots _ -> CF.snoc Incremental es e
    | EWrite (M.Major o) i v ->
      MS.mark_cache_empty (CF.hof x) (FAl.gph x.ph);
      FWr.write_major Incremental es o i v Seq.empty false MS.no_pos 0
#pop-options

/// The kinds of event the runs' prefixes hold.
let is_simple (e: event) : bool =
  EAlloc? e || ERoots? e || (EWrite? e && M.Major? (EWrite?.p e))

let simple_ff (k: nat)
  : Lemma (requires k < 7) (ensures k < L.length I.es_inc /\ is_simple (ev I.es_inc k))
  = EX.evs ();
    match k with
    | 0 -> () | 1 -> () | 2 -> () | 3 -> () | 4 -> () | 5 -> () | _ -> assert (k == 6)

#push-options "--fuel 1"
let pre0 (_: unit) : Lemma (EX.pre 0 == []) = I.len_inc ()
#pop-options

/// The witness run's prefix is a run of the code's.
let rec good_pre (k: nat)
  : Lemma (requires FS.ff_room /\ k <= 7)
          (ensures CF.good Incremental (EX.pre k) /\ T.Idle? (CF.xc (EX.pre k)).ph)
          (decreases k)
  = if k = 0 then begin
      pre0 ();
      CF.init_cfg Incremental
    end
    else begin
      good_pre (k - 1);
      EX.allowed_pre (k - 1);
      EX.pre_step (k - 1);
      simple_ff (k - 1);
      good_step (EX.pre (k - 1)) (ev I.es_inc (k - 1))
    end

/// After the seven events: A's header, the root, the empty nursery.
#push-options "--z3rlimit 40"
let at7 (_: unit)
  : Lemma (requires FS.ff_room)
          (ensures (let x = CF.xc (EX.pre 7) in
                    two (cabs (CF.hof x)) FS.xA /\ x.w.croots == [M.VPtr (M.Major FS.xA)] /\ x.w.crem == [] /\
                    x.w.cyng == FM0.ms0))
  = EX.xc_pre 7;
    I.h7 ();
    St.holds_def (I.ci 7) I.d7;
    FS.xs ();
    two_heq (FS.mk I.st6) (cabs (CF.hof (CF.xc (EX.pre 7)))) FS.xA
#pop-options

let es8 : list event = L.append (EX.pre 7) [ey]
let es9 : list event = L.append es8 [ew0 FS.xA]

/// The young allocation, allowed.
let ey_ok (es: list event)
  : Lemma (requires CF.good Incremental es)
          (ensures style_ok Incremental (CF.xc es) (EYoungAlloc 1 0 [i1]) /\
                   mutator_ok (CF.xc es) (EYoungAlloc 1 0 [i1]))
  = assert_norm (EYoungAlloc 1 0 [i1] == FE.ey);
    FE.yalloc_ok es

/// The young allocation.
#push-options "--z3rlimit 40"
let at8 (_: unit)
  : Lemma (requires FS.ff_room)
          (ensures CF.good Incremental es8 /\
                   (let x = CF.xc es8 in
                    T.Idle? x.ph /\ FMi.rem_ok x /\ two (cabs (CF.hof x)) FS.xA /\ x.w.croots == rs FS.xA /\
                    x.w.crem == [] /\ M.resolve (Y.ycabs x.w.cyng) 0 == Some 0))
  = let es = EX.pre 7 in
    let x = CF.xc es in
    good_pre 7;
    at7 ();
    ey_ok es;
    FE.views_of Incremental es;
    FMi.rem_nil x;
    ms0_room x.w.cyng;
    Gl.yalloc_g Incremental es 1 0 [i1];
    FE.last_step Incremental es ey;
    young0 (vw x).M.yng
#pop-options

/// The program's write into A, at a configuration as `at8`'s.
#push-options "--z3rlimit 40"
let write_allowed (es: list event) (o i: nat) (v: M.value)
  : Lemma (requires 4 <= ywords /\ CF.good Incremental es /\ i < 2 /\ (v == y0 \/ v == i1) /\
                    (let x = CF.xc es in
                     two (cabs (CF.hof x)) o /\ x.w.croots == rs o /\ M.resolve (Y.ycabs x.w.cyng) 0 == Some 0))
          (ensures CR.allowed CF.fc Incremental (CF.xc es) (EWrite (M.Major o) i v))
  = let x = CF.xc es in
    FE.views_of Incremental es;
    let w = vw x in
    BM.yrepr_heq w.M.yng x.w.cyng;
    CM.resolve_heq w.M.yng (Y.ycabs x.w.cyng) 0;
    two_heq (cabs (CF.hof x)) w.M.maj o;
    world_ok w o;
    words ()
#pop-options

/// A.0 := y, remembered.
#push-options "--z3rlimit 40"
let at9 (_: unit)
  : Lemma (requires FS.ff_room)
          (ensures CF.good Incremental es9 /\
                   (let x = CF.xc es9 in
                    T.Idle? x.ph /\ FMi.rem_ok x /\ two (cabs (CF.hof x)) FS.xA /\ x.w.croots == rs FS.xA /\
                    x.w.crem == [(FS.xA, 0)] /\ M.resolve (Y.ycabs x.w.cyng) 0 == Some 0))
  = at8 ();
    let x = CF.xc es8 in
    write_allowed es8 FS.xA 0 y0;
    MS.mark_cache_empty (CF.hof x) (FAl.gph x.ph);
    FWr.write_major Incremental es8 FS.xA 0 y0 Seq.empty false MS.no_pos 0;
    FE.last_step Incremental es8 (ew0 FS.xA);
    FMi.write_rem Incremental es8 FS.xA 0 y0;
    FMi.write_block Incremental es8 FS.xA 0 y0;
    rem1 (CF.hof x) FS.xA;
    FE.views_of Incremental es9;
    two_heq (mj (CF.xc es9)) (cabs (CF.hof (CF.xc es9))) FS.xA
#pop-options

/// **First-fit: the hypotheses hold on a full table that holds a remembered
/// slot, for a write that remembers nothing**; the conclusion then follows
/// from `write_g_any`.
#push-options "--z3rlimit 40"
let ff_full (_: unit)
  : Lemma (requires FS.ff_room)
          (ensures (let x = CF.xc es9 in
                    let g = CF.hof x in
                    let o = FS.xA in
                    hyps_g Incremental es9 o 1 i1 (tv1 o) 1 Seq.empty false MS.no_pos 0 /\
                    Seq.length (tv1 o) == 1 /\ x.w.crem == [(o, 0)] /\
                    pos (o + 1 + 1) < heap_size /\
                    GBr.modify_records g (hp (o + 1 + 1)) (concv i1) == false /\
                    EX.nontrivial (CF.xc (EX.pre 7)) /\
                    CF.good Incremental (L.append es9 [ew1 o]) /\
                    Gl.tbl_e (tv1 o) 1 (CF.xc (L.append es9 [ew1 o])).w.crem))
  = let o = FS.xA in
    at9 ();
    let x = CF.xc es9 in
    write_allowed es9 o 1 i1;
    tbl1 o;
    MS.mark_cache_empty (CF.hof x) (FAl.gph x.ph);
    EX.nontrivial7 ();
    WT.write_g_any Incremental es9 o 1 i1 (tv1 o) 1 Seq.empty false MS.no_pos 0;
    words ();
    not_young (CF.hof x) (hp (o + 1 + 1))
#pop-options

/// ---------------------------------------------------------------------------
/// Pages
/// ---------------------------------------------------------------------------

/// The hypotheses of `WriteTable.write_tbl_any`.
let hyps_p (sty: style) (es: list event) (o i: nat) (v: M.value) (tv: Seq.seq U64.t) (n: nat) : prop =
  CP.good sty es /\ CR.allowed CP.pc sty (CP.xc es) (EWrite (M.Major o) i v) /\
  CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem

#push-options "--z3rlimit 40"
let pgood_step (es: list event) (e: event)
  : Lemma (requires CP.good Incremental es /\ T.Idle? (CP.xc es).ph /\ CR.allowed CP.pc Incremental (CP.xc es) e /\
                    (EAlloc? e \/ ERoots? e \/ (EWrite? e /\ M.Major? (EWrite?.p e))))
          (ensures CP.good Incremental (L.append es [e]) /\ T.Idle? (CP.xc (L.append es [e])).ph)
  = let x = CP.xc es in
    match e with
    | EAlloc sz tag vs ->
      let (_, _, o) = GC.Spec.Pages.AllocTag.alloc_tag (GC.Spec.Top.PagesAlloc.iph x.ph) (CP.hof x)
                        (CP.sof x).GC.Spec.Top.PagesAlloc.ps sz (GC.Spec.Top.PagesAlloc.tg tag) in
      if o = 0UL then CP.alloc_none Incremental es sz tag vs
      else CP.alloc_some Incremental es sz tag vs;
      CP.snoc Incremental es e
    | ERoots _ -> CP.snoc Incremental es e
    | EWrite (M.Major o) i v ->
      MS.mark_cache_empty (CP.hof x) (Own.pph x.ph);
      PW.write_major Incremental es o i v Seq.empty false MS.no_pos 0
#pop-options

/// The seven events, by kind.
let simple_es (_: unit)
  : Lemma (is_simple PP.e0 /\ is_simple PP.e1 /\ is_simple (PP.e2 ()) /\ is_simple PP.e3 /\
           is_simple (PP.e4 ()) /\ is_simple (PP.e5 ()) /\ is_simple (PP.e6 ())) = ()

let below7 (k: nat)
  : Lemma (requires k < 7)
          (ensures k == 0 \/ k == 1 \/ k == 2 \/ k == 3 \/ k == 4 \/ k == 5 \/ k == 6) = ()

let simple_p (k: nat)
  : Lemma (requires PP.pw_room /\ k < 7)
          (ensures k < L.length (GC.Spec.Top.PWIncB.es_inc ()) /\ is_simple (ev (GC.Spec.Top.PWIncB.es_inc ()) k))
  = PE.evs ();
    simple_es ();
    below7 k;
    let es = GC.Spec.Top.PWIncB.es_inc () in
    if k = 0 then assert (is_simple (ev es 0))
    else if k = 1 then assert (is_simple (ev es 1))
    else if k = 2 then assert (is_simple (ev es 2))
    else if k = 3 then assert (is_simple (ev es 3))
    else if k = 4 then assert (is_simple (ev es 4))
    else if k = 5 then assert (is_simple (ev es 5))
    else begin assert (k == 6); assert (is_simple (ev es 6)) end

#push-options "--fuel 1"
let ppre0 (_: unit) : Lemma (requires PP.pw_room) (ensures PE.pre 0 == []) = PE.evs ()
#pop-options

let rec pgood_pre (k: nat)
  : Lemma (requires PP.pw_room /\ k <= 7)
          (ensures CP.good Incremental (PE.pre k) /\ T.Idle? (CP.xc (PE.pre k)).ph)
          (decreases k)
  = if k = 0 then begin
      ppre0 ();
      CP.init_cfg Incremental
    end
    else begin
      pgood_pre (k - 1);
      PE.allowed_pre (k - 1);
      PE.pre_step (k - 1);
      simple_p (k - 1);
      pgood_step (PE.pre (k - 1)) (ev (GC.Spec.Top.PWIncB.es_inc ()) (k - 1))
    end

/// A's header after the seven events.
let hdr7 (_: unit)
  : Lemma (requires PP.pw_room) (ensures two (cabs (PP.x7 ()).w.cmaj) (PP.xA ()))
  = PH.room_ok ();
    PP.h7c ();
    PP.distinct ();
    PP.db_dd PDe.DI M.White M.White M.White true [PP.vA ()] 4 PDe.ms0 (M.empty_heap ywords) (PP.xA ());
    PDe.blk (PP.x7 ()) (PP.d7c ()) (PP.xA ())

#push-options "--z3rlimit 40"
let pat7 (_: unit)
  : Lemma (requires PP.pw_room)
          (ensures (let x = CP.xc (PE.pre 7) in
                    two (cabs (CP.hof x)) (PP.xA ()) /\ x.w.croots == [M.VPtr (M.Major (PP.xA ()))] /\
                    x.w.crem == [] /\ x.w.cyng == FM0.ms0 /\ x.stopped == false))
  = hdr7 ();
    PE.xc_pre 7;
    PE.at_x ();
    PE.crem_pre 7;
    PE.roots7 ();
    PE.start7 ()
#pop-options

let ps8 (_: unit) : GTot (list event) = L.append (PE.pre 7) [ey]
let ps9 (_: unit) : GTot (list event) = L.append (ps8 ()) [ew0 (PP.xA ())]

let pey_ok (es: list event)
  : Lemma (requires CP.good Incremental es)
          (ensures style_ok Incremental (CP.xc es) (EYoungAlloc 1 0 [i1]) /\
                   mutator_ok (CP.xc es) (EYoungAlloc 1 0 [i1]))
  = assert_norm (EYoungAlloc 1 0 [i1] == PRE.ey);
    PRE.yalloc_ok es

#push-options "--z3rlimit 40"
let pat8 (_: unit)
  : Lemma (requires PP.pw_room)
          (ensures CP.good Incremental (ps8 ()) /\
                   (let x = CP.xc (ps8 ()) in
                    T.Idle? x.ph /\ CM.rem_ok x /\ two (cabs (CP.hof x)) (PP.xA ()) /\ x.w.croots == rs (PP.xA ()) /\
                    x.w.crem == [] /\ M.resolve (Y.ycabs x.w.cyng) 0 == Some 0 /\ x.stopped == false))
  = let es = PE.pre 7 in
    let x = CP.xc es in
    pgood_pre 7;
    pat7 ();
    pey_ok es;
    PRE.views_of Incremental es;
    young0 (vw x).M.yng;
    CP.snoc Incremental es ey;
    CM.rem_nil (CP.xc (ps8 ()))
#pop-options

#push-options "--z3rlimit 40"
let pwrite_allowed (es: list event) (o i: nat) (v: M.value)
  : Lemma (requires 4 <= ywords /\ CP.good Incremental es /\ i < 2 /\ (v == y0 \/ v == i1) /\
                    (let x = CP.xc es in
                     x.stopped == false /\
                     two (cabs (CP.hof x)) o /\ x.w.croots == rs o /\ M.resolve (Y.ycabs x.w.cyng) 0 == Some 0))
          (ensures CR.allowed CP.pc Incremental (CP.xc es) (EWrite (M.Major o) i v))
  = let x = CP.xc es in
    PRE.views_of Incremental es;
    let w = vw x in
    BM.yrepr_heq w.M.yng x.w.cyng;
    CM.resolve_heq w.M.yng (Y.ycabs x.w.cyng) 0;
    two_heq (cabs (CP.hof x)) w.M.maj o;
    world_ok w o;
    words ()
#pop-options

#push-options "--z3rlimit 40"
let pat9 (_: unit)
  : Lemma (requires PP.pw_room)
          (ensures CP.good Incremental (ps9 ()) /\
                   (let x = CP.xc (ps9 ()) in
                    CM.rem_ok x /\ two (cabs (CP.hof x)) (PP.xA ()) /\ x.w.croots == rs (PP.xA ()) /\
                    x.w.crem == [(PP.xA (), 0)] /\ M.resolve (Y.ycabs x.w.cyng) 0 == Some 0 /\ x.stopped == false))
  = pat8 ();
    let es = ps8 () in
    let o = PP.xA () in
    let x = CP.xc es in
    pwrite_allowed es o 0 y0;
    MS.mark_cache_empty (CP.hof x) (Own.pph x.ph);
    PW.write_major Incremental es o 0 y0 Seq.empty false MS.no_pos 0;
    PD.write_rem Incremental es o 0 y0;
    PD.write_block Incremental es o 0 y0;
    rem1 (CP.hof x) o;
    PRE.views_of Incremental (ps9 ());
    two_heq (mj (CP.xc (ps9 ()))) (cabs (CP.hof (CP.xc (ps9 ())))) o
#pop-options

/// **Pages: the same.**
#push-options "--z3rlimit 40"
let pages_full (_: unit)
  : Lemma (requires PP.pw_room)
          (ensures (let x = CP.xc (ps9 ()) in
                    let g = CP.hof x in
                    let o = PP.xA () in
                    hyps_p Incremental (ps9 ()) o 1 i1 (tv1 o) 1 /\
                    Seq.length (tv1 o) == 1 /\ x.w.crem == [(o, 0)] /\
                    pos (o + 1 + 1) < heap_size /\
                    GBr.modify_records g (hp (o + 1 + 1)) (concv i1) == false /\
                    PE.nontrivial (CP.xc (PE.pre 7)) /\
                    Gl.tbl_e (tv1 o) 1 (step CP.pc x (ew1 o)).w.crem))
  = let o = PP.xA () in
    pat9 ();
    let x = CP.xc (ps9 ()) in
    pwrite_allowed (ps9 ()) o 1 i1;
    tbl1 o;
    PE.xc_pre 7;
    PE.at_x ();
    PE.nontrivial_x7 ();
    WT.write_tbl_any Incremental (ps9 ()) o 1 i1 (tv1 o) 1;
    words ();
    not_young (CP.hof x) (hp (o + 1 + 1))
#pop-options
