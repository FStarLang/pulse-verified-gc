/// ---------------------------------------------------------------------------
/// GC.Spec.WriteSlotPagesExample - the model's side of the witness for the
/// pages barrier given the slot (vacuity rule)
/// ---------------------------------------------------------------------------
///
/// As `GC.Spec.WriteSlotExample` for first-fit.  The witness
/// (`GC.Impl.Pages.TopRtExample`) calls `TopMark.write3s` on the pages
/// incremental witness run (`PWIncB.es_inc`).  Here what each call asks of
/// the model, under `pw_room`; A is the run's block of two scannable fields,
/// B the one of one field:
///   - a slot as `write3s` wants it (`slot_at`): its address, and its block
///     scannable, from the block's header in the configuration;
///   - B.0 := an infix pointer into K, the run's sixth event, idle, nothing
///     remembered (`fast5`);
///   - after the first seven events and a young block y, A.0 := y, idle, the
///     slot remembered (`rem8`, `rem9`);
///   - after the first seven events and a cycle's start, A.0 := 1 while
///     marking (`mark7`): A.0 holds B, and B is white, so the barrier has a
///     block to darken.

module GC.Spec.WriteSlotPagesExample

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Fields
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Run
open GC.Spec.Top.PWDesc
open GC.Spec.Top.PWPre
module M = GC.Spec.Top.Heap
module R = GC.Spec.Top.Rep
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module U64 = FStar.UInt64
module CP = GC.Spec.Top.CodePages
module CR = GC.Spec.Top.CodeRun
module FWr = GC.Spec.Top.CodeFFWrite
module PE = GC.Spec.Top.CodePagesExample
module PRE = GC.Spec.Top.PagesRtExample
module PH = GC.Spec.Top.PWHyps
module PWK = GC.Spec.Top.PWMark
module PWC = GC.Spec.Top.PWCyc
module PWMu = GC.Spec.Top.PWMut
module TMk = GC.Spec.Top.ToyMark
module WTE = GC.Spec.WriteTableExample

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// A slot
/// ---------------------------------------------------------------------------

/// What `TopMark.write3s` asks of the block and the slot, at the heap `g`.
let slot_at (g: heap) (o i: nat) : prop =
  pos o + 8 < heap_size /\ scannable g (obj_of o) /\ pos (o + 1 + i) < heap_size /\
  pos (o + 1 + i) == pos o + 8 + 8 * i /\ pos (o + 1 + i) % 8 == 0

let slot_of (g: heap) (o i: nat)
  : Lemma (requires M.is_block (cabs g) o /\ i < M.wz_of (cabs g) o /\ M.tag_of (cabs g) o == 0)
          (ensures slot_at g o i)
  = assert_norm (M.scannable 0 == true);
    assert_norm (M.closure_tag <> 0);
    FWr.blk_facts g o i;
    base_facts ();
    pos_aligned (o + 1 + i)

/// ---------------------------------------------------------------------------
/// Idle, nothing remembered
/// ---------------------------------------------------------------------------

/// A write into `o` while idle leaves the other blocks' descriptions.
let other_blk (x: config CP.pc) (d: dsc) (o i: nat) (v: M.value) (y: nat)
  : Lemma (requires T.Idle? x.ph /\ y <> o) (ensures (PWMu.dwrite x d o i v).db y == d.db y)
  = assert (PWMu.dt x o i == None)

/// B after the fifth event: one field, tag 0.
#push-options "--z3rlimit 40"
let b5 (_: unit)
  : Lemma (requires pw_room)
          (ensures (let m = cabs (CP.hof (x5 ())) in
                    M.is_block m (xB ()) /\ M.wz_of m (xB ()) == 1 /\ M.tag_of m (xB ()) == 0))
  = PH.room_ok ();
    h5 (); h4 ();
    distinct ();
    db4 (xB ());
    holds_elim (x4 ()) (d4 ());
    other_blk (x4 ()) (d4 ()) (xA ()) 0 (vB ()) (xB ());
    blk (x5 ()) (d5 ()) (xB ())
#pop-options

/// **The sixth event, B.0 := the infix pointer into K**: allowed, B's slot 0,
/// nothing remembered before it.
let fast5 (_: unit)
  : Lemma (requires pw_room)
          (ensures (let x = CP.xc (PE.pre 5) in
                    CR.allowed CP.pc Incremental x (EWrite (M.Major (xB ())) 0 (vK2 ())) /\
                    slot_at (CP.hof x) (xB ()) 0 /\ x.w.crem == []))
  = PE.evs ();
    PE.allowed_pre 5;
    PE.crem_pre 5;
    PE.xc_pre 5;
    PE.at_x ();
    b5 ();
    slot_of (CP.hof (CP.xc (PE.pre 5))) (xB ()) 0

/// ---------------------------------------------------------------------------
/// Idle, the slot remembered
/// ---------------------------------------------------------------------------

/// **A.0 := y**, y the young block just allocated: allowed, y's word young,
/// nothing remembered before it.
let rem8 (_: unit)
  : Lemma (requires pw_room)
          (ensures (let x = CP.xc (WTE.ps8 ()) in
                    CR.allowed CP.pc Incremental x (EWrite (M.Major (xA ())) 0 WTE.y0) /\
                    slot_at (CP.hof x) (xA ()) 0 /\ x.w.crem == [] /\ is_young_w (concv WTE.y0) == true))
  = WTE.pat8 ();
    WTE.pwrite_allowed (WTE.ps8 ()) (xA ()) 0 WTE.y0;
    WTE.words ();
    slot_of (CP.hof (CP.xc (WTE.ps8 ()))) (xA ()) 0;
    GC.Spec.Top.CodeMinor.young_concv WTE.y0

/// The slot is remembered: the run after the write (`WTE.ps9`) has it in
/// the set.
let rem9 (_: unit)
  : Lemma (requires pw_room) (ensures (CP.xc (WTE.ps9 ())).w.crem == [(xA (), 0)])
  = WTE.pat9 ()

/// ---------------------------------------------------------------------------
/// Marking
/// ---------------------------------------------------------------------------

/// The seven events, then a cycle's start (`TopMark.start3`).
let mk7 () : GTot (list event) = L.append (L.append (PE.pre 7) [EMinor]) [EStart]

/// The descriptions: after the collection of the empty nursery, then after
/// the start, A grey and B white.
let d7m () : GTot dsc = PWC.ddv DI M.White M.White M.White true [vA ()] 6
let d8m () : GTot dsc = PWC.ddv DM M.Grey M.White M.White true [vA ()] 6

let x7m () : GTot (config CP.pc) = step CP.pc (x7 ()) EMinor

/// The collection of the empty nursery changes nothing described.
let h7m (_: unit)
  : Lemma (requires pw_room /\ cok) (ensures holds (x7m ()) (d7m ()))
  = h7c ();
    l1 (vA ());
    PWC.minor_empty Incremental (x7 ()) DI M.White M.White M.White true [vA ()] 4

/// A, B and K are in use there.
let use7m (_: unit)
  : Lemma (requires pw_room /\ cok)
          (ensures iu (x7m ()) (xA ()) == true /\ iu (x7m ()) (xB ()) == true /\ iu (x7m ()) (xK ()) == true)
  = h7m ();
    db_dd DI M.White M.White M.White true [vA ()] 6 ms0 (M.empty_heap ywords) (xA ());
    db_dd DI M.White M.White M.White true [vA ()] 6 ms0 (M.empty_heap ywords) (xB ());
    db_dd DI M.White M.White M.White true [vA ()] 6 ms0 (M.empty_heap ywords) (xK ());
    blk (x7m ()) (d7m ()) (xA ());
    blk (x7m ()) (d7m ()) (xB ());
    blk (x7m ()) (d7m ()) (xK ())

/// A is the only outside reference.
let out7m (o: nat)
  : Lemma (requires pw_room /\ cok) (ensures M.outside_ref (wd (x7m ()) (d7m ())) o <==> o == xA ())
  = h7m ();
    use7m ();
    PWC.outside_A (x7m ()) (d7m ()) o

/// The reachable blocks are among A, B and K.
let reach7m (_: unit)
  : Lemma (requires pw_room /\ cok)
          (ensures forall (o: nat). M.reachable (wd (x7m ()) (d7m ())) o ==> reach7_set o)
  = h7m ();
    FStar.Classical.forall_intro (FStar.Classical.move_requires out7m);
    reach_dd (x7m ()) DI M.White M.White M.White true [vA ()] 6 ms0 (M.empty_heap ywords)

let spre_intro (x: config CP.pc) (d: dsc)
  : Lemma (requires cok /\ holds x d /\ d.dk == DI /\
                    (forall (y: nat). Some? (d.db y) ==> (Some?.v (d.db y)).bc == M.White) /\
                    (forall (o: nat). M.outside_ref (wd x d) o ==> reach7_set o) /\
                    (forall (o: nat). M.reachable (wd x d) o ==> reach7_set o) /\
                    iu x (xA ()) == true /\ iu x (xB ()) == true /\ iu x (xK ()) == true)
          (ensures PWK.spre x d)
  = ()

/// The mark may start there (as `PWCyc.start7`, which states it at `x7`).
let spre7m (_: unit)
  : Lemma (requires pw_room /\ cok) (ensures PWK.spre (x7m ()) (d7m ()))
  = h7m ();
    use7m ();
    reach7m ();
    FStar.Classical.forall_intro (FStar.Classical.move_requires out7m);
    FStar.Classical.forall_intro (PWC.white_dd true [vA ()] 6);
    spre_intro (x7m ()) (d7m ())

/// The start's description, at one block.
let start_at (x: config CP.pc) (y: nat)
  : Lemma (requires pw_room /\ cok /\ (M.outside_ref (wd x (d7m ())) y <==> y == xA ()))
          (ensures (d8m ()).db y == (PWK.dstart x (d7m ())).db y)
  = distinct ();
    TMk.outside_b_iff (wd x (d7m ())) y

/// **After the start**: A grey, B and K white.
let h8m (_: unit)
  : Lemma (requires pw_room /\ cok) (ensures holds (step CP.pc (x7m ()) EStart) (d8m ()))
  = spre7m ();
    PWK.step_start (x7m ()) (d7m ());
    let pt (y: nat) : Lemma ((d8m ()).db y == (PWK.dstart (x7m ()) (d7m ())).db y)
      = out7m y;
        start_at (x7m ()) y in
    FStar.Classical.forall_intro pt;
    holds_ext (step CP.pc (x7m ()) EStart) (PWK.dstart (x7m ()) (d7m ())) (d8m ())

/// The run's last two steps are the model's.
let steps7 (_: unit)
  : Lemma (requires pw_room /\ CP.good Incremental (mk7 ()))
          (ensures CP.xc (mk7 ()) == step CP.pc (x7m ()) EStart)
  = let es = PE.pre 7 in
    PH.room_ok ();
    h7c ();
    l1 (vA ());
    PE.xc_pre 7;
    PE.at_x ();
    WTE.pgood_pre 7;
    PWC.minor_empty Incremental (x7 ()) DI M.White M.White M.White true [vA ()] 4;
    CP.allowed_gc Incremental es EMinor;
    GC.Spec.Top.CodeMinor.minor_cfg (CP.xc es);
    CP.snoc Incremental es EMinor;
    PRE.last_step Incremental (L.append es [EMinor]) EStart

/// An integer written into a root block of two fields is allowed.
#push-options "--z3rlimit 40"
let int_allowed (es: list event) (o i: nat)
  : Lemma (requires pw_room /\ CP.good Incremental es /\ i < 2 /\
                    (let x = CP.xc es in
                     x.stopped == false /\ WTE.two (cabs (CP.hof x)) o /\ L.memP (M.VPtr (M.Major o)) x.w.croots))
          (ensures CR.allowed CP.pc Incremental (CP.xc es) (EWrite (M.Major o) i i1))
  = let x = CP.xc es in
    PRE.views_of Incremental es;
    let w = vw x in
    WTE.two_heq (cabs (CP.hof x)) w.M.maj o;
    GC.Spec.WriteSlotExample.root_reach w o;
    WTE.words ()
#pop-options

/// **A.0 := 1 while marking**: allowed; A.0 holds B, white, so the barrier
/// darkens it.
#push-options "--z3rlimit 40"
let mark7 (_: unit)
  : Lemma (requires pw_room /\ CP.good Incremental (mk7 ()))
          (ensures (let x = CP.xc (mk7 ()) in
                    CR.allowed CP.pc Incremental x (EWrite (M.Major (xA ())) 0 i1) /\
                    slot_at (CP.hof x) (xA ()) 0 /\ x.w.crem == [] /\ T.Marking? x.ph /\
                    M.field (cabs (CP.hof x)) (xA ()) 0 == vB () /\
                    M.is_block (cabs (CP.hof x)) (xB ()) /\ M.col_of (cabs (CP.hof x)) (xB ()) == M.White))
  = PH.room_ok ();
    steps7 ();
    h8m ();
    let x = CP.xc (mk7 ()) in
    let d = d8m () in
    distinct ();
    holds_elim x d;
    db_dd DM M.Grey M.White M.White true [vA ()] 6 ms0 (M.empty_heap ywords) (xA ());
    db_dd DM M.Grey M.White M.White true [vA ()] 6 ms0 (M.empty_heap ywords) (xB ());
    blk x d (xA ()); blk x d (xB ());
    l2 (vB ()) i1;
    mem_hd (vA ()) [];
    slot_of (CP.hof x) (xA ()) 0;
    int_allowed (mk7 ()) (xA ()) 0
#pop-options
