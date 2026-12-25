/// ---------------------------------------------------------------------------
/// GC.Spec.WriteSlotExample - the model's side of the witness for the
/// barrier given the slot (vacuity rule)
/// ---------------------------------------------------------------------------
///
/// The witness (`GC.Impl.FFRtExample`) calls `FFGen.writegs` on the
/// first-fit incremental witness run (`FFWInc.es_inc`).  Here what each call
/// asks of the model, under `ff_room`; A is the run's block of two scannable
/// fields:
///   - a slot of A as `writegs` wants it (`slot_a`): its address, and A
///     scannable, from A's header in the configuration;
///   - A.1 := an infix pointer into K, the run's sixth event, idle, nothing
///     remembered (`fast5`);
///   - after the first seven events and a young block y, A.0 := y, idle, the
///     slot remembered (`rem8`);
///   - after the first seven events and a cycle's start, A.0 := 1 while
///     marking (`mark7`): A.0 holds B, and B is white, so the barrier has a
///     block to darken.

module GC.Spec.WriteSlotExample

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Fields
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Run
module M = GC.Spec.Top.Heap
module R = GC.Spec.Top.Rep
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module U64 = FStar.UInt64
module BR = GC.Spec.Top.ByteRep
module CF = GC.Spec.Top.CodeFF
module CR = GC.Spec.Top.CodeRun
module FWr = GC.Spec.Top.CodeFFWrite
module EX = GC.Spec.Top.CodeExample
module FE = GC.Spec.Top.FFRtExample
module FS = GC.Spec.Top.FFWState
module FO = GC.Spec.Top.FFWOps
module St = GC.Spec.Top.FFWStep
module SQ = GC.Spec.Top.FFWSeq
module I = GC.Spec.Top.FFWInc
module SS = GC.Spec.Top.FFWStart
module MK = GC.Spec.Top.FFWMark
module OK = GC.Spec.Top.FFWOk
module WTE = GC.Spec.WriteTableExample

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// A slot of A
/// ---------------------------------------------------------------------------

/// What `FFGen.writegs` asks of the block and the slot, at the heap `g`.
let slot_a (g: heap) (i: nat) : prop =
  pos FS.xA + 8 < heap_size /\ scannable g (obj_of FS.xA) /\ pos (FS.xA + 1 + i) < heap_size /\
  U64.v (concv I.vA) == pos FS.xA + 8 /\ U64.v (concv I.vA) + 8 * i == pos (FS.xA + 1 + i)

/// The addresses (no heap).
let addr_a (i: nat)
  : Lemma (requires FS.ff_room /\ i < 2)
          (ensures U64.v (concv I.vA) == pos FS.xA + 8 /\ U64.v (concv I.vA) + 8 * i == pos (FS.xA + 1 + i))
  = base_facts (); FS.xs ()

let slot_of (g: heap) (i: nat)
  : Lemma (requires FS.ff_room /\ WTE.two (cabs g) FS.xA /\ i < 2) (ensures slot_a g i)
  = assert_norm (M.scannable 0 == true);
    assert_norm (M.closure_tag <> 0);
    addr_a i;
    FWr.blk_facts g FS.xA i

/// A in the run's closed form.
let two_mk (st: FS.wst)
  : Lemma (requires FS.ff_room /\ Some? st.FS.ca) (ensures WTE.two (FS.mk st) FS.xA)
  = FS.xs ();
    FO.blk st FS.xA

/// A at a configuration the witness run describes.
let two_at (x: config CF.fc) (d: St.dsc)
  : Lemma (requires FS.ff_room /\ St.holds x d /\ Some? d.St.dst.FS.ca) (ensures WTE.two (cabs (CF.hof x)) FS.xA)
  = two_mk d.St.dst;
    St.holds_def x d;
    WTE.two_heq (FS.mk d.St.dst) (cabs (CF.hof x)) FS.xA

/// ---------------------------------------------------------------------------
/// Idle, nothing remembered
/// ---------------------------------------------------------------------------

/// **The sixth event, A.1 := the infix pointer into K**: allowed, A's slot 1,
/// nothing remembered before it.
let fast5 (_: unit)
  : Lemma (requires FS.ff_room)
          (ensures (let x = CF.xc (EX.pre 5) in
                    CR.allowed CF.fc Incremental x (EWrite (M.Major FS.xA) 1 I.vK2) /\
                    slot_a (CF.hof x) 1 /\ x.w.crem == []))
  = EX.evs ();
    EX.allowed_pre 5;
    EX.crem_pre 5;
    EX.xc_pre 5;
    I.same_prefix 5;
    SQ.h5 ();
    two_at (CF.xc (EX.pre 5)) SQ.d5;
    slot_of (CF.hof (CF.xc (EX.pre 5))) 1

/// ---------------------------------------------------------------------------
/// Idle, the slot remembered
/// ---------------------------------------------------------------------------

/// **A.0 := y**, y the young block just allocated: allowed, y's word young,
/// nothing remembered before it.
let rem8 (_: unit)
  : Lemma (requires FS.ff_room)
          (ensures (let x = CF.xc WTE.es8 in
                    CR.allowed CF.fc Incremental x (EWrite (M.Major FS.xA) 0 WTE.y0) /\
                    slot_a (CF.hof x) 0 /\ x.w.crem == [] /\ is_young_w (concv WTE.y0) == true))
  = WTE.at8 ();
    WTE.write_allowed WTE.es8 FS.xA 0 WTE.y0;
    WTE.words ();
    slot_of (CF.hof (CF.xc WTE.es8)) 0;
    GC.Spec.Top.CodeMinor.young_concv WTE.y0

/// The slot is remembered: the run after the write has it in the set.
let rem9 (_: unit)
  : Lemma (requires FS.ff_room)
          (ensures (CF.xc (L.append WTE.es8 [EWrite (M.Major FS.xA) 0 WTE.y0])).w.crem == [(FS.xA, 0)])
  = WTE.at9 ();
    assert_norm (WTE.ew0 FS.xA == EWrite (M.Major FS.xA) 0 WTE.y0)

/// ---------------------------------------------------------------------------
/// Marking
/// ---------------------------------------------------------------------------

/// The seven events, then a cycle's start (`FFRt.started`).
let mk7 : list event = L.append (L.append (EX.pre 7) [EMinor]) [EStart]

/// A cycle's start from the configuration `d7` describes (as `FFWInc.h8`,
/// which states it of the witness run only).
#push-options "--z3rlimit 40"
let start_d7 (x: config CF.fc)
  : Lemma (requires FS.ff_room /\ St.holds x I.d7) (ensures St.holds (step CF.fc x EStart) I.d8)
  = St.holds_brep x I.d7;
    FS.xs ();
    SS.roots_one ();
    SS.empty_ywords ();
    assert (SS.st_start I.st6);
    SS.start_pre I.st6 I.ym0 [I.vA];
    MK.start_inc I.st6 I.ym0;
    OK.recol_ok I.st6 FS.xA M.Grey;
    FO.recol_A I.st6 M.Grey;
    St.step_start x I.d7 I.st7
#pop-options

/// The run's last two steps are the model's.
let steps7 (_: unit)
  : Lemma (requires FS.ff_room /\ CF.good Incremental mk7)
          (ensures CF.xc mk7 == step CF.fc (step CF.fc (CF.xc (EX.pre 7)) EMinor) EStart)
  = let es = EX.pre 7 in
    let e1 = L.append es [EMinor] in
    WTE.good_pre 7;
    CF.components ();
    CF.allowed_gc Incremental es EMinor;
    CR.snoc CF.fc Incremental msize ywords es EMinor;
    FE.allowed_last Incremental e1 EStart;
    CR.snoc CF.fc Incremental msize ywords e1 EStart

/// Its configuration: the witness run's after its eighth event, for the
/// collection of the empty nursery changes nothing the run describes.
let holds7 (_: unit)
  : Lemma (requires FS.ff_room /\ CF.good Incremental mk7) (ensures St.holds (CF.xc mk7) I.d8)
  = steps7 ();
    EX.xc_pre 7;
    I.h7 ();
    St.step_minor0 (I.ci 7) I.d7;
    start_d7 (step CF.fc (I.ci 7) EMinor)

/// A root block is reachable.
let root_reach (w: M.world) (o: nat)
  : Lemma (requires L.memP (M.VPtr (M.Major o)) w.M.roots /\ M.is_block w.M.maj o) (ensures M.reachable w o)
  = assert (M.resolve w.M.maj o == Some o);
    assert (M.root_ref w o);
    FStar.Classical.exists_intro (fun (_: M.reach w o) -> True) (M.RBase o ())

/// An integer written into a root block of two fields is allowed.
#push-options "--z3rlimit 40"
let int_allowed (es: list event) (o i: nat)
  : Lemma (requires FS.ff_room /\ CF.good Incremental es /\ i < 2 /\
                    (let x = CF.xc es in WTE.two (cabs (CF.hof x)) o /\ L.memP (M.VPtr (M.Major o)) x.w.croots))
          (ensures CR.allowed CF.fc Incremental (CF.xc es) (EWrite (M.Major o) i I.i1))
  = let x = CF.xc es in
    FE.views_of Incremental es;
    let w = vw x in
    WTE.two_heq (cabs (CF.hof x)) w.M.maj o;
    root_reach w o;
    assert_norm (I.i1 == M.VInt 1);
    WTE.words ()
#pop-options

/// **A.0 := 1 while marking**: allowed; A.0 holds B, white, so the barrier
/// darkens it.
#push-options "--z3rlimit 40 --fuel 1"
let mark7 (_: unit)
  : Lemma (requires FS.ff_room /\ CF.good Incremental mk7)
          (ensures (let x = CF.xc mk7 in
                    CR.allowed CF.fc Incremental x (EWrite (M.Major FS.xA) 0 I.i1) /\
                    slot_a (CF.hof x) 0 /\ x.w.crem == [] /\ T.Marking? x.ph /\
                    M.field (cabs (CF.hof x)) FS.xA 0 == I.vB /\
                    M.is_block (cabs (CF.hof x)) FS.xB /\ M.col_of (cabs (CF.hof x)) FS.xB == M.White))
  = holds7 ();
    let x = CF.xc mk7 in
    St.holds_def x I.d8;
    two_at x I.d8;
    slot_of (CF.hof x) 0;
    int_allowed mk7 FS.xA 0;
    FS.xs ();
    FO.blk I.st7 FS.xA;
    FO.blk I.st7 FS.xB;
    assert (M.field (FS.mk I.st7) FS.xA 0 == I.vB);
    assert (M.col_of (FS.mk I.st7) FS.xB == M.White);
    assert (R.heq (FS.mk I.st7) (cabs (CF.hof x)))
#pop-options
