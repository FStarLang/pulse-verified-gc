/// ---------------------------------------------------------------------------
/// GC.Spec.Top.CodePagesExample - the model's side of the pages code-level
/// example
/// ---------------------------------------------------------------------------
///
/// Design doc §18.15 (vacuity rule).  The example (`GC.Impl.CodePagesExample`)
/// runs, through the pages wrappers (`GC.Impl.Pages.TopMark`), the first seven
/// events of the pages incremental witness run (`PWIncB.es_inc`): A, B, C, K
/// allocated and filled, A.0 := B, B.0 := an infix pointer into K, roots [A];
/// then a cycle.  Here what the code needs of the model, under `pw_room`:
///   - `pre k`, the first `k` events, one event longer at each step
///     (`pre_step`), the configuration after them the witness run's
///     (`xc_pre`, `at_x`), and the events by name (`evs`);
///   - each event allowed there (`allowed_pre`), from the witness run being a
///     run (`PWIncB.inc_run`);
///   - the remembered set empty along the way (`crem_pre`), so the wrappers'
///     table never lacks room;
///   - the allocations' addresses, as the code receives them (`addr_pre`);
///   - at the end of the seven (`nontrivial7`): the root A; A, B and K
///     reachable; C in use and unreachable;
///   - what the start wrapper asks there (`start7`, `mr_ok7`).

module GC.Spec.Top.CodePagesExample

open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.ByteFacts
open GC.Spec.Top.PagesAlloc
open GC.Spec.Top.Run
open GC.Spec.Top.PWDesc
open GC.Spec.Top.PWPre
module L = FStar.List.Tot
module U64 = FStar.UInt64
module M = GC.Spec.Top.Heap
module T = GC.Spec.Top.Iface
module AT = GC.Spec.Pages.AllocTag
module RA = GC.Spec.Top.RunApp
module RF = GC.Spec.Top.RunFacts
module CR = GC.Spec.Top.CodeRun
module CP = GC.Spec.Top.CodePages
module PWA = GC.Spec.Top.PWAlloc
module IB = GC.Spec.Top.PWIncB
module IF = GC.Spec.Top.PWIncF
module SF = GC.Spec.Top.PWSeqF
module SQ = GC.Spec.Top.PWSeq
module PH = GC.Spec.Top.PWHyps
module EX = GC.Spec.Top.CodeExample
module Own = GC.Spec.Top.CodePagesOwn
module FW2 = GC.Spec.Top.FFWMinor2
module LV = GC.Spec.Top.PagesLive
module Y = GC.Spec.Top.Young
module PSw = GC.Spec.Top.PagesSweep
module Incr = GC.Spec.Pages.Incr

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// The first `k` events of the witness run.
let pre (k: nat) : GTot (list event) = take k (IB.es_inc ())

/// The events, by name.
let evs (_: unit)
  : Lemma (requires pw_room)
          (ensures 7 < L.length (IB.es_inc ()) /\
                   ev (IB.es_inc ()) 0 == e0 /\ ev (IB.es_inc ()) 1 == e1 /\ ev (IB.es_inc ()) 2 == e2 () /\
                   ev (IB.es_inc ()) 3 == e3 /\ ev (IB.es_inc ()) 4 == e4 () /\ ev (IB.es_inc ()) 5 == e5 () /\
                   ev (IB.es_inc ()) 6 == e6 ())
  = IF.shape ();
    IF.pre_idx ();
    IF.ev21 0; IF.ev21 1; IF.ev21 2; IF.ev21 3; IF.ev21 4; IF.ev21 5; IF.ev21 6; IF.ev21 7

/// One event longer.
let pre_step (k: nat)
  : Lemma (requires pw_room /\ k < 7)
          (ensures k < L.length (IB.es_inc ()) /\ pre (k + 1) == L.append (pre k) [ev (IB.es_inc ()) k])
  = evs ();
    EX.take_snoc k (IB.es_inc ())

/// The configuration after them: the witness run's.
let xc_pre (k: nat)
  : Lemma (requires pw_room /\ k <= 7) (ensures CP.xc (pre k) == IF.atn k)
  = evs ();
    RA.take_len k (IB.es_inc ());
    L.append_l_nil (take k (IB.es_inc ()));
    RA.at_pre CP.pc msize ywords (IB.es_inc ()) k [] k

/// ... which is the sequence of configurations of the witness's first seven
/// events.
let at_x (_: unit)
  : Lemma (requires pw_room)
          (ensures IF.atn 0 == x0 () /\ IF.atn 1 == x1 () /\ IF.atn 2 == x2 () /\ IF.atn 3 == x3 () /\
                   IF.atn 4 == x4 () /\ IF.atn 5 == x5 () /\ IF.atn 6 == x6 () /\ IF.atn 7 == x7 ())
  = let es = IB.es_inc () in
    evs ();
    RF.at_zero CP.pc msize ywords es;
    RF.at_succ CP.pc msize ywords es 0;
    RF.at_succ CP.pc msize ywords es 1;
    RF.at_succ CP.pc msize ywords es 2;
    RF.at_succ CP.pc msize ywords es 3;
    RF.at_succ CP.pc msize ywords es 4;
    RF.at_succ CP.pc msize ywords es 5;
    RF.at_succ CP.pc msize ywords es 6

/// **Each event is allowed where the code performs it.**
let allowed_pre (k: nat)
  : Lemma (requires pw_room /\ k < 7)
          (ensures k < L.length (IB.es_inc ()) /\ CR.allowed CP.pc Incremental (CP.xc (pre k)) (ev (IB.es_inc ()) k))
  = evs ();
    PH.room_ok ();
    IB.inc_run ();
    xc_pre k

[@@"opaque_to_smt"]
let cx (x: config CP.pc) : prop = x.w.crem == [] /\ x.stopped == false

/// The remembered set empty and the run not stopped, at a configuration
/// with a description.
let ok_of (x: config CP.pc) (d: dsc)
  : Lemma (requires holds x d) (ensures cx x)
  = holds_def x d;
    reveal_opaque (`%cx) (cx x)

/// ... at each of the witness's first eight configurations.
#push-options "--z3rlimit 40"
let crem_x (_: unit)
  : Lemma (requires pw_room)
          (ensures cx (x0 ()) /\ cx (x1 ()) /\ cx (x2 ()) /\ cx (x3 ()) /\ cx (x4 ()) /\
                   cx (x5 ()) /\ cx (x6 ()) /\ cx (x7 ()))
  = PH.room_ok ();
    init_holds (); ok_of (x0 ()) d0;
    h1 (); ok_of (x1 ()) (d1 ());
    h2 (); ok_of (x2 ()) (d2 ());
    h3 (); ok_of (x3 ()) (d3 ());
    h4 (); ok_of (x4 ()) (d4 ());
    h5 (); ok_of (x5 ()) (d5 ());
    h6 (); ok_of (x6 ()) (d6 ());
    h7 (); ok_of (x7 ()) (d7 ())
#pop-options

/// One of eight, by its index.
let pick (f: nat -> GTot (config CP.pc)) (p: config CP.pc -> prop) (k: nat)
  : Lemma (requires k <= 7 /\ p (f 0) /\ p (f 1) /\ p (f 2) /\ p (f 3) /\ p (f 4) /\ p (f 5) /\ p (f 6) /\ p (f 7))
          (ensures p (f k))
  = ()

/// **The remembered set stays empty**, and the run does not stop, over the
/// first seven events.
let crem_pre (k: nat)
  : Lemma (requires pw_room /\ k <= 7)
          (ensures (CP.xc (pre k)).w.crem == [] /\ (CP.xc (pre k)).stopped == false)
  = xc_pre k;
    at_x ();
    crem_x ();
    pick IF.atn cx k;
    reveal_opaque (`%cx) (cx (IF.atn k))

/// ---------------------------------------------------------------------------
/// The allocations' addresses
/// ---------------------------------------------------------------------------

/// A successful allocation's word is not 0, and the model's address is its
/// `maddr`.
let addr_res (sty: style) (es: list event) (sz: M.size_t) (tag: M.tag_t) (vs: list M.value)
  : Lemma (requires CP.good sty es /\ GC.Spec.Top.Transp.alloc_succeeds (CP.xc es) (EAlloc sz tag vs))
          (ensures (let x = CP.xc es in
                    let (_, _, o) = AT.alloc_tag (iph x.ph) (CP.hof x) (CP.sof x).ps sz (tg tag) in
                    o =!= 0UL /\ PWA.aaddr x sz tag == maddr o))
  = let x = CP.xc es in
    CP.palloc_eq x sz tag;
    PWA.a_parts x sz tag

/// A first-field address `o` of a model block is 8-aligned and is the
/// word of the pointer to that block.
let word_of_addr (o: U64.t)
  : Lemma (requires o =!= 0UL /\ pos (maddr o) + 8 == U64.v o)
          (ensures U64.v o % 8 == 0 /\ concv (M.VPtr (M.Major (maddr o))) == o)
  = base_facts ();
    pos_aligned (maddr o);
    FStar.Math.Lemmas.lemma_mod_plus (pos (maddr o)) 1 8;
    U64.v_inj (concv (M.VPtr (M.Major (maddr o)))) o

/// The page allocator's answer at a configuration of the witness run, as
/// the code's allocation wrapper returns it: the new block's first-field
/// address, the word of the model's pointer to it.
#push-options "--z3rlimit 40"
let addr_of (sty: style) (es: list event) (sz: M.size_t) (tag: M.tag_t) (vs: list M.value)
  : Lemma (requires CP.good sty es /\ tag <> M.infix_tag /\ GC.Spec.Top.Transp.alloc_succeeds (CP.xc es) (EAlloc sz tag vs))
          (ensures (let x = CP.xc es in
                    let (_, _, o) = AT.alloc_tag (iph x.ph) (CP.hof x) (CP.sof x).ps sz (tg tag) in
                    o =!= 0UL /\ concv (M.VPtr (M.Major (PWA.aaddr x sz tag))) == o /\
                    U64.v o + 8 * sz <= GC.Spec.Base.heap_size /\ U64.v o % 8 == 0))
  = let x = CP.xc es in
    let (_, _, o) = AT.alloc_tag (iph x.ph) (CP.hof x) (CP.sof x).ps sz (tg tag) in
    addr_res sty es sz tag vs;
    CP.alloc_some sty es sz tag vs;
    word_of_addr o
#pop-options

/// **The witness's allocations succeed** (`PWIncB.inc_run`: no failure).
let succeeds_pre (k: nat)
  : Lemma (requires pw_room /\ k < 7)
          (ensures k < L.length (IB.es_inc ()) /\
                   GC.Spec.Top.Transp.alloc_succeeds (CP.xc (pre k)) (ev (IB.es_inc ()) k))
  = evs ();
    PH.room_ok ();
    IB.inc_run ();
    xc_pre k

/// A major pointer's word, when not 0, is its block's first-field address.
let ptr_word (a: nat) (o: U64.t)
  : Lemma (requires o == concv (M.VPtr (M.Major a)) /\ o =!= 0UL) (ensures U64.v o == pos a + 8)
  = base_facts ()

/// The word of the infix pointer into K, from K's first-field address.
#push-options "--z3rlimit 40"
let k2_word (o: U64.t)
  : Lemma (requires o == concv (vK ()) /\ U64.v o + 24 <= GC.Spec.Base.heap_size)
          (ensures U64.v o + 16 < pow2 64 /\ concv (vK2 ()) == U64.add o 16UL)
  = base_facts ();
    U64.v_inj (concv (vK2 ())) (U64.add o 16UL)
#pop-options

/// ---------------------------------------------------------------------------
/// After the seven events
/// ---------------------------------------------------------------------------

/// **Not vacuous**: the root A; A, B and K reachable; C in use and
/// unreachable.
let nontrivial (x: config CP.pc) : prop =
  let w = vw x in
  L.memP (vA ()) w.M.roots /\ M.reachable w (xA ()) /\ M.reachable w (xB ()) /\ M.reachable w (xK ()) /\
  iu x (xC ()) == true /\ ~(M.reachable w (xC ()))

#push-options "--fuel 1"
let mem1 (v: M.value) (l: list M.value) : Lemma (requires l == [v]) (ensures L.memP v l) = ()
#pop-options

let nt_intro (x: config CP.pc)
  : Lemma (requires L.memP (vA ()) (vw x).M.roots /\
                    M.reachable (vw x) (xA ()) /\ M.reachable (vw x) (xB ()) /\ M.reachable (vw x) (xK ()) /\
                    iu x (xC ()) == true /\ ~(M.reachable (vw x) (xC ())))
          (ensures nontrivial x)
  = ()

/// At the witness's seventh configuration.
#push-options "--z3rlimit 40"
let nontrivial_x7 (_: unit)
  : Lemma (requires pw_room) (ensures nontrivial (x7 ()))
  = PH.room_ok ();
    SF.seq_start ();
    h7c ();
    let x = x7 () in
    views_wd x (d7c ());
    holds_def x (d7c ());
    assert ((vw x).M.roots == [vA ()]);
    GC.Spec.Top.RunFacts.reachable_wheq (vw x) (SF.w7 ()) (xA ());
    GC.Spec.Top.RunFacts.reachable_wheq (vw x) (SF.w7 ()) (xB ());
    GC.Spec.Top.RunFacts.reachable_wheq (vw x) (SF.w7 ()) (xK ());
    GC.Spec.Top.RunFacts.reachable_wheq (vw x) (SF.w7 ()) (xC ());
    mem1 (vA ()) (vw x).M.roots;
    nt_intro x
#pop-options

let nontrivial7 (_: unit)
  : Lemma (requires pw_room) (ensures nontrivial (CP.xc (pre 7)))
  = nontrivial_x7 ();
    xc_pre 7;
    at_x ()

/// One root, one word.
#push-options "--fuel 2 --ifuel 2"
let mr_one (a: nat) (w: U64.t) (rs: list M.value) (u: U64.t)
  : Lemma (requires rs == [M.VPtr (M.Major a)] /\ w == concv (M.VPtr (M.Major a)))
          (ensures FStar.Seq.mem u (FStar.Seq.create 1 w) <==>
                   (exists (b: nat). L.memP (M.VPtr (M.Major b)) rs /\ u == concv (M.VPtr (M.Major b))))
  = FStar.Seq.lemma_eq_elim (FStar.Seq.create 1 w) (FStar.Seq.cons w FStar.Seq.empty);
    FStar.Seq.Properties.mem_cons w (FStar.Seq.empty #U64.t)
#pop-options

/// The roots after the seven events: [A].
let roots7 (_: unit)
  : Lemma (requires pw_room) (ensures (CP.xc (pre 7)).w.croots == [vA ()])
  = xc_pre 7;
    at_x ();
    PH.room_ok ();
    h7 ();
    holds_def (x7 ()) (d7 ())

/// The caller's major roots: A's word.
let mr_ok7 (w: U64.t)
  : Lemma (requires pw_room /\ w == concv (vA ()))
          (ensures Own.mr_ok (pre 7) (FStar.Seq.create 1 w))
  = roots7 ();
    FStar.Classical.forall_intro (FStar.Classical.move_requires (mr_one (xA ()) w (CP.xc (pre 7)).w.croots))

/// **What the start wrapper asks after the seven events**: idle; the
/// nursery empty and no young root.  The nursery is empty, so the
/// collection does not fail (`CodePagesOwn.own_empty`).
#push-options "--z3rlimit 40"
let start7 (_: unit)
  : Lemma (requires pw_room)
          (ensures (let x = CP.xc (pre 7) in
                    T.Idle? x.ph /\ x.w.cyng == GC.Spec.Top.FFWMinor0.ms0 /\
                    LV.yroots (Y.ycabs x.w.cyng) x.w.croots == FStar.Seq.empty))
  = xc_pre 7;
    at_x ();
    PH.room_ok ();
    h7 ();
    holds_def (x7 ()) (d7 ());
    let x = x7 () in
    SQ.nyA ();
    FW2.no_young_roots (Y.ycabs x.w.cyng) x.w.croots;
    FStar.Seq.lemma_eq_elim (LV.yroots (Y.ycabs x.w.cyng) x.w.croots) FStar.Seq.empty
#pop-options

/// ---------------------------------------------------------------------------
/// The sweep ends
/// ---------------------------------------------------------------------------

/// The next unit from the cursor is not before it.
#push-options "--fuel 1"
let rec nextu_ge (pm: GC.Spec.Pages.Map.page_map) (c: nat)
  : Lemma (requires c <= GC.Spec.Pages.Layout.n_pages) (ensures PSw.nextu pm c >= c)
          (decreases (GC.Spec.Pages.Layout.n_pages - c))
  = if c >= GC.Spec.Pages.Layout.n_pages then ()
    else if Incr.sweeps pm c then ()
    else nextu_ge pm (c + 1)
#pop-options

/// The last event of a run was allowed where it ran.
#push-options "--fuel 1"
let allowed_last (sty: style) (es: list event) (e: event)
  : Lemma (requires CP.good sty (L.append es [e])) (ensures CR.allowed CP.pc sty (CP.xc es) e)
  = let n = L.length es in
    let es' = L.append es [e] in
    L.append_length es [e];
    RA.take_app_le n es [e];
    CR.take_all es;
    L.append_l_nil es;
    RA.at_pre CP.pc msize ywords es' n [] n;
    RA.index_app_ge es [e] 0
#pop-options

/// The sweep's cursor.
let scur (x: config CP.pc) : GTot nat = match x.ph with T.Sweeping p -> p.cur | _ -> 0

/// **A sweep step moves the cursor past the unit it sweeps; the end makes
/// the run idle.**
#push-options "--z3rlimit 40"
let sweep_moves (sty: style) (es: list event) (more: bool)
  : Lemma (requires CP.good sty es /\ T.Sweeping? (CP.xc es).ph /\
                    CP.good sty (L.append es [if more then ESweep else EEnd]) /\
                    CP.xc (L.append es [if more then ESweep else EEnd]) == step CP.pc (CP.xc es) (if more then ESweep else EEnd))
          (ensures (let x' = CP.xc (L.append es [if more then ESweep else EEnd]) in
                    (more ==> T.Sweeping? x'.ph /\ scur x' > scur (CP.xc es)) /\
                    (not more ==> T.Idle? x'.ph) /\
                    (scur (CP.xc es) >= GC.Spec.Pages.Layout.n_pages ==> more == false)))
  = let x = CP.xc es in
    if more then begin
      let p = T.Sweeping?._0 x.ph in
      let pm = (CP.sof x).ps.pm in
      allowed_last sty es ESweep;
      CP.done_iff sty es;
      if p.cur >= GC.Spec.Pages.Layout.n_pages then CP.nextu_end pm p.cur
      else begin
        nextu_ge pm p.cur;
        CP.sweep_cfg x
      end
    end
#pop-options
