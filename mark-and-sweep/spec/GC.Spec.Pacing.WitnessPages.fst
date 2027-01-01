/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.WitnessPages - Theorem 1 is not vacuous for the pages
/// collector: a run that satisfies every hypothesis of `steady_bound_local`
/// ---------------------------------------------------------------------------
///
/// The collector is `PagesComps.pc`, on `n_pages` pages with a nursery of
/// `ywords`, both abstract; the only hypothesis is `PWPre.pw_room`
/// (12 <= n_pages, 4 <= ywords), as for the witness runs of GC.Spec.Top.
/// Where a block goes is the allocator's answer, and how many steps a sweep
/// takes is the heap's, so the run `es ()` has two sweeps of k1 and k2 steps.
/// o = 120 (OCaml's default), lv = 9, d = 2; words with headers:
///
///   0-7   A (3 words), B (2, B.0 = an infix pointer into K), C (2, C.0 = B),
///         K (4, a closure), as `PWPre`; roots A, B
///   8..   cycle 1: 11 words in use, 9 live (A, B, K), frees C
///         G (2 words, G.0 = B) allocated; roots A, B
///         cycle 2: 11 words in use, 9 live, frees G
///         a young block, and the minor collection that promotes it: 11
///
/// K is reachable only through B.  G may take C's address or another, so a
/// cycle's description names its garbage block by address (`dg`); A, B, K
/// and the marking steps are those of GC.Spec.Top.PWIncA (`dx`).

module GC.Spec.Pacing.WitnessPages

open GC.Spec.Pages.Layout
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.ByteRep
open GC.Spec.Top.PagesAlloc
open GC.Spec.Top.Run
open GC.Spec.Top.PWDesc
open GC.Spec.Top.PWRun
open GC.Spec.Top.PWPre
open GC.Spec.Top.PWIncA
module M = GC.Spec.Top.Heap
module L = FStar.List.Tot
module C = FStar.Classical
module TM = GC.Spec.Top.ToyMark
module RA = GC.Spec.Top.RunApp
module PWK = GC.Spec.Top.PWMark
module PWM = GC.Spec.Top.PWMinor
module PWMu = GC.Spec.Top.PWMut
module PWS = GC.Spec.Top.PWSweep
module PWF = GC.Spec.Top.PWFold
module PWA = GC.Spec.Top.PWAlloc
module PWI = GC.Spec.Top.PWInc
module PWL = GC.Spec.Top.PWList
module W = GC.Spec.Pacing.Words
module S = GC.Spec.Pacing.Steady
module A = GC.Spec.Pacing.Arith
module W2 = GC.Spec.Pacing.WitnessTwo

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

let sq = Sequential
let ye : M.mheap = M.empty_heap ywords
let rAB () : GTot (list M.value) = [vA (); vB ()]

/// ---------------------------------------------------------------------------
/// A, B, K, and one garbage block at `g`
/// ---------------------------------------------------------------------------

/// The garbage block, still labelled live: labels matter only from the
/// hand-over on.
let exg (g: option nat) : GTot exb = fun (y: nat) -> if g = Some y then Some (blkC (vB ())) else None

let dg (dk: phk) (cA cB cK: M.colour) (g: option nat) (j: nat) : GTot dsc =
  dx dk cA cB cK (g = Some (xC ())) i1 (exg g) (rAB ()) j ms0 ye

/// The garbage block labelled garbage.
let dgd (dk: phk) (g: option nat) (j: nat) : GTot dsc =
  { dg dk M.Black M.Black M.Black g j with
    db = (fun (y: nat) -> if y = xK () then Some ({ bK with bc = M.Black })
                          else if y = xB () then Some ({ blkB (vK2 ()) with bc = M.Black })
                          else if y = xA () then Some ({ blkA i1 with bc = M.Black })
                          else if g = Some y then Some ({ blkC (vB ()) with blv = false }) else None) }

/// Not one of A, B, K.
let off (g: option nat) : prop = g <> Some (xA ()) /\ g <> Some (xB ()) /\ g <> Some (xK ())

let exg_ok (g: option nat) : Lemma (ex_ok (exg g)) = ()

let unl (b: option bd) : option bd = match b with Some b -> Some ({ b with blv = true }) | None -> None

/// Outside the sweep the labels do not matter.
let reblv (x: config pc) (d d': dsc)
  : Lemma (requires holds x d /\ d.dk =!= DS /\ d'.dk == d.dk /\ d'.dys == d.dys /\ d'.dym == d.dym /\ d'.drt == d.drt /\
                    d'.dj == d.dj /\ (forall (y: nat). unl (d'.db y) == unl (d.db y)))
          (ensures holds x d')
  = holds_elim x d;
    let bl (y: nat) : Lemma (Some? (d'.db y) ==> bk x d' y (Some?.v (d'.db y)))
      = assert (unl (d'.db y) == unl (d.db y)); if Some? (d.db y) then holds_blk x d y in
    C.forall_intro bl;
    let des (y: nat) : Lemma (iu x y == true ==> Some? (d'.db y))
      = assert (unl (d'.db y) == unl (d.db y)); if iu x y then holds_iu x d y in
    C.forall_intro des;
    holds_intro x d'

/// ---------------------------------------------------------------------------
/// The cycle's start
/// ---------------------------------------------------------------------------

let outside_AB (x: config pc) (d: dsc) (o: nat)
  : Lemma (requires holds x d /\ d.drt == rAB () /\ d.dym == ye /\ iu x (xA ()) == true /\ iu x (xB ()) == true)
          (ensures M.outside_ref (wd x d) o <==> (o == xA () \/ o == xB ()))
  = l2 (vA ()) (vB ());
    res_iu x (xA ()); res_iu x (xB ());
    mem_hd (vA ()) [vB ()]; mem_hd (vB ()) []; mem_tl (vA ()) (vB ()) [vB ()];
    GC.Spec.Top.PWCyc.outside_empty (wd x d) o

/// A, B and K are in use, and so is every reachable block.
let live_AB (x: config pc) (dk: phk) (cA cB cK: M.colour) (g: option nat) (j: nat)
  : Lemma (requires pw_room /\ cok /\ holds x (dg dk cA cB cK g j))
          (ensures iu x (xA ()) == true /\ iu x (xB ()) == true /\ iu x (xK ()) == true)
  = let d = dg dk cA cB cK g j in
    let db = db_dx dk cA cB cK (g = Some (xC ())) i1 (exg g) (rAB ()) j ms0 ye in
    db (xA ()); db (xB ()); db (xK ());
    blk x d (xA ()); blk x d (xB ()); blk x d (xK ())

let reach_AB (x: config pc) (g: option nat) (j: nat)
  : Lemma (requires pw_room /\ cok /\ holds x (dg DI M.White M.White M.White g j))
          (ensures forall (o: nat). M.reachable (wd x (dg DI M.White M.White M.White g j)) o ==> reach7_set o)
  = let d = dg DI M.White M.White M.White g j in
    live_AB x DI M.White M.White M.White g j;
    C.forall_intro (C.move_requires (outside_AB x d));
    let edge (o y: nat) : Lemma (requires reach7_set o /\ M.major_edge (mx x) o y) (ensures reach7_set y)
      = edges_dx x DI M.White M.White M.White (g = Some (xC ())) 1 (exg g) (rAB ()) j ms0 ye o y in
    C.forall_intro_2 (C.move_requires_2 edge);
    reach_in (wd x d) reach7_set

let y1 (x: config pc) : GTot (config pc) = step pc x EStart

#push-options "--z3rlimit 40"
let start_g (x: config pc) (g: option nat) (j: nat)
  : Lemma (requires pw_room /\ cok /\ holds x (dg DI M.White M.White M.White g j))
          (ensures holds (y1 x) (dg DM M.Grey M.Grey M.White g j) /\ RA.conds pc sq x EStart)
  = let d = dg DI M.White M.White M.White g j in
    live_AB x DI M.White M.White M.White g j;
    reach_AB x g j;
    C.forall_intro (C.move_requires (outside_AB x d));
    assert (forall (y: nat). Some? (d.db y) ==> (Some?.v (d.db y)).bc == M.White);
    PWK.step_start x d;
    distinct ();
    let d' = dg DM M.Grey M.Grey M.White g j in
    let pt (y: nat) : Lemma (d'.db y == (PWK.dstart x d).db y) = TM.outside_b_iff (wd x d) y in
    C.forall_intro pt;
    holds_ext (y1 x) (PWK.dstart x d) d';
    enabled_start x d;
    conds_of sq x d EStart
#pop-options

/// ---------------------------------------------------------------------------
/// Three slices, in the order the mark chooses
/// ---------------------------------------------------------------------------

let sl (x: config pc) : GTot (config pc) = step pc x (PWK.esl x)
let y2 (x: config pc) : GTot (config pc) = sl (y1 x)
let y3 (x: config pc) : GTot (config pc) = sl (y2 x)
let y4 (x: config pc) : GTot (config pc) = sl (y3 x)

let slice_g (x: config pc) (g: option nat) (j: nat) (cA cB cK: M.colour)
  : Lemma (requires pw_room /\ cok /\ holds x (dg DM cA cB cK g j) /\ anygrey cA cB cK)
          (ensures (let t = PWK.fg x in
                    ((t == xA () /\ cA == M.Grey) \/ (t == xB () /\ cB == M.Grey) \/ (t == xK () /\ cK == M.Grey)) /\
                    holds (sl x) (dg DM (ngA t cA) (ngB t cB) (ngK t cK) g j) /\ RA.conds pc sq x (PWK.esl x)))
  = exg_ok g;
    slice_dx sq x cA cB cK (g = Some (xC ())) 1 (exg g) (rAB ()) j ms0 ye

let slices_g (x: config pc) (g: option nat) (j: nat)
  : Lemma (requires pw_room /\ cok /\ holds (y1 x) (dg DM M.Grey M.Grey M.White g j))
          (ensures holds (y4 x) (dg DM M.Black M.Black M.Black g j) /\ RA.conds pc sq (y1 x) (PWK.esl (y1 x)) /\
                   RA.conds pc sq (y2 x) (PWK.esl (y2 x)) /\ RA.conds pc sq (y3 x) (PWK.esl (y3 x)))
  = distinct ();
    slice_g (y1 x) g j M.Grey M.Grey M.White;
    C.move_requires (slice_g (y2 x) g j M.Black M.Grey) M.White;
    C.move_requires (slice_g (y2 x) g j M.Grey M.Black) M.Grey;
    C.move_requires (slice_g (y3 x) g j M.Black M.Black) M.Grey;
    C.move_requires (slice_g (y3 x) g j M.Grey M.Black) M.Black

/// ---------------------------------------------------------------------------
/// The hand-over, the sweep, the end
/// ---------------------------------------------------------------------------

let y5 (x: config pc) : GTot (config pc) = step pc (y4 x) EHandover
let y6 (x: config pc) : GTot (config pc) = exec pc (y5 x) (PWS.repl (PWS.nsx (y5 x)))
let y7 (x: config pc) : GTot (config pc) = step pc (y6 x) EEnd

/// A dark block is A, B or K, black.
let dark_g (x: config pc) (g: option nat) (j o: nat)
  : Lemma (requires pw_room /\ cok /\ holds x (dgd DM g j) /\ M.is_block (mx x) o /\ M.dark (M.col_of (mx x) o))
          (ensures reach7_set o /\ M.col_of (mx x) o == M.Black)
  = let d = dgd DM g j in
    holds_elim x d; iu_def x o; holds_iu x d o; holds_blk x d o

/// Where its pointer fields lead is black.
let closed_g (x: config pc) (g: option nat) (j o i a y: nat)
  : Lemma (requires pw_room /\ cok /\ holds x (dg DM M.Black M.Black M.Black g j) /\ holds x (dgd DM g j) /\
                    M.is_block (mx x) o /\ M.dark (M.col_of (mx x) o) /\ M.ptr_field (mx x) o i /\
                    M.field (mx x) o i == M.VPtr (M.Major a) /\ M.resolve (mx x) a == Some y)
          (ensures M.col_of (mx x) y =!= M.White)
  = dark_g x g j o;
    assert (M.major_edge (mx x) o y);
    edges_dx x DM M.Black M.Black M.Black (g = Some (xC ())) 1 (exg g) (rAB ()) j ms0 ye o y;
    holds_elim x (dgd DM g j);
    blk x (dgd DM g j) (xK ())

#push-options "--z3rlimit 40"
let hand_g (x: config pc) (g: option nat) (j: nat)
  : Lemma (requires pw_room /\ cok /\ off g /\ holds x (dg DM M.Black M.Black M.Black g j))
          (ensures holds (step pc x EHandover) (dgd DS g j) /\ RA.conds pc sq x EHandover)
  = let d = dgd DM g j in
    distinct ();
    reblv x (dg DM M.Black M.Black M.Black g j) d;
    C.forall_intro (C.move_requires (dark_g x g j));
    C.forall_intro_4 (fun o i a y -> C.move_requires (closed_g x g j o i a) y);
    assert (forall (y: nat). Some? (d.db y) ==> (Some?.v (d.db y)).bc == (if (Some?.v (d.db y)).blv then M.Black else M.White));
    assert (PWS.hpre x d);
    PWS.hand_model x d;
    PWS.step_hand x d;
    holds_ext (step pc x EHandover) (PWS.dhand d) (dgd DS g j);
    enabled_hand x d;
    conds_of sq x d EHandover
#pop-options

let end_g (x: config pc) (g: option nat) (j: nat)
  : Lemma (requires pw_room /\ cok /\ holds x (dgd DS g j) /\ PWS.nsx x == 0)
          (ensures holds (step pc x EEnd) (dg DI M.White M.White M.White None j) /\ RA.conds pc sq x EEnd)
  = let d = dgd DS g j in
    PWS.step_end x d;
    distinct ();
    let d' = dg DI M.White M.White M.White None j in
    let pt (y: nat) : Lemma (d'.db y == (PWS.dend d).db y) = () in
    C.forall_intro pt;
    holds_ext (step pc x EEnd) (PWS.dend d) d'

/// ---------------------------------------------------------------------------
/// One cycle
/// ---------------------------------------------------------------------------

/// The cycle's events from `x`.
let cyc (x: config pc) : GTot (list event) =
  EStart :: PWK.esl (y1 x) :: PWK.esl (y2 x) :: PWK.esl (y3 x) :: EHandover ::
  L.append (PWS.repl (PWS.nsx (y5 x))) [EEnd]

let cons (x: config pc) (e: event) (tl: list event)
  : Lemma (requires RA.conds pc sq x e /\ RA.tail_ok pc sq (step pc x e) tl)
          (ensures RA.tail_ok pc sq x (e :: tl) /\ exec pc x (e :: tl) == exec pc (step pc x e) tl)
  = tail_cons sq x e tl

/// **A cycle frees the garbage block and keeps A, B, K.**
let cyc_g (x: config pc) (g: option nat) (j: nat)
  : Lemma (requires pw_room /\ cok /\ off g /\ holds x (dg DI M.White M.White M.White g j))
          (ensures RA.tail_ok pc sq x (cyc x) /\ exec pc x (cyc x) == y7 x /\
                   holds (y7 x) (dg DI M.White M.White M.White None j))
  = start_g x g j; slices_g x g j; hand_g (y4 x) g j;
    PWS.sweeps sq (y5 x) (dgd DS g j);
    end_g (y6 x) g j;
    let sw = PWS.repl (PWS.nsx (y5 x)) in
    tail_one sq (y6 x) EEnd;
    tail_app sq (y5 x) sw [EEnd];
    exec_app (y5 x) sw [EEnd];
    let l5 = L.append sw [EEnd] in
    cons (y4 x) EHandover l5;
    cons (y3 x) (PWK.esl (y3 x)) (EHandover :: l5);
    cons (y2 x) (PWK.esl (y2 x)) (PWK.esl (y3 x) :: EHandover :: l5);
    cons (y1 x) (PWK.esl (y1 x)) (PWK.esl (y2 x) :: PWK.esl (y3 x) :: EHandover :: l5);
    cons x EStart (PWK.esl (y1 x) :: PWK.esl (y2 x) :: PWK.esl (y3 x) :: EHandover :: l5)

/// ---------------------------------------------------------------------------
/// Up to cycle 1
/// ---------------------------------------------------------------------------

/// A.0 := 1, then the roots A and B: C is garbage.
let w6 () : GTot event = EWrite (M.Major (xA ())) 0 i1
let z7 () : GTot (config pc) = step pc (x6 ()) (w6 ())
let rs () : GTot event = ERoots (rAB ())
let z8 () : GTot (config pc) = step pc (z7 ()) (rs ())
let dw () : GTot dsc = PWMu.dwrite (x6 ()) (d6 ()) (xA ()) 0 i1

/// The roots become A and B, both roots before.
#push-options "--z3rlimit 40"
let roots_AB (x: config pc) (d: dsc)
  : Lemma (requires cok /\ holds x d /\ d.dk == DI /\ L.memP (vA ()) d.drt /\ L.memP (vB ()) d.drt /\
                    Some? (d.db (xA ())) /\ Some? (d.db (xB ())) /\ (Some?.v (d.db (xA ()))).bw >= 1 /\ (Some?.v (d.db (xB ()))).bw >= 1)
          (ensures holds (step pc x (rs ())) ({ d with drt = rAB () }) /\ RA.conds pc sq x (rs ()))
  = ublk x d (xA ()); ublk x d (xB ());
    reach_r x d (xA ()); reach_r x d (xB ());
    st_blk x (xA ()); st_blk x (xB ());
    PWI.mut_roots2 (wd x d) (vA ()) (vB ());
    roots_ev sq x d (rAB ())

let dt_w () : Lemma (requires pw_room /\ cok) (ensures PWMu.dt (x6 ()) (xA ()) 0 == None)
  = h6 (); holds_elim (x6 ()) (d6 ())

/// What the write leaves.
let db_w (y: nat) : Lemma (requires pw_room /\ cok)
  (ensures unl ((dw ()).db y) == unl ((dg DI M.White M.White M.White (Some (xC ())) 4).db y))
  = dt_w (); distinct (); db6 y; setv0 (vB ()) i1 i1;
    if y = xA () then assert ((blkA (vB ())).bf == [vB (); i1] /\ (dw ()).db y == Some (blkA i1))
    else assert ((dw ()).db y == db6_def y)

let to_cycle1 () : Lemma (requires pw_room /\ cok)
  (ensures holds (z8 ()) (dg DI M.White M.White M.White (Some (xC ())) 4) /\
           RA.conds pc sq (x6 ()) (w6 ()) /\ RA.conds pc sq (z7 ()) (rs ()))
  = h6 (); distinct (); st_vals ();
    let x = x6 () in
    let d = d6 () in
    db6 (xA ()); db6 (xB ()); C.forall_intro (C.move_requires db_w);
    holds_elim x d;
    l1 i1;
    assert (d.drt == [vK (); vC (); vB (); vA ()]);
    assert_norm (forall (a b c e: M.value). L.memP c [a; b; c; e] /\ L.memP e [a; b; c; e]);
    ublk x d (xA ()); reach_r x d (xA ());
    dt_w ();
    mut_write x d (xA ()) 0 i1;
    write_ev sq x d (xA ()) 0 i1;
    roots_AB (z7 ()) (dw ());
    reblv (z8 ()) ({ dw () with drt = rAB () }) (dg DI M.White M.White M.White (Some (xC ())) 4)
#pop-options

/// ---------------------------------------------------------------------------
/// Between the cycles: G, holding B
/// ---------------------------------------------------------------------------

let eG () : GTot event = EAlloc 1 0 [vB ()]
let aG () : GTot (config pc) = y7 (z8 ())
let xG () : GTot nat = PWA.aaddr (aG ()) 1 0
let gG () : GTot (config pc) = step pc (aG ()) (eG ())
let bG () : GTot (config pc) = step pc (gG ()) (rs ())

#push-options "--z3rlimit 40"
let g_pre (x: config pc)
  : Lemma (requires pw_room /\ cok /\ holds x (dg DI M.White M.White M.White None 4))
          (ensures (let d = dg DI M.White M.White M.White None 4 in
                    PWA.apre x d 1 0 [vB ()] /\ mutator_ok_w pc (wd x d) (eG ())))
  = let d = dg DI M.White M.White M.White None 4 in
    PWF.smax ();
    holds_elim x d;
    live_AB x DI M.White M.White M.White None 4;
    db_dx DI M.White M.White M.White false i1 (exg None) (rAB ()) 4 ms0 ye (xB ());
    ublk x d (xB ());
    l1 (vB ()); st_blk x (xB ());
    mem_hd (vB ()) []; mem_tl (vA ()) (vB ()) [vB ()];
    reach_r x d (xB ());
    sound_p x d (xB ()) (xB ())

let dG () : GTot dsc = PWA.dalloc (aG ()) (dg DI M.White M.White M.White None 4) 1 0 [vB ()]

let to_G () : Lemma (requires pw_room /\ cok)
  (ensures holds (aG ()) (dg DI M.White M.White M.White None 4) /\ holds (gG ()) (dG ()) /\ off (Some (xG ())) /\
           RA.conds pc sq (aG ()) (eG ()))
  = to_cycle1 (); distinct (); cyc_g (z8 ()) (Some (xC ())) 4;
    g_pre (aG ());
    live_AB (aG ()) DI M.White M.White M.White None 4;
    alloc_ev sq (aG ()) (dg DI M.White M.White M.White None 4) 1 0 [vB ()]

let db_at (o j j' y: nat) : Lemma (requires pw_room /\ cok /\ off (Some o))
  (ensures unl ((dg DI M.White M.White M.White (Some o) j').db y) ==
           (if y = o then Some (blkC (vB ())) else (dg DI M.White M.White M.White None j).db y))
  = distinct ()

let db_G (y: nat) : Lemma (requires pw_room /\ cok)
  (ensures unl ((dG ()).db y) == unl ((dg DI M.White M.White M.White (Some (xG ())) 5).db y))
  = to_G (); holds_elim (aG ()) (dg DI M.White M.White M.White None 4);
    db_at (xG ()) 4 5 y;
    if y = xG () then assert ((dG ()).db y == Some (blkC (vB ())))
    else assert ((dG ()).db y == (dg DI M.White M.White M.White None 4).db y)

let to_cycle2 () : Lemma (requires pw_room /\ cok)
  (ensures holds (bG ()) (dg DI M.White M.White M.White (Some (xG ())) 5) /\ off (Some (xG ())) /\
           RA.conds pc sq (aG ()) (eG ()) /\ RA.conds pc sq (gG ()) (rs ()))
  = to_G (); distinct (); C.forall_intro (C.move_requires db_G);
    db_G (xA ()); db_G (xB ());
    let vG = M.VPtr (M.Major (xG ())) in
    mem_hd (vA ()) [vB ()]; mem_hd (vB ()) []; mem_tl (vA ()) (vB ()) [vB ()];
    mem_tl vG (vA ()) (rAB ()); mem_tl vG (vB ()) (rAB ());
    roots_AB (gG ()) (dG ());
    reblv (bG ()) ({ dG () with drt = rAB () }) (dg DI M.White M.White M.White (Some (xG ())) 5)
#pop-options

/// ---------------------------------------------------------------------------
/// Blocks and their words
/// ---------------------------------------------------------------------------

let bw_of (b: option bd) : nat = match b with Some b -> b.bw + 1 | None -> 0

/// A, B, K, and a block of 2 words at `g`.
let bs (g: option nat) : GTot (list (nat & nat)) =
  let l = [(xA (), 3); (xB (), 2); (xK (), 4)] in match g with Some a -> (a, 2) :: l | None -> l

/// ---------------------------------------------------------------------------
/// After cycle 2: a young block, promoted
/// ---------------------------------------------------------------------------

let eY () : GTot event = EYoungAlloc 1 0 [vK2 ()]
let a2 () : GTot (config pc) = y7 (bG ())
let b2 () : GTot (config pc) = step pc (a2 ()) (eY ())
let c2 () : GTot (config pc) = step pc (b2 ()) EMinor
let d2y () : GTot dsc = dx DI M.White M.White M.White false i1 (exg None) (M.VPtr (M.Young 0) :: rAB ()) 5
                          (PWMu.ms1 (vK2 ())) (PWMu.ym1 (vK2 ()))

#push-options "--z3rlimit 40"
let y_pre (x: config pc)
  : Lemma (requires pw_room /\ cok /\ holds x (dg DI M.White M.White M.White None 5))
          (ensures storable_w (vK2 ()) /\ mutator_ok_w pc (wd x (dg DI M.White M.White M.White None 5)) (eY ()))
  = let d = dg DI M.White M.White M.White None 5 in
    let db = db_dx DI M.White M.White M.White false i1 (exg None) (rAB ()) 5 ms0 ye in
    distinct (); db (xB ()); db (xK ());
    holds_elim x d;
    live_AB x DI M.White M.White M.White None 5;
    blk x d (xK ());
    st_vals (); l1 (vK2 ()); l3 i1 iw i1;
    mem_hd (vB ()) []; mem_tl (vA ()) (vB ()) [vB ()];
    reach_r x d (xB ());
    res_infix (mx x) (xK ());
    reach_f x d (xB ()) 0 (xK () + 2) (xK ());
    blocks_dx DI M.White M.White M.White false i1 (exg None) (rAB ()) 5 ms0 ye;
    st_k2 x d (xK ());
    PWI.mut_y (wd x d) (vK2 ())

let to_young () : Lemma (requires pw_room /\ cok)
  (ensures holds (a2 ()) (dg DI M.White M.White M.White None 5) /\ holds (b2 ()) (d2y ()) /\
           RA.conds pc sq (a2 ()) (eY ()) /\ storable_w (vK2 ()))
  = to_cycle2 (); cyc_g (bG ()) (Some (xG ())) 5;
    let d = dg DI M.White M.White M.White None 5 in
    y_pre (a2 ()); l1 (vK2 ()); PWMu.yal1 (vK2 ());
    yalloc_ev sq (a2 ()) d 1 0 [vK2 ()] 0 (PWMu.ms1 (vK2 ()));
    holds_ext (b2 ()) ({ d with dys = PWMu.ms1 (vK2 ()); dym = M.young_alloc d.dym 0 1 0 [vK2 ()];
                                drt = M.VPtr (M.Young 0) :: d.drt }) (d2y ())

let zY () : GTot nat = match PWM.mfwd (b2 ()) 0 with Some z -> z | None -> 0
let dY () : GTot dsc = PWM.dminor (b2 ()) (d2y ())

/// **The minor collection copies the block to `zY`, a free place.**
let to_end () : Lemma (requires pw_room /\ cok)
  (ensures RA.conds pc sq (b2 ()) EMinor /\ holds (c2 ()) (dY ()) /\ PWM.mfwd (b2 ()) 0 == Some (zY ()) /\
           iu (b2 ()) (zY ()) == false)
  = to_young (); distinct ();
    let x = b2 () in
    let d = d2y () in
    PWM.ym1_ok (xK ()) (vK2 ());
    st_vals (); l1 (vK2 ());
    blocks_dx DI M.White M.White M.White false i1 (exg None) d.drt 5 d.dys d.dym;
    norm_spec [delta_only [`%PWM.mstep_pre; `%PWM.mpre_parts]; iota; zeta] (PWM.mstep_pre x d (xK ()));
    PWM.step_minor x d (xK ());
    mem_hd (M.VPtr (M.Young 0)) (rAB ());
    PWM.live_root (wd x d) 0 0;
    cp_fresh x d (xK ()) 0 (zY ());
    enabled_plain x d EMinor;
    conds_of sq x d EMinor

let off_zY () : Lemma (requires pw_room /\ cok) (ensures off (Some (zY ())))
  = to_end (); to_young (); distinct ();
    let d = d2y () in
    let db = db_dx DI M.White M.White M.White false i1 (exg None) d.drt 5 d.dys d.dym in
    db (xA ()); db (xB ()); db (xK ());
    blk (b2 ()) d (xA ()); blk (b2 ()) d (xB ()); blk (b2 ()) d (xK ())

/// The young block is the one at 0.
let one_young (v: M.value) : Lemma (requires 4 <= ywords)
  (ensures M.is_block (PWMu.ym1 v) 0 /\ ~(M.is_block (PWMu.ym1 v) 2)) = ()

let db_Y (y: nat) : Lemma (requires pw_room /\ cok)
  (ensures bw_of ((dY ()).db y) == (if y = zY () then 2 else bw_of ((d2y ()).db y)))
  = to_end (); one_young (vK2 ());
    PWM.db_minor (b2 ()) (d2y ()) y

#push-options "--fuel 5"
let bw_Y (y: nat) : Lemma (requires pw_room /\ cok) (ensures bw_of ((dY ()).db y) == W2.look (bs (Some (zY ()))) y)
  = db_Y y; off_zY (); distinct ()
#pop-options
#pop-options

/// ---------------------------------------------------------------------------
/// The run
/// ---------------------------------------------------------------------------

let p1 () : GTot (list event) = [e0; e1; e2 (); e3; e4 (); e5 (); w6 (); rs ()]
let p2 () : GTot (list event) = [eG (); rs ()]
let p3 () : GTot (list event) = [eY (); EMinor]

/// Up to each point where the words in use are counted.
let u1 () : GTot (list event) = L.append (p1 ()) (cyc (z8 ()))
let u2 () : GTot (list event) = L.append (u1 ()) (p2 ())
let u3 () : GTot (list event) = L.append (u2 ()) (cyc (bG ()))
/// **The run.**
let es () : GTot (list event) = L.append (u3 ()) (p3 ())

let good (l: list event) (x: config pc) : prop = RA.tail_ok pc sq (x0 ()) l /\ exec pc (x0 ()) l == x

let app (l: list event) (x: config pc) (m: list event)
  : Lemma (requires good l x /\ RA.tail_ok pc sq x m) (ensures good (L.append l m) (exec pc x m))
  = tail_app sq (x0 ()) l m; exec_app (x0 ()) l m

let two (x: config pc) (e e': event)
  : Lemma (requires RA.conds pc sq x e /\ RA.conds pc sq (step pc x e) e')
          (ensures RA.tail_ok pc sq x [e; e'] /\ exec pc x [e; e'] == step pc (step pc x e) e')
  = tail_one sq (step pc x e) e'; cons x e [e']

let p1_ok () : Lemma (requires pw_room /\ cok) (ensures good (p1 ()) (z8 ()))
  = h1 (); h2 (); h3 (); h4 (); h5 (); h6 (); to_cycle1 ();
    two (x6 ()) (w6 ()) (rs ());
    cons (x5 ()) (e5 ()) [w6 (); rs ()];
    cons (x4 ()) (e4 ()) [e5 (); w6 (); rs ()];
    cons (x3 ()) e3 [e4 (); e5 (); w6 (); rs ()];
    cons (x2 ()) (e2 ()) [e3; e4 (); e5 (); w6 (); rs ()];
    cons (x1 ()) e1 [e2 (); e3; e4 (); e5 (); w6 (); rs ()];
    cons (x0 ()) e0 [e1; e2 (); e3; e4 (); e5 (); w6 (); rs ()]

let run_ () : Lemma (requires pw_room /\ cok)
  (ensures good (p1 ()) (z8 ()) /\ good (u1 ()) (aG ()) /\ good (u2 ()) (bG ()) /\ good (u3 ()) (a2 ()) /\ good (es ()) (c2 ()))
  = p1_ok (); to_cycle1 (); distinct ();
    cyc_g (z8 ()) (Some (xC ())) 4; app (p1 ()) (z8 ()) (cyc (z8 ()));
    to_cycle2 (); two (aG ()) (eG ()) (rs ()); app (u1 ()) (aG ()) (p2 ());
    cyc_g (bG ()) (Some (xG ())) 5; app (u2 ()) (bG ()) (cyc (bG ()));
    to_young (); to_end (); two (a2 ()) (eY ()) EMinor; app (u3 ()) (a2 ()) (p3 ())

/// ---------------------------------------------------------------------------
/// The words in use
/// ---------------------------------------------------------------------------

let used_one (x: config pc) (d: dsc) (o: nat)
  : Lemma (requires holds x d /\ d.dk == DI)
          (ensures W.used_at x o == bw_of (d.db o) /\ (Some? (d.db o) ==> o < msize))
  = mj_wd x d; holds_elim x d; iu_def x o;
    if Some? (d.db o) then blk x d o else not_iu x d o

#push-options "--fuel 5"
let bs_vals (g: option nat) : Lemma (requires pw_room /\ cok /\ off g)
  (ensures W2.all_words (bs g) == (if Some? g then 11 else 9) /\
           ((forall (y: nat). W2.look (bs g) y > 0 ==> y < msize) ==> W2.apart msize (bs g) == true))
  = distinct ();
    let l = W2.look (bs g) in
    assert (l (xA ()) > 0 /\ l (xB ()) > 0 /\ l (xK ()) > 0);
    match g with Some a -> assert (l a > 0) | None -> ()
#pop-options

let used_g (x: config pc) (d: dsc) (g: option nat)
  : Lemma (requires pw_room /\ cok /\ holds x d /\ d.dk == DI /\ off g /\ (forall (y: nat). bw_of (d.db y) == W2.look (bs g) y))
          (ensures W.used_words x == (if Some? g then 11 else 9))
  = mj_wd x d;
    C.forall_intro (C.move_requires (used_one x d));
    bs_vals g;
    W2.sum_look msize (bs g) (W.used_at x)

#push-options "--fuel 5"
let bw_dg (g: option nat) (j y: nat) : Lemma (requires pw_room /\ cok /\ off g)
  (ensures bw_of ((dg DI M.White M.White M.White g j).db y) == W2.look (bs g) y) = distinct ()
#pop-options

let used_dg (x: config pc) (g: option nat) (j: nat)
  : Lemma (requires pw_room /\ cok /\ off g /\ holds x (dg DI M.White M.White M.White g j))
          (ensures W.used_words x == (if Some? g then 11 else 9))
  = C.forall_intro (C.move_requires (bw_dg g j)); used_g x (dg DI M.White M.White M.White g j) g

let used_1 () : Lemma (requires pw_room /\ cok) (ensures W.used_words (z8 ()) == 11 /\ W.used_words (aG ()) == 9)
  = to_cycle1 (); to_G (); distinct (); used_dg (z8 ()) (Some (xC ())) 4; used_dg (aG ()) None 4

let used_2 () : Lemma (requires pw_room /\ cok) (ensures W.used_words (bG ()) == 11 /\ W.used_words (a2 ()) == 9)
  = to_cycle2 (); to_young (); used_dg (bG ()) (Some (xG ())) 5; used_dg (a2 ()) None 5

let used_3 () : Lemma (requires pw_room /\ cok) (ensures W.used_words (c2 ()) == 11)
  = to_end (); off_zY (); C.forall_intro (C.move_requires bw_Y); used_g (c2 ()) (dY ()) (Some (zY ()))

/// ---------------------------------------------------------------------------
/// The shape
/// ---------------------------------------------------------------------------

/// The cycles' sweeps: k1 and k2 steps.  Cycle 1 is at 8..jj1, cycle 2 at
/// jj1+3..jj2, and the minor collection at jj2+2.
let jj1 () : GTot nat = 13 + PWS.nsx (y5 (z8 ()))
let jj2 () : GTot nat = jj1 () + 8 + PWS.nsx (y5 (bG ()))

#push-options "--fuel 1"
let rec kinds_repl (t: nat -> event -> bool) (k i: nat)
  : Lemma (requires forall (z: nat). i <= z /\ z < i + k ==> t z ESweep) (ensures W2.kinds t (PWS.repl k) i) (decreases k)
  = if k > 0 then kinds_repl t (k - 1) (i + 1)
#pop-options

#push-options "--fuel 6"
let kinds5 (t: nat -> event -> bool) (a b c d e: event) (l: list event) (i: nat)
  : Lemma (W2.kinds t (a :: b :: c :: d :: e :: l) i ==
             (t i a && t (i + 1) b && t (i + 2) c && t (i + 3) d && t (i + 4) e && W2.kinds t l (i + 5)) /\
           L.length (a :: b :: c :: d :: e :: l) == 5 + L.length l) = ()

let kinds_end (t: nat -> event -> bool) (k i: nat)
  : Lemma (requires (forall (z: nat). i <= z /\ z < i + k ==> t z ESweep) /\ t (i + k) EEnd)
          (ensures (let l = L.append (PWS.repl k) [EEnd] in W2.kinds t l i /\ L.length l == k + 1))
  = kinds_repl t k i; PWL.repl_len k;
    L.append_length (PWS.repl k) [EEnd];
    W2.kinds_app t (PWS.repl k) [EEnd] i
#pop-options

let kinds_cyc (j1 p q s2 j2 s: nat) (x: config pc)
  : Lemma (requires s + 5 + PWS.nsx (y5 x) == (if s = 8 then j1 else j2) /\ (s == 8 \/ s == s2) /\ 8 < j1 /\ j1 < p /\ p < s2 /\ s2 < j2 /\ j2 < q)
          (ensures W2.kinds (W2.kind 8 j1 p q s2 j2 2) (cyc x) s /\ L.length (cyc x) == 6 + PWS.nsx (y5 x))
  = let k = PWS.nsx (y5 x) in
    let t = W2.kind 8 j1 p q s2 j2 2 in
    kinds_end t k (s + 5);
    kinds5 t EStart (PWK.esl (y1 x)) (PWK.esl (y2 x)) (PWK.esl (y3 x)) EHandover (L.append (PWS.repl k) [EEnd]) s

let plain (e: event) : bool = EAlloc? e || EWrite? e || ERoots? e

#push-options "--fuel 1"
let rec kinds_plain (j1 p q s2 j2 i: nat) (l: list event)
  : Lemma (requires L.for_all plain l == true /\ i + L.length l <= 8 /\ 8 < j1 /\ j1 < s2 /\ s2 < j2 /\ j2 < q)
          (ensures W2.kinds (W2.kind 8 j1 p q s2 j2 2) l i) (decreases l)
  = match l with [] -> () | _ :: tl -> kinds_plain j1 p q s2 j2 (i + 1) tl
#pop-options

#push-options "--fuel 9"
let p1_plain () : Lemma (L.for_all plain (p1 ()) == true /\ L.length (p1 ()) == 8) = ()
#pop-options

#push-options "--fuel 3"
let kinds2 (t: nat -> event -> bool) (a b: event) (i: nat)
  : Lemma (W2.kinds t [a; b] i == (t i a && t (i + 1) b) /\ L.length [a; b] == 2) = ()
#pop-options

let kinds_p (j1 j2: nat)
  : Lemma (requires 13 <= j1 /\ j1 + 8 <= j2)
          (ensures (let t = W2.kind 8 j1 (j1 + 1) (j2 + 2) (j1 + 3) j2 2 in
                    W2.kinds t (p1 ()) 0 /\ W2.kinds t (p2 ()) (j1 + 1) /\ W2.kinds t (p3 ()) (j2 + 1)) /\
                   L.length (p1 ()) == 8 /\ L.length (p2 ()) == 2 /\ L.length (p3 ()) == 2)
  = let t = W2.kind 8 j1 (j1 + 1) (j2 + 2) (j1 + 3) j2 2 in
    p1_plain (); kinds_plain j1 (j1 + 1) (j2 + 2) (j1 + 3) j2 0 (p1 ());
    kinds2 t (eG ()) (rs ()) (j1 + 1); kinds2 t (eY ()) EMinor (j2 + 1)

/// Five parts, joined (for any lists: the run's own events play no part).
let kinds_join (t: nat -> event -> bool) (a c b d e: list event)
  : Lemma (requires (let n = L.length in
                     W2.kinds t a 0 /\ W2.kinds t c (n a) /\ W2.kinds t b (n a + n c) /\
                     W2.kinds t d (n a + n c + n b) /\ W2.kinds t e (n a + n c + n b + n d)))
          (ensures (let n = L.length in
                    let l1 = L.append a c in let l2 = L.append l1 b in let l3 = L.append l2 d in let l4 = L.append l3 e in
                    W2.kinds t l4 0 /\ n l1 == n a + n c /\ n l2 == n l1 + n b /\ n l3 == n l2 + n d /\ n l4 == n l3 + n e))
  = let l1 = L.append a c in let l2 = L.append l1 b in let l3 = L.append l2 d in
    W2.kinds_app t a c 0; L.append_length a c; W2.kinds_app t l1 b 0; L.append_length l1 b;
    W2.kinds_app t l2 d 0; L.append_length l2 d; W2.kinds_app t l3 e 0; L.append_length l3 e

/// The test, sealed; then each part's place and length.
[@@"opaque_to_smt"]
let kd (j1 j2: nat) : nat -> event -> bool = W2.kind 8 j1 (j1 + 1) (j2 + 2) (j1 + 3) j2 2

let part_p (j1 j2: nat)
  : Lemma (requires 13 <= j1 /\ j1 + 8 <= j2)
          (ensures W2.kinds (kd j1 j2) (p1 ()) 0 /\ W2.kinds (kd j1 j2) (p2 ()) (j1 + 1) /\ W2.kinds (kd j1 j2) (p3 ()) (j2 + 1) /\
                   L.length (p1 ()) == 8 /\ L.length (p2 ()) == 2 /\ L.length (p3 ()) == 2)
  = reveal_opaque (`%kd) kd; kinds_p j1 j2

let part_c1 (j1 j2: nat)
  : Lemma (requires j1 == jj1 () /\ j2 == jj2 ())
          (ensures W2.kinds (kd j1 j2) (cyc (z8 ())) 8 /\ 8 + L.length (cyc (z8 ())) == j1 + 1)
  = reveal_opaque (`%kd) kd; kinds_cyc j1 (j1 + 1) (j2 + 2) (j1 + 3) j2 8 (z8 ())

let part_c2 (j1 j2: nat)
  : Lemma (requires j1 == jj1 () /\ j2 == jj2 ())
          (ensures W2.kinds (kd j1 j2) (cyc (bG ())) (j1 + 3) /\ j1 + 3 + L.length (cyc (bG ())) == j2 + 1)
  = reveal_opaque (`%kd) kd; kinds_cyc j1 (j1 + 1) (j2 + 2) (j1 + 3) j2 (j1 + 3) (bG ())

/// The five parts joined, for any lists of those lengths.
let join_at (t: nat -> event -> bool) (a c b d e: list event) (j1 j2: nat)
  : Lemma (requires L.length a == 8 /\ 8 + L.length c == j1 + 1 /\ L.length b == 2 /\ j1 + 3 + L.length d == j2 + 1 /\
                    L.length e == 2 /\ W2.kinds t a 0 /\ W2.kinds t c 8 /\ W2.kinds t b (j1 + 1) /\ W2.kinds t d (j1 + 3) /\
                    W2.kinds t e (j2 + 1))
          (ensures (let l1 = L.append a c in let l2 = L.append l1 b in let l3 = L.append l2 d in let l4 = L.append l3 e in
                    W2.kinds t l4 0 /\ L.length l1 == j1 + 1 /\ L.length l2 == j1 + 3 /\ L.length l3 == j2 + 1 /\
                    L.length l4 == j2 + 3))
  = kinds_join t a c b d e

let shape_kinds (j1 j2: nat)
  : Lemma (requires j1 == jj1 () /\ j2 == jj2 ())
          (ensures W2.kinds (kd j1 j2) (es ()) 0 /\
                   L.length (p1 ()) == 8 /\ L.length (u1 ()) == j1 + 1 /\ L.length (u2 ()) == j1 + 3 /\
                   L.length (u3 ()) == j2 + 1 /\ L.length (es ()) == j2 + 3)
  = part_p j1 j2; part_c1 j1 j2; part_c2 j1 j2;
    join_at (kd j1 j2) (p1 ()) (cyc (z8 ())) (p2 ()) (cyc (bG ())) (p3 ()) j1 j2

let shape_ok ()
  : Lemma (W2.planned (es ()) 8 (jj1 ()) (jj1 () + 1) (jj2 () + 2) (jj1 () + 3) (jj2 ()) 2)
  = shape_kinds (jj1 ()) (jj2 ()); reveal_opaque (`%kd) kd;
    W2.two_planned (es ()) 8 (jj1 ()) (jj1 () + 1) (jj2 () + 2) (jj1 () + 3) (jj2 ()) 2

/// ---------------------------------------------------------------------------
/// Theorem 1
/// ---------------------------------------------------------------------------

let cs (i: nat) : GTot (config pc) = at pc msize ywords (es ()) i

/// The configurations where the words are counted.
let at_points () : Lemma (requires pw_room /\ cok)
  (ensures cs 8 == z8 () /\ cs (jj1 () + 1) == aG () /\ cs (jj1 () + 3) == bG () /\ cs (jj2 () + 1) == a2 () /\
           cs (jj2 () + 3) == c2 ())
  = run_ (); shape_kinds (jj1 ()) (jj2 ());
    let c1 = cyc (z8 ()) in let c2' = cyc (bG ()) in
    L.append_assoc (u2 ()) c2' (p3 ());
    L.append_assoc (u1 ()) (p2 ()) (L.append c2' (p3 ()));
    L.append_assoc (p1 ()) c1 (L.append (p2 ()) (L.append c2' (p3 ())));
    let at_ (a b: list event) : Lemma (at pc msize ywords (L.append a b) (L.length a) == exec pc (x0 ()) a)
      = W2.at_app pc msize ywords a b in
    at_ (p1 ()) (L.append c1 (L.append (p2 ()) (L.append c2' (p3 ()))));
    at_ (u1 ()) (L.append (p2 ()) (L.append c2' (p3 ())));
    at_ (u2 ()) (L.append c2' (p3 ()));
    at_ (u3 ()) (p3 ());
    at_ (es ()) []; L.append_l_nil (es ())

let first_within () : Lemma (A.within 120 ywords 2 9 2) = ()

/// **The hypotheses of `steady_bound_local`**, at o = 120, d = 2, lv = 9,
/// from cycle 1 on; the cycle frees 2 words.
let witness_hyps ()
  : Lemma (requires pw_room)
          (ensures W2.theorem_hyps pc msize ywords (es ()) 8 (jj1 ()) 9 120 2 /\ W.freed_words pc msize ywords (es ()) 8 (jj1 ()) == 2)
  = GC.Spec.Top.PWHyps.room_ok ();
    run_ (); run_of sq (es ());
    shape_ok (); at_points (); first_within (); used_1 (); used_2 (); used_3 ();
    W2.two_hyps pc msize ywords (es ()) 120 8 (jj1 ()) (jj1 () + 1) (jj2 () + 2) (jj1 () + 3) (jj2 ()) 2 9 2

/// **Theorem 1 applied to the run.**
let witness_bound () : Lemma (requires pw_room) (ensures S.bounded_after pc msize ywords (es ()) (jj1 ()) 9 120 2)
  = witness_hyps (); W2.two_bound pc msize ywords (es ()) 8 (jj1 ()) 9 120 2

let gap_9 () : Lemma (A.used_bound 120 ywords 2 9 (21 + 4 * ywords) /\ ~(A.used_bound 120 ywords 2 9 (22 + 5 * ywords))) = ()

/// **How close**: the run ends with 11 words in use; the bound allows
/// 21 + 4 * ywords, so at least 37.  (That the bound can be reached is
/// `Witness.bound_reached`, for the toy, whose sizes are concrete.)
let bound_gap ()
  : Lemma (requires pw_room)
          (ensures W.used_words (cs (jj2 () + 3)) == 11 /\ A.used_bound 120 ywords 2 9 (21 + 4 * ywords) /\
                   ~(A.used_bound 120 ywords 2 9 (22 + 5 * ywords)))
  = GC.Spec.Top.PWHyps.room_ok (); used_1 (); used_2 (); used_3 (); at_points (); gap_9 ()
