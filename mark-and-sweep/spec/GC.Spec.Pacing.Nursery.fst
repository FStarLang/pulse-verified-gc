/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.Nursery - a minor collection promotes at most one nursery
/// ---------------------------------------------------------------------------
///
/// Not an assumption: the contracts of GC.Spec.Top already imply it.
///   - `minor_ok` (GC.Spec.Top.Iface, `minor_post_done`): the blocks that
///     come into use are the copies of distinct young blocks, of the same
///     size;
///   - `young_ok`: young blocks do not overlap and lie inside the nursery;
///   - `faithful` (GC.Spec.Top.Rep): the program's operations and the reset
///     keep the nursery's size, so it is `ny` at every point (`nursery_size`).

module GC.Spec.Pacing.Nursery

open GC.Spec.Top.Heap
open GC.Spec.Top.Rep
open GC.Spec.Top.Iface
open GC.Spec.Top.Run
open GC.Spec.Pacing.Sum
open GC.Spec.Pacing.Words
module L = FStar.List.Tot
module C = FStar.Classical
module V = GC.Spec.Top.Views
module RI = GC.Spec.Top.RInv
module P = GC.Spec.Top.Point
module RF = GC.Spec.Top.RunFacts
module SMi = GC.Spec.Top.StepMinor

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// One minor collection
/// ---------------------------------------------------------------------------

/// A block that comes into use is the copy of a young block of its size.
let new_is_copy (#c: comps) (x x': config c) (hc': c.t) (st': c.a.state) (roots': list value)
    (fwd: nat -> option nat) (m': mheap) (z: nat)
  : Lemma (requires SMi.mpost x hc' st' roots' fwd m' /\ x'.w.cmaj == hc' /\ x'.ast == st' /\
                    agree m' (mj x') /\ new_at x x' z > 0)
          (ensures from_below fwd (block_at (vw x).yng) (vw x).yng.size z (new_at x x' z))
  = V.ag_in_use c.a st' hc' m' (mj x') z;
    V.ag_hd m' (mj x') z;
    SMi.mp_iu x hc' st' roots' fwd m' z;
    eliminate exists (q: nat). fwd q == Some z
    with begin
      SMi.mp_copy x hc' st' roots' fwd m' q z;
      SMi.mp_fwd x hc' st' roots' fwd m' q
    end

let copies_le (#c: comps) (x x': config c) (hc': c.t) (st': c.a.state) (roots': list value)
    (fwd: nat -> option nat) (m': mheap)
  : Lemma (requires SMi.mpost x hc' st' roots' fwd m' /\ x'.w.cmaj == hc' /\ x'.ast == st' /\
                    agree m' (mj x'))
          (ensures new_words x x' <= young_words (vw x).yng)
  = C.forall_intro (C.move_requires (new_is_copy x x' hc' st' roots' fwd m'));
    sum_image (mj x').size (new_at x x') fwd (vw x).yng.size (block_at (vw x).yng)

/// Out of room: nothing is promoted.
let none_new (#c: comps) (x x': config c)
  : Lemma (requires x'.w.cmaj == x.w.cmaj /\ x'.ast == x.ast /\ agree (mj x) (mj x'))
          (ensures new_words x x' == 0)
  = C.forall_intro (V.ag_in_use c.a x.ast x.w.cmaj (mj x) (mj x'));
    sum_zero (mj x').size (new_at x x')

/// **A minor collection promotes at most the nursery's blocks.**
let minor_new (#c: comps) (x: config c)
  : Lemma (requires faithful c.r /\ RI.rinv x /\ hyps_at c x EMinor)
          (ensures new_words x (step c x EMinor) <= young_words (vw x).yng)
  = let x' = step c x EMinor in
    let w = vw x in
    SMi.minor_step x;
    vw_views x;
    vw_views x';
    SMi.minor_pre_of x;
    assert (minor_m c.r c.n x.ph x.ast x.w w);
    match c.n.collect x.ph x.ast x.w with
    | OutOfRoom ->
      repr_agree c.r (mj x) (mj x') x.w.cmaj;
      none_new x x'
    | Done hc' st' roots' fwd ->
      let m' = FStar.IndefiniteDescription.indefinite_description_ghost mheap
                 (fun m' -> c.r.repr m' hc' /\
                            minor_post_done c.a x.ph x.ast x.w.cmaj w hc' st' roots' fwd m') in
      reveal_opaque (`%SMi.mpost) (SMi.mpost #c);
      assert (SMi.mpost x hc' st' roots' fwd m');
      repr_agree c.r m' (mj x') hc';
      copies_le x x' hc' st' roots' fwd m'

/// ---------------------------------------------------------------------------
/// The nursery's size
/// ---------------------------------------------------------------------------

let ysize (#c: comps) (x: config c) : GTot nat = c.r.ysize x.w.cyng

/// Every model of a nursery has its size.
let ysize_model (c: comps) (m: mheap) (y: c.yt)
  : Lemma (requires faithful c.r /\ c.r.yrepr m y) (ensures m.size == c.r.ysize y)
  = ()

let ysize_alloc (#c: comps) (x: config c) (sz: size_t) (tag: tag_t) (vs: list value)
  : Lemma (requires faithful c.r /\ has_view x /\ mutator_ok_w c (vw x) (EYoungAlloc sz tag vs))
          (ensures ysize (step c x (EYoungAlloc sz tag vs)) == ysize x)
  = vw_views x;
    let m = (vw x).yng in
    ysize_model c m x.w.cyng;
    assert (yalloc_ok c.r x.w.cyng sz tag vs);
    match c.r.yalloc x.w.cyng sz tag vs with
    | Some (o, y') -> ysize_model c (young_alloc m o sz tag vs) y'
    | None -> ()

let ysize_write (#c: comps) (x: config c) (o i: nat) (v: value)
  : Lemma (requires faithful c.r /\ has_view x /\ mutator_ok_w c (vw x) (EWrite (Young o) i v))
          (ensures ysize (step c x (EWrite (Young o) i v)) == ysize x)
  = vw_views x;
    let m = (vw x).yng in
    ysize_model c m x.w.cyng;
    assert (ywrite_ok c.r x.w.cyng o i v);
    ysize_model c (set_field m o i v) (c.r.ywrite x.w.cyng o i v)

let ysize_minor (#c: comps) (x: config c)
  : Lemma (requires faithful c.r /\ has_view x) (ensures ysize (step c x EMinor) == ysize x)
  = vw_views x;
    let m = (vw x).yng in
    ysize_model c m x.w.cyng;
    assert (yreset_ok c.r x.w.cyng);
    ysize_model c (empty_heap m.size) (c.r.yreset x.w.cyng);
    match c.n.collect x.ph x.ast x.w with
    | OutOfRoom -> ()
    | Done _ _ _ _ -> ()

/// No event changes the nursery's size.
let ysize_step (#c: comps) (x: config c) (e: event)
  : Lemma (requires faithful c.r /\ mutator_ok x e) (ensures ysize (step c x e) == ysize x)
  = match e with
    | EYoungAlloc sz tag vs -> ysize_alloc x sz tag vs
    | EWrite (Young o) i v -> ysize_write x o i v
    | EMinor -> ysize_minor x
    | EAlloc sz tag vs ->
      (match c.a.alloc x.ph x.w.cmaj x.ast sz tag with
       | (_, _, NoRoom) -> ()
       | (_, _, Ok _) -> ())
    | ESweep -> (match x.ph with Sweeping _ -> () | _ -> ())
    | _ -> ()

let rec ysize_at (c: comps) (sty: style) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires P.run_pre c sty n ny es /\ i <= L.length es)
          (ensures ysize (at c n ny es i) == ny) (decreases i)
  = if i = 0 then begin
      P.run_start c sty n ny es;
      RF.at_zero c n ny es;
      ysize_model c (empty_heap ny) (c.r.yinit ny)
    end else begin
      ysize_at c sty n ny es (i - 1);
      P.at_i c sty n ny es (i - 1);
      RF.at_succ c n ny es (i - 1);
      ysize_step (at c n ny es (i - 1)) (ev es (i - 1))
    end

/// **The nursery has `ny` words at every point of a run.**
let nursery_size (c: comps) (sty: style) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires P.run_pre c sty n ny es /\ i <= L.length es)
          (ensures (vw (at c n ny es i)).yng.size == ny)
  = ysize_at c sty n ny es i;
    P.run_start c sty n ny es;
    P.rinv_at c sty n ny es i;
    let x = at c n ny es i in
    vw_views x;
    ysize_model c (vw x).yng x.w.cyng

/// **A minor collection promotes at most `ny` words.**
let minor_alloc (c: comps) (sty: style) (n ny: nat) (es: list event) (i: nat)
  : Lemma (requires P.run_pre c sty n ny es /\ i < L.length es /\ ev es i == EMinor)
          (ensures alloc_at c n ny es i <= ny)
  = let x = at c n ny es i in
    P.rinv_at c sty n ny es i;
    P.point_at c sty n ny es i;
    P.at_i c sty n ny es i;
    RF.at_succ c n ny es i;
    minor_new x;
    nursery_size c sty n ny es i;
    young_le (vw x).yng
