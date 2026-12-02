/// ---------------------------------------------------------------------------
/// GC.Spec.Top.T1Phys - physical equality in T1
/// ---------------------------------------------------------------------------
///
/// Design doc §18.19.  T1 (`Transp.t1`) gives, for every run with no failed
/// allocation, a reference program and renamings under which the run is
/// `transparent`.  Physical equality, for the same witness, at every point
/// of the run:
///   - `phys_eq`: two values the program holds (`Run.held`: its roots and
///     the pointer fields of the blocks it can reach) are equal exactly
///     when the reference values they stand for are;
///   - `phys_words`: the same for the machine words, through any encoding
///     that is one to one on the words the heap can hold (`enc_ok`); the
///     byte heap's `concv` is one (`byte_enc_ok`);
///   - `held_named`: every value the program holds stands for a reference
///     value, so neither statement is vacuous.
/// `t1_phys_ok`: `t1_phys`, for any components and either style.  `t1` and
/// `transparent` are unchanged; the witness is T1's own (`T1Rep.t1_run2`).
///
/// The analogous result in akhil's run model is
/// `GC.Gen.Run.Observation.physical_equality`; this module does not use it.
///
/// Proof.  The values: a reference value fixes the value
/// (`T1Tr.tv_unique`); a pointer the program holds targets a visible block
/// (`TrVis.vis_root`, `vis_field`), and `scorr` renames one reference
/// object to each visible block (`inj`), so the value fixes the reference
/// value.  The words: every value the program holds is a word the heap can
/// hold.  An integer stands for a reference integer, and every reference
/// integer came from an event of the run whose values the program's
/// obligations make storable (`rints`, by induction on the reference
/// program).  A pointer resolves inside a block of a well-formed heap
/// (`gc_correct`'s `concl_point`), with at least one field (its reference
/// object has one), so it is in range.

module GC.Spec.Top.T1Phys

open GC.Spec.Top.Heap
open GC.Spec.Top.Rep
open GC.Spec.Top.Iface
open GC.Spec.Top.Run
open GC.Spec.Top.Transp
open GC.Spec.Top.TrRef
open GC.Spec.Top.TrVis
module L = FStar.List.Tot
module C = FStar.Classical
module ID = FStar.IndefiniteDescription
module U64 = FStar.UInt64
module W = GC.Spec.Top.Word
module TT = GC.Spec.Top.T1Tr
module TRe = GC.Spec.Top.T1Re
module TRp = GC.Spec.Top.T1Rep
module TRn = GC.Spec.Top.T1Run
module Co = GC.Spec.Top.Correct

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The statements
/// ---------------------------------------------------------------------------

/// **Physical equality at one point**: two values the program holds are
/// equal exactly when the reference values they stand for are.
let phys_eq (#c: comps) (rn: renaming) (x: config c) : prop =
  forall (v1 v2: value) (rv1 rv2: rval).
    held x v1 /\ held x v2 /\ vcorr rn (wv x) true v1 rv1 /\ vcorr rn (wv x) true v2 rv2 ==>
    (v1 == v2 <==> rv1 == rv2)

/// The same for the machine words, through the encoding `enc`.
let phys_words (#c: comps) (enc: value -> U64.t) (rn: renaming) (x: config c) : prop =
  forall (v1 v2: value) (rv1 rv2: rval).
    held x v1 /\ held x v2 /\ vcorr rn (wv x) true v1 rv1 /\ vcorr rn (wv x) true v2 rv2 ==>
    (enc v1 == enc v2 <==> rv1 == rv2)

/// An encoding of values as words that is one to one on the words the
/// heap can hold.
let enc_ok (c: comps) (enc: value -> U64.t) : prop =
  forall (v1 v2: value). c.r.storable v1 /\ c.r.storable v2 /\ enc v1 == enc v2 ==> v1 == v2

/// Every value the program holds stands for a reference value.
let held_named (#c: comps) (rn: renaming) (x: config c) : prop =
  forall (v: value). held x v ==> (exists (rv: rval). vcorr rn (wv x) true v rv)

/// **T1 with physical equality**: the witness of T1 also has physical
/// equality, of values and of words, at every point of the run.
let t1_phys (c: comps) (sty: style) : prop =
  components_ok c ==>
  (forall (n ny: nat) (es: list event).
     run_ok c sty n ny es /\ no_fail c n ny es ==>
     (exists (prog: list revent) (rn: nat -> renaming).
        transparent c n ny es prog rn /\
        (forall (i: nat). i <= L.length es ==>
           held_named (rn i) (at c n ny es i) /\
           phys_eq (rn i) (at c n ny es i) /\
           (forall (enc: value -> U64.t). enc_ok c enc ==> phys_words enc (rn i) (at c n ny es i)))))

/// ---------------------------------------------------------------------------
/// Values: a pointer the program holds targets a visible block
/// ---------------------------------------------------------------------------

let tvis (w: world) (v: value) : prop = forall (q: ptr). target w v == Some q ==> visible w q

let held_tvis (#c: comps) (x: config c) (v: value)
  : Lemma (requires held x v) (ensures tvis (wv x) v)
  = let w = wv x in
    let f (q: ptr) : Lemma (target w v == Some q ==> visible w q)
      = if ID.strong_excluded_middle (target w v == Some q) then begin
          if ID.strong_excluded_middle (L.memP v w.roots) then vis_root w v q
          else if ID.strong_excluded_middle
                    (exists (o i: nat). reachable w o /\ ptr_field w.maj o i /\ field w.maj o i == v) then
            eliminate exists (o i: nat). reachable w o /\ ptr_field w.maj o i /\ field w.maj o i == v
            with vis_field w (Major o) i q
          else
            eliminate exists (o i: nat). yreachable w o /\ ptr_field w.yng o i /\ field w.yng o i == v
            with vis_field w (Young o) i q
        end in
    C.forall_intro f

/// **Two values against two reference values.**
let phys_pair (rn: renaming) (w: world) (v1 v2: value) (rv1 rv2: rval)
  : Lemma (requires inj rn w /\ tvis w v1 /\ tvis w v2 /\ vcorr rn w true v1 rv1 /\ vcorr rn w true v2 rv2)
          (ensures v1 == v2 <==> rv1 == rv2)
  = TT.tv_unique rn w true v1 rv1;
    TT.tv_unique rn w true v2 rv2;
    match rv1, rv2 with
    | RPtr k1 d1, RPtr k2 d2 ->
      vcorr_ptr rn w true v1 k1 d1;
      vcorr_ptr rn w true v2 k2 d2;
      if ID.strong_excluded_middle (v1 == v2) then begin
        let q = Some?.v (rn k1) in
        assert (visible w q);
        assert (k1 == k2);
        assert (TT.mkp q d1 == TT.mkp q d2)
      end
    | _ -> ()

/// **Physical equality wherever the run corresponds to the reference.**
let phys_at (#c: comps) (rn: renaming) (x: config c) (r: rstore)
  : Lemma (requires scorr rn x r) (ensures phys_eq rn x)
  = scorr_eq rn x r;
    let f (v1 v2: value) (rv1 rv2: rval)
      : Lemma (held x v1 /\ held x v2 /\ vcorr rn (wv x) true v1 rv1 /\ vcorr rn (wv x) true v2 rv2 ==>
               (v1 == v2 <==> rv1 == rv2))
      = if ID.strong_excluded_middle (held x v1 /\ held x v2 /\ vcorr rn (wv x) true v1 rv1 /\ vcorr rn (wv x) true v2 rv2)
        then begin
          held_tvis x v1;
          held_tvis x v2;
          phys_pair rn (wv x) v1 v2 rv1 rv2
        end in
    C.forall_intro_4 f

/// ---------------------------------------------------------------------------
/// Every value the program holds stands for a reference value
/// ---------------------------------------------------------------------------

/// Where it comes from: a reference root, or a field of a reference object
/// in a visible block.
let named_by (rn: renaming) (w: world) (r: rstore) (v: value) (rv: rval) : prop =
  vcorr rn w true v rv /\
  (L.memP rv r.rroots \/
   (exists (k i: nat). Some? (r.objs k) /\ i < (Some?.v (r.objs k)).rsz /\ (Some?.v (r.objs k)).rf i == rv /\
                       (exists (p: ptr). rn k == Some p /\ visible w p)))

let root_named (rn: renaming) (w: world) (r: rstore) (v: value)
  : Lemma (requires roots_corr rn w r /\ L.memP v w.roots) (ensures exists (rv: rval). named_by rn w r v rv)
  = memP_idx v w.roots;
    eliminate exists (j: nat). j < L.length w.roots /\ L.index w.roots j == v
    with begin
      idx_memP r.rroots j;
      assert (named_by rn w r v (L.index r.rroots j))
    end

let field_named (rn: renaming) (w: world) (r: rstore) (p: ptr) (i: nat)
  : Lemma (requires cover rn w r /\ visible w p /\ pfield w p i)
          (ensures exists (rv: rval). named_by rn w r (fld w p i) rv)
  = eliminate exists (k: nat). rn k == Some p /\ Some? (r.objs k) /\ ocorr rn w p (Some?.v (r.objs k))
    with begin
      let ro = Some?.v (r.objs k) in
      assert (vcorr rn w (scannable ro.rtag) (fld w p i) (ro.rf i));
      assert (named_by rn w r (fld w p i) (ro.rf i))
    end

let held_named_by (#c: comps) (rn: renaming) (x: config c) (r: rstore) (v: value)
  : Lemma (requires scorr rn x r /\ held x v) (ensures exists (rv: rval). named_by rn (wv x) r v rv)
  = scorr_eq rn x r;
    let w = wv x in
    if ID.strong_excluded_middle (L.memP v w.roots) then root_named rn w r v
    else if ID.strong_excluded_middle
              (exists (o i: nat). reachable w o /\ ptr_field w.maj o i /\ field w.maj o i == v) then
      eliminate exists (o i: nat). reachable w o /\ ptr_field w.maj o i /\ field w.maj o i == v
      with field_named rn w r (Major o) i
    else
      eliminate exists (o i: nat). yreachable w o /\ ptr_field w.yng o i /\ field w.yng o i == v
      with field_named rn w r (Young o) i

let named_at (#c: comps) (rn: renaming) (x: config c) (r: rstore)
  : Lemma (requires scorr rn x r) (ensures held_named rn x)
  = let f (v: value) : Lemma (held x v ==> (exists (rv: rval). vcorr rn (wv x) true v rv))
      = if ID.strong_excluded_middle (held x v) then held_named_by rn x r v in
    C.forall_intro f

/// ---------------------------------------------------------------------------
/// Every reference integer is storable
/// ---------------------------------------------------------------------------

let wok (st: value -> bool) (rv: rval) : prop =
  match rv with RWord u -> st u == true | RPtr _ _ -> True

/// Every word of a root or of a field is storable, and every object has a
/// field.
let rints (st: value -> bool) (r: rstore) : prop =
  (forall (v: rval). L.memP v r.rroots ==> wok st v) /\
  (forall (k: nat). Some? (r.objs k) ==>
     (Some?.v (r.objs k)).rsz >= 1 /\
     (forall (i: nat). i < (Some?.v (r.objs k)).rsz ==> wok st ((Some?.v (r.objs k)).rf i)))

/// The words an event brings in are storable.
let evok (st: value -> bool) (re: revent) : prop =
  match re with
  | RAlloc _ _ vs -> forall (i: nat). i < L.length vs ==> wok st (L.index vs i)
  | RWrite _ _ v -> wok st v
  | RRoots rs -> forall (v: rval). L.memP v rs ==> wok st v
  | RRead _ _ -> True

let rints_init (st: value -> bool) : Lemma (rints st rinit) = ()

let rints_step (st: value -> bool) (r: rstore) (re: revent)
  : Lemma (requires rints st r /\ rok r re /\ evok st re) (ensures rints st (rstep r re))
  = match re with
    | RAlloc _ tag vs -> ()
    | RWrite k i v -> (match r.objs k with Some _ -> () | None -> ())
    | RRead k i -> (match r.objs k with Some _ -> () | None -> ())
    | RRoots rs -> ()

/// A value the run stores is storable, so the reference word it stands
/// for is.
let vword (st: value -> bool) (rn: renaming) (w: world) (scan: bool) (v: value) (rv: rval)
  : Lemma (requires vcorr rn w scan v rv /\ st v == true) (ensures wok st rv)
  = ()

let vlist_words (st: value -> bool) (rn: renaming) (w: world) (scan: bool) (vs: list value) (rvs: list rval)
                (i: nat{i < L.length rvs})
  : Lemma (requires vcorr_list rn w scan vs rvs /\ (forall (v: value). L.memP v vs ==> st v == true))
          (ensures wok st (L.index rvs i))
  = idx_memP vs i;
    assert (vcorr rn w scan (L.index vs i) (L.index rvs i))

let alloc_words (st: value -> bool) (rn: renaming) (w: world) (scan: bool) (vs: list value) (rvs: list rval)
  : Lemma (requires vcorr_list rn w scan vs rvs /\ (forall (v: value). L.memP v vs ==> st v == true))
          (ensures forall (i: nat). i < L.length rvs ==> wok st (L.index rvs i))
  = let f (i: nat) : Lemma (i < L.length rvs ==> wok st (L.index rvs i))
      = if i < L.length rvs then vlist_words st rn w scan vs rvs i in
    C.forall_intro f

let ev_words (c: comps) (rn: renaming) (w: world) (r: rstore) (e: event) (re: revent)
  : Lemma (requires ev_corr rn w r e re /\ mutator_ok_w c w e) (ensures evok c.r.storable re)
  = match e, re with
    | EAlloc _ tag vs, RAlloc _ _ rvs
    | EYoungAlloc _ tag vs, RAlloc _ _ rvs ->
      alloc_words c.r.storable rn w (scannable tag) vs rvs;
      assert (evok c.r.storable re)
    | ERoots vs, RRoots rvs ->
      let f (rv: rval) : Lemma (L.memP rv rvs ==> wok c.r.storable rv)
        = if ID.strong_excluded_middle (L.memP rv rvs) then begin
            memP_idx rv rvs;
            eliminate exists (j: nat). j < L.length rvs /\ L.index rvs j == rv
            with vlist_words c.r.storable rn w true vs rvs j
          end in
      C.forall_intro f;
      assert (evok c.r.storable re)
    | EWrite _ _ v, RWrite _ _ rv -> vword c.r.storable rn w (scannable (robj_of r (RWrite?.obj re)).rtag) v rv
    | _ -> ()

/// The event of the run that performed reference event `m`.
let event_of (c: comps) (sty: style) (n ny: nat) (es: list event) (prog: list revent) (rn: nat -> renaming) (m: nat)
  : Lemma (requires run_ok c sty n ny es /\ transparent c n ny es prog rn /\ m < L.length prog)
          (ensures rok (rat prog m) (rev_at prog m) /\ evok c.r.storable (rev_at prog m))
  = TRp.mc_hit es (L.length es) m;
    eliminate exists (i: nat). i < L.length es /\ is_mutator_event (ev es i) /\ mc es i == m
    with begin
      let x = at c n ny es i in
      assert (rok (rat prog (mc es i)) (rev_at prog (mc es i)) /\
              ev_corr (rn i) (wv x) (rat prog (mc es i)) (ev es i) (rev_at prog (mc es i)));
      assert (mutator_ok x (ev es i));
      ev_words c (rn i) (wv x) (rat prog m) (ev es i) (rev_at prog m)
    end

let rec rints_upto (c: comps) (sty: style) (n ny: nat) (es: list event) (prog: list revent) (rn: nat -> renaming) (m: nat)
  : Lemma (requires run_ok c sty n ny es /\ transparent c n ny es prog rn /\ m <= L.length prog)
          (ensures rints c.r.storable (rat prog m)) (decreases m)
  = if m = 0 then begin
      assert (take 0 prog == []);
      rints_init c.r.storable
    end
    else begin
      rints_upto c sty n ny es prog rn (m - 1);
      TRe.rat_succ prog (m - 1);
      event_of c sty n ny es prog rn (m - 1);
      rints_step c.r.storable (rat prog (m - 1)) (rev_at prog (m - 1))
    end

/// ---------------------------------------------------------------------------
/// Every value the program holds is storable
/// ---------------------------------------------------------------------------

/// A pointer resolves inside its block.
let resolve_in (h: mheap) (a o: nat)
  : Lemma (requires resolve h a == Some o /\ wz_of h o >= 1) (ensures is_block h o /\ o <= a /\ a < o + wz_of h o)
  = ()

/// A visible block has a field: its reference object has one.
let vis_wz (rn: renaming) (w: world) (r: rstore) (st: value -> bool) (p: ptr)
  : Lemma (requires cover rn w r /\ rints st r /\ visible w p) (ensures wz_of (ph w p) (pa p) >= 1)
  = eliminate exists (k: nat). rn k == Some p /\ Some? (r.objs k) /\ ocorr rn w p (Some?.v (r.objs k))
    with ()

let held_storable (#c: comps) (rn: renaming) (x: config c) (r: rstore) (v: value)
  : Lemma (requires faithful c.r /\ concl_point x /\ scorr rn x r /\ rints c.r.storable r /\ held x v)
          (ensures c.r.storable v == true)
  = scorr_eq rn x r;
    let w = wv x in
    vw_views x;
    held_tvis x v;
    match v with
    | VInt _ ->
      held_named_by rn x r v;
      eliminate exists (rv: rval). named_by rn w r v rv
      with ()
    | VPtr (Major a) ->
      assert (resolves_ok x v);
      eliminate exists (o: nat). resolve (mj x) a == Some o /\ in_use_c x o == true
      with begin
        assert (target w v == Some (Major o));
        vis_wz rn w r c.r.storable (Major o);
        resolve_in w.maj a o;
        assert (a + 1 < w.maj.size);
        assert (c.r.size_ok w.maj.size)
      end
    | VPtr (Young a) ->
      assert (resolves_ok x v);
      eliminate exists (o: nat). resolve w.yng a == Some o
      with begin
        resolve_in w.yng a o;
        assert (a + 1 < w.yng.size);
        assert (c.r.ysize_ok w.yng.size)
      end

/// **Words, from values**: an encoding one to one on storable values
/// keeps physical equality.
let words_at (#c: comps) (enc: value -> U64.t) (rn: renaming) (x: config c) (r: rstore)
  : Lemma (requires faithful c.r /\ concl_point x /\ scorr rn x r /\ rints c.r.storable r /\ enc_ok c enc)
          (ensures phys_words enc rn x)
  = phys_at rn x r;
    let f (v1 v2: value) (rv1 rv2: rval)
      : Lemma (held x v1 /\ held x v2 /\ vcorr rn (wv x) true v1 rv1 /\ vcorr rn (wv x) true v2 rv2 ==>
               (enc v1 == enc v2 <==> rv1 == rv2))
      = if ID.strong_excluded_middle (held x v1 /\ held x v2 /\ vcorr rn (wv x) true v1 rv1 /\ vcorr rn (wv x) true v2 rv2)
        then begin
          held_storable rn x r v1;
          held_storable rn x r v2
        end in
    C.forall_intro_4 f

/// ---------------------------------------------------------------------------
/// T1 with physical equality
/// ---------------------------------------------------------------------------

let point (c: comps) (sty: style) (n ny: nat) (es: list event) (prog: list revent) (rn: nat -> renaming) (i: nat)
  : Lemma (requires components_ok c /\ run_ok c sty n ny es /\ transparent c n ny es prog rn /\ i <= L.length es)
          (ensures held_named (rn i) (at c n ny es i) /\
                   phys_eq (rn i) (at c n ny es i) /\
                   (forall (enc: value -> U64.t). enc_ok c enc ==> phys_words enc (rn i) (at c n ny es i)))
  = let x = at c n ny es i in
    let r = rat prog (mc es i) in
    assert (scorr (rn i) x r);
    Co.gc_correct_ok c sty;
    assert (concl_point x);
    TRn.mc_mono es i (L.length es);
    rints_upto c sty n ny es prog rn (mc es i);
    named_at (rn i) x r;
    phys_at (rn i) x r;
    let f (enc: value -> U64.t) : Lemma (enc_ok c enc ==> phys_words enc (rn i) x)
      = if ID.strong_excluded_middle (enc_ok c enc) then words_at enc (rn i) x r in
    C.forall_intro f

let t1_phys_run (c: comps) (sty: style) (n ny: nat) (es: list event)
  : Lemma (requires components_ok c /\ run_ok c sty n ny es /\ no_fail c n ny es)
          (ensures exists (prog: list revent) (rn: nat -> renaming).
                     transparent c n ny es prog rn /\
                     (forall (i: nat). i <= L.length es ==>
                        held_named (rn i) (at c n ny es i) /\
                        phys_eq (rn i) (at c n ny es i) /\
                        (forall (enc: value -> U64.t). enc_ok c enc ==> phys_words enc (rn i) (at c n ny es i))))
  = TRp.t1_run2 c sty n ny es;
    eliminate exists (prog: list revent) (rn: nat -> renaming).
      transparent c n ny es prog rn /\
      (names_reachable prog ==> (forall (s j: nat). is_cycle es s j ==> stw_replay c sty n ny es s prog))
    with begin
      let f (i: nat) : Lemma (i <= L.length es ==>
                               held_named (rn i) (at c n ny es i) /\
                               phys_eq (rn i) (at c n ny es i) /\
                               (forall (enc: value -> U64.t). enc_ok c enc ==> phys_words enc (rn i) (at c n ny es i)))
        = if i <= L.length es then point c sty n ny es prog rn i in
      C.forall_intro f
    end

/// **T1 with physical equality**, for any components and either style.
let t1_phys_ok (c: comps) (sty: style) : Lemma (t1_phys c sty)
  = introduce components_ok c ==>
      (forall (n ny: nat) (es: list event).
         run_ok c sty n ny es /\ no_fail c n ny es ==>
         (exists (prog: list revent) (rn: nat -> renaming).
            transparent c n ny es prog rn /\
            (forall (i: nat). i <= L.length es ==>
               held_named (rn i) (at c n ny es i) /\
               phys_eq (rn i) (at c n ny es i) /\
               (forall (enc: value -> U64.t). enc_ok c enc ==> phys_words enc (rn i) (at c n ny es i)))))
    with introduce forall (n ny: nat) (es: list event).
              run_ok c sty n ny es /\ no_fail c n ny es ==>
              (exists (prog: list revent) (rn: nat -> renaming).
                 transparent c n ny es prog rn /\
                 (forall (i: nat). i <= L.length es ==>
                    held_named (rn i) (at c n ny es i) /\
                    phys_eq (rn i) (at c n ny es i) /\
                    (forall (enc: value -> U64.t). enc_ok c enc ==> phys_words enc (rn i) (at c n ny es i))))
    with introduce _ ==> _
    with t1_phys_run c sty n ny es

/// ---------------------------------------------------------------------------
/// The byte heap's words
/// ---------------------------------------------------------------------------

/// **The byte heap's encoding is one to one** on the words it can hold.
let byte_enc_ok (c: comps)
  : Lemma (requires c.r.storable == W.storable_w) (ensures enc_ok c W.concv)
  = let f (v1 v2: value) : Lemma (W.storable_w v1 /\ W.storable_w v2 /\ W.concv v1 == W.concv v2 ==> v1 == v2)
      = if W.storable_w v1 && W.storable_w v2 then begin
          W.absv_concv v1;
          W.absv_concv v2
        end in
    C.forall_intro_2 f

/// First-fit and pages: two words the program holds are equal exactly when
/// their reference values are.
let ff_words (_: unit) : Lemma (enc_ok GC.Spec.Top.FFComps.fc W.concv)
  = byte_enc_ok GC.Spec.Top.FFComps.fc

let pages_words (_: unit) : Lemma (enc_ok GC.Spec.Top.PagesComps.pc W.concv)
  = byte_enc_ok GC.Spec.Top.PagesComps.pc
