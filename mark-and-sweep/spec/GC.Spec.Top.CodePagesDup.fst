/// ---------------------------------------------------------------------------
/// GC.Spec.Top.CodePagesDup - the pages remembered set as C's table, with
/// repeats
/// ---------------------------------------------------------------------------
///
/// Design doc §18, the pages marking step (§18.15).  The pages barrier, as
/// akhil builds his (`GB.modify_records`) and as C's `caml_ref_table` is
/// filled, appends a slot whenever the new value is young and the old one
/// is not; the model (`ByteBarrier.remember`) remembers it once.  As for
/// first-fit (`CodeFFDup`), the table is `CodeFFGlue.tbl_e`: its first `n`
/// entries are the words of a list of slots whose first occurrences are the
/// model's set.  Here, at a configuration of the pages code's run
/// (`CodePages`):
///   - the collection's roots built from the table (`rsd`): the model's
///     roots with repeats inserted (`rep_tbl`), with the same members
///     (`rsd_mem`), and the same young roots first (`prefix_same`);
///   - the table with repeats is sound and covers for the phase's free
///     (`tbl_sound_d`, `tbl_covers_d`) and holds field addresses;
///   - a major write: the slot appended exactly when akhil's barrier says
///     (`write_tbl`), every remembered slot still a scannable field of a
///     kept block (`write_rem`);
///   - the events that leave the remembered set, the mark's slices among
///     them (`rem_leave3`).

module GC.Spec.Top.CodePagesDup

open FStar.Seq
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.Base
open GC.Gen.MinorHeap
open GC.Gen.RefTable
open GC.Spec.Pages.Inv
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Low
open GC.Spec.Top.ByteFacts
open GC.Spec.Top.PagesAlloc
open GC.Spec.Top.Run
module M = GC.Spec.Top.Heap
module R = GC.Spec.Top.Rep
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module U64 = FStar.UInt64
module P = GC.Spec.Pages.Promote
module Y = GC.Spec.Top.Young
module LV = GC.Spec.Top.PagesLive
module BM = GC.Spec.Top.ByteMark
module BB = GC.Spec.Top.ByteBarrier
module CG = GC.Spec.Top.CodeGuard
module CR = GC.Spec.Top.CodeRun
module CP = GC.Spec.Top.CodePages
module CM = GC.Spec.Top.CodeMinor
module RI = GC.Spec.Top.RInv
module FMi = GC.Spec.Top.CodeFFMinor
module Dup = GC.Spec.Top.CodeFFDup
module Gl = GC.Spec.Top.CodeFFGlue
module Rp = GC.Spec.Top.FFRepeat
module GP = GC.Gen.Promote
module GBr = GC.Gen.Barrier

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

let pc : comps = CP.pc

/// ---------------------------------------------------------------------------
/// The roots built from the table
/// ---------------------------------------------------------------------------

/// A remembered slot's young word resolves in the nursery.
#push-options "--z3rlimit 40"
let young_res (sty: style) (es: list event) (o i: nat) (w: U64.t)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ L.memP (o, i) (CP.xc es).w.crem /\
                    pos (o + 1 + i) < heap_size /\ w == read_word (CP.hof (CP.xc es)) (hp (o + 1 + i)))
          (ensures is_young_w w ==> Some? (M.resolve (Y.ycabs (CP.xc es).w.cyng) ((U64.v w - 8) / 8)))
  = CM.slot_facts sty es o i;
    if is_young_w w then CG.young_word_of w
#pop-options

/// One entry of the induction, as `CodeMinor.yrem_one`.
#push-options "--fuel 1 --ifuel 1 --z3rlimit 40"
let yrem_one (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot) (k: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem /\ k < n)
          (ensures (let x = CP.xc es in
                    let g = CP.hof x in
                    let y = Y.ycabs x.w.cyng in
                    k < Seq.length tv /\
                    CM.yrem_tbl g tv k n == Seq.append (CM.ysel (CM.rd g (Seq.index tv k))) (CM.yrem_tbl g tv (k + 1) n) /\
                    LV.yrem (cabs g) y (CP.ldrop k sl) ==
                    Seq.append (CM.ysel (CM.rd g (Seq.index tv k))) (LV.yrem (cabs g) y (CP.ldrop (k + 1) sl))))
  = let x = CP.xc es in
    let g = CP.hof x in
    let y = Y.ycabs x.w.cyng in
    CP.ldrop_cons k sl;
    let o = fst (L.index sl k) in
    let i = snd (L.index sl k) in
    assert (L.index sl k == (o, i));
    L.lemma_index_memP sl k;
    Dup.sl_rem tv n sl x.w.crem (o, i);
    CM.slot_facts sty es o i;
    CM.yrem_tbl_step g tv k n;
    CM.yrem_cons (cabs g) y o i (CP.ldrop (k + 1) sl);
    let w = read_word g (hp (o + 1 + i)) in
    assert (CM.rd g (Seq.index tv k) == w);
    young_res sty es o i w;
    CM.yword_sel y w
#pop-options

let rec yrem_from (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot) (k: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem /\ k <= n)
          (ensures CM.yrem_tbl (CP.hof (CP.xc es)) tv k n ==
                   LV.yrem (cabs (CP.hof (CP.xc es))) (Y.ycabs (CP.xc es).w.cyng) (CP.ldrop k sl))
          (decreases (n - k))
  = let x = CP.xc es in
    if k = n then begin
      CP.ldrop_all sl;
      CM.yrem_tbl_end (CP.hof x) tv n;
      CM.yrem_nil (cabs (CP.hof x)) (Y.ycabs x.w.cyng)
    end
    else begin
      yrem_one sty es tv n sl k;
      yrem_from sty es tv n sl (k + 1)
    end

/// The roots the code builds from the table with repeats.
let rsd (x: config pc) (tv: seq U64.t) (n: nat) : GTot (seq U64.t) =
  Seq.append (LV.yroots (Y.ycabs x.w.cyng) x.w.croots) (CM.ypre_tbl (CP.hof x) tv n)

/// **They have the members of the model's roots.**
let rsd_mem (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot) (u: U64.t)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem)
          (ensures Seq.mem u (rsd (CP.xc es) tv n) <==> Seq.mem u (CM.mroots (CP.xc es)))
  = let x = CP.xc es in
    let g = CP.hof x in
    let y = Y.ycabs x.w.cyng in
    yrem_from sty es tv n sl 0;
    CP.ldrop_zero sl;
    CM.ypre_tbl_eq g tv n;
    Dup.yrem_dds (cabs g) y sl u;
    Seq.lemma_mem_append (LV.yroots y x.w.croots) (CM.ypre_tbl g tv n);
    Seq.lemma_mem_append (LV.yroots y x.w.croots) (LV.yrem (cabs g) y x.w.crem)

/// The roots, as the slots with repeats; the model's, as the slots once.
let rsd_eq (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem)
          (ensures (let x = CP.xc es in
                    rsd x tv n == Seq.append (LV.yroots (Y.ycabs x.w.cyng) x.w.croots)
                                             (LV.yrem (cabs (CP.hof x)) (Y.ycabs x.w.cyng) sl) /\
                    CM.mroots x == Seq.append (LV.yroots (Y.ycabs x.w.cyng) x.w.croots)
                                              (LV.yrem (cabs (CP.hof x)) (Y.ycabs x.w.cyng) (Dup.dds sl))))
  = yrem_from sty es tv n sl 0;
    CP.ldrop_zero sl;
    CM.ypre_tbl_eq (CP.hof (CP.xc es)) tv n

/// **The roots are the model's with repeats inserted.**
let rep_tbl (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot)
  : Ghost (Rp.rep (rsd (CP.xc es) tv n) (CM.mroots (CP.xc es)))
          (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem)
          (ensures fun _ -> True)
  = let x = CP.xc es in
    rsd_eq sty es tv n sl;
    let r = Dup.rep_slots (cabs (CP.hof x)) (Y.ycabs x.w.cyng) (LV.yroots (Y.ycabs x.w.cyng) x.w.croots) sl in
    Dup.cast r (rsd x tv n) (CM.mroots x)

/// The roots and the model's start with the same young roots.
let prefix_same (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot) (i: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem /\
                    i < Seq.length (LV.yroots (Y.ycabs (CP.xc es).w.cyng) (CP.xc es).w.croots))
          (ensures i < Seq.length (rsd (CP.xc es) tv n) /\ i < Seq.length (CM.mroots (CP.xc es)) /\
                   Seq.index (rsd (CP.xc es) tv n) i == Seq.index (CM.mroots (CP.xc es)) i)
  = let x = CP.xc es in
    let y = Y.ycabs x.w.cyng in
    rsd_eq sty es tv n sl;
    Seq.lemma_index_app1 (LV.yroots y x.w.croots) (LV.yrem (cabs (CP.hof x)) y sl) i;
    Seq.lemma_index_app1 (LV.yroots y x.w.croots) (LV.yrem (cabs (CP.hof x)) y (Dup.dds sl)) i

/// ---------------------------------------------------------------------------
/// What the Pulse collection asks of the table
/// ---------------------------------------------------------------------------

/// One entry: a remembered slot's field address.
#push-options "--fuel 1 --ifuel 1 --z3rlimit 40"
let entry_facts (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot) (k: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem /\ k < n)
          (ensures (let x = CP.xc es in
                    let g = CP.hof x in
                    let addr = U64.v (Seq.index tv k) in
                    addr < heap_size /\ addr % 8 == 0 /\
                    (exists (obj: obj_addr) (j: nat).
                       is_block g obj /\ not ((CM.mtal x).P.free g obj) /\ scannable g obj /\
                       j < U64.v (wosize_of_object obj g) /\ addr == U64.v obj + j * 8)))
  = let x = CP.xc es in
    let o = fst (L.index sl k) in
    let i = snd (L.index sl k) in
    assert (L.index sl k == (o, i));
    L.lemma_index_memP sl k;
    Dup.sl_rem tv n sl x.w.crem (o, i);
    CM.slot_facts sty es o i;
    assert (Seq.index tv k == CM.slot_word (o, i));
    pos_aligned (o + 1 + i);
    let obj : obj_addr = obj_of o in
    assert (U64.v (Seq.index tv k) == U64.v obj + i * 8)
#pop-options

/// **The table with repeats is sound** for the phase's allocator.
let tbl_sound_d (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem)
          (ensures ref_table_sound_with (CM.mtal (CP.xc es)).P.free (CP.hof (CP.xc es)) tv n)
  = let one (k: nat)
      : Lemma (k < n ==>
               (let x = CP.xc es in
                let addr = U64.v (Seq.index tv k) in
                addr < heap_size /\ addr % 8 == 0 /\
                (exists (obj: obj_addr) (j: nat).
                   is_block (CP.hof x) obj /\ not ((CM.mtal x).P.free (CP.hof x) obj) /\
                   scannable (CP.hof x) obj /\
                   j < U64.v (wosize_of_object obj (CP.hof x)) /\ addr == U64.v obj + j * 8)))
      = if k < n then entry_facts sty es tv n sl k in
    FStar.Classical.forall_intro one

/// The table's entries are field addresses of the heap.
let tbl_addrs_d (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot) (k: nat)
  : Lemma (requires CP.good sty es /\ CM.rem_ok (CP.xc es) /\ Dup.tbl_d tv n sl (CP.xc es).w.crem /\ k < n)
          (ensures k < Seq.length tv /\ U64.v (Seq.index tv k) % 8 == 0 /\ U64.v (Seq.index tv k) < heap_size)
  = entry_facts sty es tv n sl k

/// A young field of a block in use is a remembered slot, at its address.
#push-options "--fuel 0 --ifuel 1 --z3rlimit 40"
let field_rem (sty: style) (es: list event) (obj: obj_addr) (j: nat)
  : Lemma (requires CP.good sty es /\
                    is_block (CP.hof (CP.xc es)) obj /\
                    not ((CM.mtal (CP.xc es)).P.free (CP.hof (CP.xc es)) obj) /\
                    scannable (CP.hof (CP.xc es)) obj /\
                    j < U64.v (wosize_of_object obj (CP.hof (CP.xc es))) /\
                    U64.v obj + j * 8 + 8 <= heap_size /\
                    GP.is_minor_pointer (to_minor_offset (read_word (CP.hof (CP.xc es)) (U64.uint_to_t (U64.v obj + j * 8)))))
          (ensures L.memP (maddr obj, j) (CP.xc es).w.crem /\
                   U64.v (CM.slot_word (maddr obj, j)) == U64.v obj + j * 8)
  = let x = CP.xc es in
    let g = CP.hof x in
    CM.nonfree_live sty es obj;
    let o = maddr obj in
    CM.hdr_facts g o;
    assert (M.ptr_field (cabs g) o j);
    CM.field_word g o j;
    BB.fword_addr o j;
    CM.slot_word_hp o j;
    U64.v_inj (hp (o + 1 + j)) (U64.uint_to_t (U64.v obj + j * 8));
    let w = read_word g (hp (o + 1 + j)) in
    CM.minor_ptr_young w;
    CG.young_word_of w;
    let a = (U64.v w - 8) / 8 in
    assert (M.field (mj x) o j == M.VPtr (M.Young a));
    CM.young_rem sty es o j a
#pop-options

/// One covered field.
#push-options "--fuel 0 --ifuel 1 --z3rlimit 40"
let covers_one_d (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot) (obj: obj_addr) (j: nat)
  : Lemma (requires CP.good sty es /\ Dup.tbl_d tv n sl (CP.xc es).w.crem /\
                    is_block (CP.hof (CP.xc es)) obj /\
                    not ((CM.mtal (CP.xc es)).P.free (CP.hof (CP.xc es)) obj) /\
                    scannable (CP.hof (CP.xc es)) obj /\
                    j < U64.v (wosize_of_object obj (CP.hof (CP.xc es))) /\
                    U64.v obj + j * 8 + 8 <= heap_size /\
                    GP.is_minor_pointer (to_minor_offset (read_word (CP.hof (CP.xc es)) (U64.uint_to_t (U64.v obj + j * 8)))))
          (ensures exists (k: nat). k < n /\ U64.v (Seq.index tv k) == U64.v obj + j * 8)
  = let x = CP.xc es in
    field_rem sty es obj j;
    Dup.mem_iff (maddr obj, j) x.w.crem;
    Dup.mem_iff (maddr obj, j) sl;
    Dup.tbl_d_mem tv n sl x.w.crem (maddr obj, j);
    CM.memP_idx sl (maddr obj, j)
#pop-options

/// **The table with repeats covers** every young pointer of a block in use.
let tbl_covers_d (sty: style) (es: list event) (tv: seq U64.t) (n: nat) (sl: list M.slot)
  : Lemma (requires CP.good sty es /\ Dup.tbl_d tv n sl (CP.xc es).w.crem)
          (ensures ref_table_covers_with (CM.mtal (CP.xc es)).P.free (CP.hof (CP.xc es)) tv n)
  = let x = CP.xc es in
    let g = CP.hof x in
    FStar.Classical.forall_intro_2 CM.fld_aligned;
    let one (obj: obj_addr) (j: nat)
      : Lemma (is_block g obj /\ not ((CM.mtal x).P.free g obj) /\ scannable g obj /\
               j < U64.v (wosize_of_object obj g) /\ U64.v obj + j * 8 + 8 <= heap_size /\
               GP.is_minor_pointer (to_minor_offset (read_word g (U64.uint_to_t (U64.v obj + j * 8)))) ==>
               (exists (k: nat). k < n /\ U64.v (Seq.index tv k) == U64.v obj + j * 8))
      = FStar.Classical.move_requires (covers_one_d sty es tv n sl obj) j in
    FStar.Classical.forall_intro_2 one

/// ---------------------------------------------------------------------------
/// The barrier's table
/// ---------------------------------------------------------------------------

/// The block a major write goes to: kept before and after, one the program
/// may use, with its size and tag.
#push-options "--z3rlimit 40"
let write_block (sty: style) (es: list event) (o i: nat) (v: M.value)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EWrite (M.Major o) i v))
          (ensures (let x = CP.xc es in
                    let x' = step pc x (EWrite (M.Major o) i v) in
                    kept x o /\ kept x' o /\ M.is_block (mj x) o /\ i < M.wz_of (mj x) o /\
                    M.is_block (mj x') o /\ M.wz_of (mj x') o == M.wz_of (mj x) o /\
                    M.tag_of (mj x') o == M.tag_of (mj x) o /\ M.tag_of (mj x) o <> M.closure_tag /\
                    T.live_target pa x.ph (CP.sof x) (CP.hof x) (mj x) o /\ R.heq (mj x) (cabs (CP.hof x))))
  = let x = CP.xc es in
    CP.components ();
    CR.step_facts pc sty msize ywords es (EWrite (M.Major o) i v);
    vw_views x;
    RI.reach_kept x (vw x) o;
    RI.kept_live_target x (vw x) o
#pop-options

/// **A major write**: the slot is remembered as the model's barrier does
/// (`ByteBarrier.remember`: once, at the back), and every remembered slot is
/// still a scannable field of a kept block.
#push-options "--fuel 2 --z3rlimit 40"
let write_rem (sty: style) (es: list event) (o i: nat) (v: M.value)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EWrite (M.Major o) i v) /\ CM.rem_ok (CP.xc es))
          (ensures (let x = CP.xc es in
                    let x' = step pc x (EWrite (M.Major o) i v) in
                    x'.w.crem == BB.remember (CP.hof x) x.w.crem o i v /\ CM.rem_ok x'))
  = let x = CP.xc es in
    let e = EWrite (M.Major o) i v in
    let x' = step pc x e in
    let g = CP.hof x in
    write_block sty es o i v;
    CM.rem_keep sty es e;
    assert (x'.w.crem == BB.remember g x.w.crem o i v);
    let one (o' j: nat) : Lemma (L.memP (o', j) x'.w.crem ==> kept x' o' /\ M.ptr_field (mj x') o' j)
      = if T.young_slot (cabs g) o i v && not (L.mem (o, i) x.w.crem)
        then L.append_memP x.w.crem [(o, i)] (o', j) in
    FStar.Classical.forall_intro_2 one
#pop-options

/// **akhil's barrier's answer and the model's remembered set** (U3), as
/// `CodeFFMinor.records_agree`.
#push-options "--z3rlimit 40"
let records_agree (sty: style) (es: list event) (o i: nat) (v: M.value)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EWrite (M.Major o) i v) /\ CM.rem_ok (CP.xc es) /\
                    M.scannable (M.tag_of (mj (CP.xc es)) o))
          (ensures (let x = CP.xc es in
                    let g = CP.hof x in
                    pos (o + 1 + i) < heap_size /\
                    (let a = hp (o + 1 + i) in
                     let rem' = BB.remember g x.w.crem o i v in
                     (GBr.modify_records g a (concv v) == false ==> rem' == x.w.crem) /\
                     (GBr.modify_records g a (concv v) == true ==>
                        (L.mem (o, i) x.w.crem ==> rem' == x.w.crem) /\
                        (~(L.mem (o, i) x.w.crem) ==> rem' == L.append x.w.crem [(o, i)])))))
  = let x = CP.xc es in
    let g = CP.hof x in
    write_block sty es o i v;
    assert (M.is_block (cabs g) o /\ i < M.wz_of (cabs g) o /\ M.scannable (M.tag_of (cabs g) o));
    CM.field_word g o i;
    let a = hp (o + 1 + i) in
    let old = read_word g a in
    FMi.young_eq (concv v);
    FMi.young_eq old;
    CM.young_concv v;
    if is_young_w old then begin
      CG.young_word_of old;
      let b = (U64.v old - 8) / 8 in
      assert (M.field (mj x) o i == M.VPtr (M.Young b));
      CM.young_rem sty es o i b;
      L.mem_memP (o, i) x.w.crem
    end
#pop-options

/// **A major write's table**: the slot appended exactly when the block is
/// scannable and akhil's barrier says to remember it.
#push-options "--z3rlimit 40"
let write_tbl (sty: style) (es: list event) (o i: nat) (v: M.value) (tv: seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) (EWrite (M.Major o) i v) /\
                    CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem /\ n < Seq.length tv)
          (ensures (let x = CP.xc es in
                    let g = CP.hof x in
                    pos o + 8 < heap_size /\ pos (o + 1 + i) < heap_size /\
                    (let a = hp (o + 1 + i) in
                     let x' = step pc x (EWrite (M.Major o) i v) in
                     let rc = scannable g (obj_of o) && GBr.modify_records g a (concv v) in
                     CM.slot_word (o, i) == a /\ CM.rem_ok x' /\
                     (rc ==> Gl.tbl_e (Seq.upd tv n a) (n + 1) x'.w.crem) /\
                     (not rc ==> Gl.tbl_e tv n x'.w.crem))))
  = let x = CP.xc es in
    let g = CP.hof x in
    write_block sty es o i v;
    GC.Spec.Top.CodeFFWrite.blk_facts g o i;
    CM.slot_word_hp o i;
    write_rem sty es o i v;
    if scannable g (obj_of o) then begin
      records_agree sty es o i v;
      Gl.tbl_e_snoc tv n x.w.crem (o, i)
    end
#pop-options

/// ---------------------------------------------------------------------------
/// The events that leave the remembered set
/// ---------------------------------------------------------------------------

/// The events of `CodeMinor.leaves_rem`, and the mark's slices.
let leaves3 (e: event) : bool =
  match e with
  | ESweep | EEnd | EHandover | ESlice _ | ERoots _ | ERead _ _ | EYoungAlloc _ _ _ | EWrite (M.Young _) _ _ -> true
  | _ -> false

let rem_leave3 (sty: style) (es: list event) (e: event)
  : Lemma (requires CP.good sty es /\ CR.allowed pc sty (CP.xc es) e /\ CM.rem_ok (CP.xc es) /\ leaves3 e)
          (ensures CM.rem_ok (step pc (CP.xc es) e) /\ (step pc (CP.xc es) e).w.crem == (CP.xc es).w.crem)
  = CM.rem_keep sty es e

/// `EStart` comes right after a collection, with no slot remembered: none
/// after either.
let rem_start (sty: style) (es: list event)
  : Lemma (requires (CP.xc es).w.crem == [])
          (ensures CM.rem_ok (step pc (CP.xc es) EStart) /\ (step pc (CP.xc es) EStart).w.crem == [])
  = CM.rem_nil (step pc (CP.xc es) EStart)
