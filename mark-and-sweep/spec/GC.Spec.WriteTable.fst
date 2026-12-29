/// ---------------------------------------------------------------------------
/// GC.Spec.WriteTable - a major write and the remembered table, at any
/// fullness
/// ---------------------------------------------------------------------------
///
/// docs/fix2-fix3-design.md, Fix 2, §4 (plan 2A+), part (b).  The code's
/// barrier is to compare the table's count with its capacity only when it
/// must remember the slot.  A write that remembers nothing may then run with
/// the table full.  The step lemmas of the barrier ask for room at every
/// write (`n < Seq.length tv`):
///   - `CodeFFGlue.write_g` (first-fit);
///   - `CodePagesDup.write_tbl` (pages).
/// Here the same lemmas without that hypothesis (`write_g_any`,
/// `write_tbl_any`).  Their conclusions are the same but for the case where
/// the slot is remembered, which asks for the room there.  So for a write
/// that remembers nothing the conclusion is the original one, full table or
/// not.
///
/// The proof: the table predicate reads only the first `n` words
/// (`tbl_e_prefix`), so the original lemma is applied to the table with one
/// ghost word more, which has room, and the word is dropped again.

module GC.Spec.WriteTable

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.FFAlloc
open GC.Spec.Top.Run
module M = GC.Spec.Top.Heap
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module U64 = FStar.UInt64
module Seq = FStar.Seq
module MS = GC.Gen.MarkState
module SPI = GC.Spec.SweepPhase.Intrinsic
module CF = GC.Spec.Top.CodeFF
module CP = GC.Spec.Top.CodePages
module CR = GC.Spec.Top.CodeRun
module CM = GC.Spec.Top.CodeMinor
module FMi = GC.Spec.Top.CodeFFMinor
module Dup = GC.Spec.Top.CodeFFDup
module FWr = GC.Spec.Top.CodeFFWrite
module Gl = GC.Spec.Top.CodeFFGlue
module PD = GC.Spec.Top.CodePagesDup
module GBr = GC.Gen.Barrier

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// **The table predicate reads only the first `n` words.**
let tbl_e_prefix (tv tv': Seq.seq U64.t) (n: nat) (rem: list M.slot)
  : Lemma (requires Gl.tbl_e tv n rem /\ n <= Seq.length tv' /\
                    (forall (k: nat). k < n /\ k < Seq.length tv ==> Seq.index tv' k == Seq.index tv k))
          (ensures Gl.tbl_e tv' n rem)
  = eliminate exists (sl: list M.slot). Dup.tbl_d tv n sl rem
    with begin
      assert (CM.tbl_ok tv' n sl);
      assert (Dup.tbl_d tv' n sl rem)
    end

/// One ghost word more: there is room, and the table is the same.
let pad (tv: Seq.seq U64.t) : GTot (tv': Seq.seq U64.t{Seq.length tv' == Seq.length tv + 1}) =
  Seq.append tv (Seq.create 1 0UL)

let pad_tbl (tv: Seq.seq U64.t) (n: nat) (rem: list M.slot)
  : Lemma (requires Gl.tbl_e tv n rem) (ensures Gl.tbl_e (pad tv) n rem /\ n < Seq.length (pad tv))
  = Gl.tbl_e_len tv n rem;
    tbl_e_prefix tv (pad tv) n rem

/// The word dropped, nothing appended.
let unpad_tbl (tv: Seq.seq U64.t) (n: nat) (rem: list M.slot)
  : Lemma (requires Gl.tbl_e (pad tv) n rem /\ n <= Seq.length tv) (ensures Gl.tbl_e tv n rem)
  = tbl_e_prefix (pad tv) tv n rem

/// The word dropped, a slot appended below it.
let unpad_upd (tv: Seq.seq U64.t) (n: nat) (a: U64.t) (rem: list M.slot)
  : Lemma (requires n < Seq.length tv /\ Gl.tbl_e (Seq.upd (pad tv) n a) (n + 1) rem)
          (ensures Gl.tbl_e (Seq.upd tv n a) (n + 1) rem)
  = tbl_e_prefix (Seq.upd (pad tv) n a) (Seq.upd tv n a) (n + 1) rem

/// **First-fit: a major write, the table at any fullness.**
/// `CodeFFGlue.write_g` without `n < Seq.length tv`; the room is asked only
/// where the slot is remembered.
#push-options "--z3rlimit 40"
let write_g_any (sty: style) (es: list event) (o i: nat) (v: M.value) (tv: Seq.seq U64.t) (n: nat)
    (st: Seq.seq obj_addr) (ov: bool) (p: MS.mark_pos) (cap: nat)
  : Lemma (requires CF.good sty es /\ CR.allowed CF.fc sty (CF.xc es) (EWrite (M.Major o) i v) /\
                    FMi.rem_ok (CF.xc es) /\ Gl.tbl_e tv n (CF.xc es).w.crem /\
                    MS.mark_cache_ok (CF.hof (CF.xc es)) (gph (CF.xc es).ph) st ov p /\ Seq.length st <= cap)
          (ensures (let x = CF.xc es in
                    let g = CF.hof x in
                    pos o + 8 < heap_size /\ pos (o + 1 + i) < heap_size /\
                    (let a = hp (o + 1 + i) in
                     let dk = T.Marking? x.ph && scannable g (obj_of o) in
                     let es' = L.append es [EWrite (M.Major o) i v] in
                     let x' = CF.xc es' in
                     let rc = scannable g (obj_of o) && GBr.modify_records g a (concv v) in
                     U64.v a == U64.v (obj_of o) + 8 * i /\ CF.good sty es' /\
                     CF.hof x' == FWr.code_heap dk g st cap a (concv v) /\
                     CF.sof x' == CF.sof x /\ x'.ph == x.ph /\ x'.ms == x.ms /\ x'.w.cyng == x.w.cyng /\
                     FMi.rem_ok x' /\
                     MS.mark_cache_ok (CF.hof x') (gph x.ph) (FWr.code_stack dk g st cap a) (FWr.code_ov dk st ov cap) p /\
                     (~(T.Marking? x.ph) ==> SPI.same_heads g (CF.hof x')) /\
                     (rc /\ n < Seq.length tv ==> Gl.tbl_e (Seq.upd tv n a) (n + 1) x'.w.crem) /\
                     (not rc ==> Gl.tbl_e tv n x'.w.crem))))
  = let x = CF.xc es in
    let g = CF.hof x in
    Gl.tbl_e_len tv n x.w.crem;
    pad_tbl tv n x.w.crem;
    Gl.write_g sty es o i v (pad tv) n st ov p cap;
    let a = hp (o + 1 + i) in
    let x' = CF.xc (L.append es [EWrite (M.Major o) i v]) in
    if scannable g (obj_of o) && GBr.modify_records g a (concv v)
    then (if n < Seq.length tv then unpad_upd tv n a x'.w.crem)
    else unpad_tbl tv n x'.w.crem
#pop-options

/// **Pages: a major write's table, at any fullness.**
/// `CodePagesDup.write_tbl` without `n < Seq.length tv`, the same way.
#push-options "--z3rlimit 40"
let write_tbl_any (sty: style) (es: list event) (o i: nat) (v: M.value) (tv: Seq.seq U64.t) (n: nat)
  : Lemma (requires CP.good sty es /\ CR.allowed CP.pc sty (CP.xc es) (EWrite (M.Major o) i v) /\
                    CM.rem_ok (CP.xc es) /\ Gl.tbl_e tv n (CP.xc es).w.crem)
          (ensures (let x = CP.xc es in
                    let g = CP.hof x in
                    pos o + 8 < heap_size /\ pos (o + 1 + i) < heap_size /\
                    (let a = hp (o + 1 + i) in
                     let x' = step CP.pc x (EWrite (M.Major o) i v) in
                     let rc = scannable g (obj_of o) && GBr.modify_records g a (concv v) in
                     CM.slot_word (o, i) == a /\ CM.rem_ok x' /\
                     (rc /\ n < Seq.length tv ==> Gl.tbl_e (Seq.upd tv n a) (n + 1) x'.w.crem) /\
                     (not rc ==> Gl.tbl_e tv n x'.w.crem))))
  = let x = CP.xc es in
    let g = CP.hof x in
    Gl.tbl_e_len tv n x.w.crem;
    pad_tbl tv n x.w.crem;
    PD.write_tbl sty es o i v (pad tv) n;
    let a = hp (o + 1 + i) in
    let x' = step CP.pc x (EWrite (M.Major o) i v) in
    if scannable g (obj_of o) && GBr.modify_records g a (concv v)
    then (if n < Seq.length tv then unpad_upd tv n a x'.w.crem)
    else unpad_tbl tv n x'.w.crem
#pop-options
