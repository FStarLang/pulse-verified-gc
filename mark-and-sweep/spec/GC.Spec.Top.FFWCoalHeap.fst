/// ---------------------------------------------------------------------------
/// GC.Spec.Top.FFWCoalHeap - the heaps of the coalescing run, and the merge
/// ---------------------------------------------------------------------------
///
/// Design doc §18.18.  The heap part of `FFWCoal`: the model heap after the
/// merge (`mM`, one free block holding A's old words) and its
/// representability (`okM`); akhil's sweep step at a white block right
/// after the free block (`sweep_merge_step`, one header write); and, on the
/// bytes, the first-fit sweep at A giving `mM` (`sweep_merge`).

module GC.Spec.Top.FFWCoalHeap

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Top.Word
open GC.Spec.Top.Abs
open GC.Spec.Top.Low
open GC.Spec.Top.ByteRep
open GC.Spec.Top.Run
open GC.Spec.Top.RunFacts
open GC.Spec.Top.FFAlloc
open GC.Spec.Top.FFWWords
open GC.Spec.Top.FFWModel
open GC.Spec.Top.FFWState
open GC.Spec.Top.FFWOps
open GC.Spec.Top.FFWStep
open GC.Spec.Top.FFWRun
module M = GC.Spec.Top.Heap
module R = GC.Spec.Top.Rep
module T = GC.Spec.Top.Iface
module L = FStar.List.Tot
module U64 = FStar.UInt64
module FC = GC.Spec.Top.FFComps
module FWA = GC.Spec.Top.FFWAlloc
module FWS = GC.Spec.Top.FFWSweep
module FM0 = GC.Spec.Top.FFWMinor0
module FSw = GC.Spec.Top.FFSweep
module TM = GC.Spec.Top.ToyMark
module TC = GC.Spec.Top.ToyComps
module Y = GC.Spec.Top.Young
module FS = GC.Spec.FusedSweep
module FSI = GC.Spec.FusedSweep.Inv
module SPI = GC.Spec.SweepPhase.Intrinsic
module MK = GC.Spec.Top.FFWMark
module SS = GC.Spec.Top.FFWStart
module FSq = GC.Spec.Top.FFWSeq
module Header = GC.Lib.Header

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// ---------------------------------------------------------------------------
/// The heaps
/// ---------------------------------------------------------------------------

let i1 : M.value = FSq.i1
let stA : wst = FSq.st1     (* the free block of msize - 4 fields, A white above it *)

/// A's header word, white.
let hA : U64.t = enc_hdr ({ M.wz = 2; M.tag = 0; M.col = M.White })

/// **The heap after the merge**: one free block, A's old words in its
/// fields.  A's header word is read as the abstraction reads any word
/// (`absv`): the nursery's size is abstract (`GC.Gen.Base`), so whether
/// the word (2048) reads as an integer or a nursery offset is not fixed.
let mbM (w: nat) : M.value =
  if w = xA then absv hA
  else if w = xA + 1 || w = xA + 2 then i1
  else (mk st0).M.body w

let mM : M.mheap = { mk st0 with M.body = mbM }

let hA_storable (_: unit) : Lemma (storable_w (absv hA)) = absv_storable hA

let i1_storable (_: unit) : Lemma (storable_w i1)
  = base_facts (); zero_addr_above_2048 (); assert_norm (1 < pow2 64)

/// The merged heap has the initial heap's shape.
#push-options "--z3rlimit 40"
let mM_field (w: nat)
  : Lemma (requires ff_room)
          (ensures (R.field_word (mk st0) w ==> storable_w (mM.M.body w)) /\
                   (~(R.field_word (mk st0) w) ==> mM.M.body w == (mk st0).M.body w))
  = xs ();
    init_ok ();
    if w = xA || w = xA + 1 || w = xA + 2 then begin
      hA_storable (); i1_storable ();
      assert (M.covers (mk st0) 0 w)
    end
    else if FStar.IndefiniteDescription.strong_excluded_middle (R.field_word (mk st0) w) then
      brep_store (mk st0) w
#pop-options

let mM_shape (_: unit) : Lemma (requires ff_room) (ensures same_shape (mk st0) mM)
  = let m = mk st0 in
    assert (mM.M.size == m.M.size /\ mM.M.hd == m.M.hd);
    let blk (x: nat) : Lemma (M.is_block mM x == M.is_block m x /\ M.wz_of mM x == M.wz_of m x /\
                              M.tag_of mM x == M.tag_of m x)
      = () in
    FStar.Classical.forall_intro blk;
    let fw (w: nat) : Lemma ((R.field_word m w ==> storable_w (mM.M.body w)) /\
                             (~(R.field_word m w) ==> mM.M.body w == m.M.body w))
      = mM_field w in
    FStar.Classical.forall_intro fw;
    init_ok ();
    FStar.Classical.forall_intro (brep_tag m)

/// **The merged heap is representable.**
let okM (_: unit) : Lemma (requires ff_room) (ensures okm mM /\ brep_ok mM /\ R.canonical mM)
  = init_ok ();
    mM_shape ();
    same_shape_ok (mk st0) mM;
    okm_def mM

/// ---------------------------------------------------------------------------
/// The merge, on the bytes
/// ---------------------------------------------------------------------------

/// akhil's step at a white block right after the free block at 0: the free
/// block's header grows over it, nothing else is written.
#push-options "--z3rlimit 40"
let sweep_merge_step (g: heap) (fp: U64.t) (f o wz: nat)
  : Lemma (requires pos o + 8 < heap_size /\ o + wz < msize /\ wz >= 1 /\ o == f + 1 /\ f >= 1 /\
                    f + wz + 1 < pow2 54 /\ pos f < heap_size /\
                    getColor (read_word g (hp o)) == Header.White /\
                    U64.v (getWosize (read_word g (hp o))) == wz /\
                    U64.v (getWosize (read_word g (hp 0))) == f /\
                    U64.v (SPI.last_cell_behind g (pos o)) == base + 8 /\
                    SPI.frag_at g (pos o) == 0UL)
          (ensures (let c = FWS.cur o in
                    let st = SPI.state_at g c in
                    U64.v c + 8 < heap_size /\ FS.can_sweep g st /\
                    (let (g', fp', st') = FS.sweep_step g fp st in
                     g' == write_word g (hp 0) (FS.free_header (f + wz + 1)) /\ fp' == fp /\
                     U64.v st'.FS.cursor == pos (o + wz + 1))))
  = base_facts ();
    msize_pos (o + wz); msize_pos 1; msize_pos 0;
    FWS.cur_v o;
    U64.v_inj (FWS.cur o) (hp o);
    let t = SPI.last_cell_behind g (pos o) in
    U64.v_inj t (hp 1);
    hd_address_spec (t <: obj_addr);
    U64.v_inj (hd_address (t <: obj_addr)) (hp 0)
#pop-options

/// The words of the heap before and after the merge: the same, but for the
/// free block's header.
#push-options "--z3rlimit 40"
let merge_word (j: nat)
  : Lemma (requires ff_room /\ j < msize /\ j <> 0) (ensures cword mM j == cword (mk stA) j)
  = xs ();
    if j = xA then concv_absv hA else ()
#pop-options

let merge_head (_: unit)
  : Lemma (requires ff_room)
          (ensures sub msize 1 < pow2 54 /\ cword mM 0 == FS.free_header (sub msize 1))
  = xs ();
    base_facts ();
    msize_pos (sub msize 1);
    FWS.free_word (sub msize 1);
    FWA.enc_of (FS.free_header (sub msize 1)) (FWA.free_hdr (sub msize 1))

/// **The sweep at A merges it into the free block.**
#push-options "--z3rlimit 40"
let sweep_merge (h: heap) (s: ffst)
  : Lemma (requires ff_room /\ brepr (mk stA) h /\ okm (mk stA))
          (ensures (let (c', h', s', _) = FSw.ffstep (FWS.cur xA) h s in
                    c' == FWS.cur msize /\ s'.fp == s.fp /\ brepr mM h'))
  = let m = mk stA in
    let f = sub msize 4 in
    xs ();
    okm_def m;
    let g = gl h s in
    cabs_set_low h s.lo;
    assert (m.M.hd 0 == Some (FWA.free_hdr f));
    assert (FWA.head_ok m f);
    FWS.hdr_read g m xA;
    FWS.hdr_read g m 0;
    FWS.col_read (read_word g (hp xA)) Header.White;
    FWS.last_cell g m f xA;
    FWS.no_frag g m xA;
    FWS.head_bound m f;
    base_facts ();
    assert (f + 2 + 1 < pow2 54);
    assert (xA == f + 1 /\ f >= 1 /\ xA + 2 < msize);
    sweep_merge_step g s.fp f xA 2;
    okM ();
    merge_head ();
    FStar.Classical.forall_intro (FStar.Classical.move_requires merge_word);
    write1_repr g m mM 0 (FS.free_header (sub msize 1));
    FWS.cur_v msize;
    let (c', _, _, _) = FSw.ffstep (FWS.cur xA) h s in
    U64.v_inj c' (FWS.cur msize)
#pop-options
