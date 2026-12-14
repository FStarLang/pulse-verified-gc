(*
   Pulse GC (Generational) - weak arrays

   The two collector passes over OCaml 4.14's ephemerons (weak arrays), as
   GC.Gen.Ephe.Defs specifies them:

   - clean_ephemerons: between the end of marking and the sweep, unlink the
     white ephemerons from the list at `*head` (4.14's caml_ephe_list_head)
     and, in the others, set every field naming a white block to
     caml_ephe_none (4.14's Phase_clean);
   - fix_young_keys: after a minor collection, give each remembered key slot
     (4.14's Caml_state->ephe_ref_table) the forwarded address of its
     nursery target, or caml_ephe_none if the target was not promoted.

   Each computes exactly its specification (`GC.Gen.Ephe.Defs.clean`,
   `fix_slots`) on any heap: every address is checked before it is used, and
   the list walk is bounded by `fuel`.  What they do to a well-formed list,
   and that they keep the collector's state, is GC.Gen.Ephe.
*)

module GC.Gen.Impl.Ephe

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo
module R = Pulse.Lib.Reference
module SZ = FStar.SizeT
module U64 = FStar.UInt64
module Seq = FStar.Seq
module ML = FStar.Math.Lemmas

open GC.Spec.Base
open GC.Impl.Heap
open GC.Impl.Object
open GC.Gen.ForwardingArray
module SpecHeap = GC.Spec.Heap
module SpecObject = GC.Spec.Object
module SpecFields = GC.Spec.Fields
module GBase = GC.Gen.Base
module MH = GC.Gen.Impl.MinorHeap
module Promote = GC.Gen.Impl.Promote
module GB = GC.Gen.Barrier
module PromoteSpec = GC.Gen.Promote
module E = GC.Gen.Ephe.Defs
// Extraction is rooted at this module (generational/Makefile), which loads
// the barrier and, through it, every other entry module.
module Barrier = GC.Gen.Impl.Barrier

/// ---------------------------------------------------------------------------
/// Reading a header
/// ---------------------------------------------------------------------------

let white_rt (g: heap_state) (x: obj_addr) (hdr: U64.t)
  : Lemma (requires hdr == SpecHeap.read_word g (SpecHeap.hd_address x))
          (ensures is_white hdr == SpecObject.is_white x g)
  = getColor_eq hdr;
    SpecObject.color_of_object_spec x g;
    SpecObject.is_white_iff x g

#push-options "--z3rlimit 20"
let resolve_rt (g: heap_state) (v: obj_addr) (hdr: U64.t)
  : Lemma (requires hdr == SpecHeap.read_word g (SpecHeap.hd_address v))
          (ensures (let wz = getWosize hdr in
                    let off = U64.v wz * U64.v mword in
                    if getTag hdr = infix_tag && U64.v v >= off + U64.v mword
                    then (U64.v v - off < heap_size /\
                          (U64.v v - off) % U64.v mword == 0 /\
                          U64.v (SpecObject.resolve_object v g) == U64.v v - off)
                    else SpecObject.resolve_object v g == v))
  = getTag_eq hdr;
    getWosize_eq hdr;
    SpecObject.tag_of_object_spec v g;
    SpecObject.wosize_of_object_spec v g;
    SpecObject.is_infix_spec v g;
    SpecObject.parent_closure_addr_nat_spec v g;
    SpecObject.infix_tag_val ();
    let wz = getWosize hdr in
    let off = U64.v wz * U64.v mword in
    ML.multiple_modulo_lemma (U64.v wz) (U64.v mword);
    if getTag hdr = infix_tag && U64.v v >= off + U64.v mword then begin
      ML.lemma_mod_sub_distr (U64.v v) off (U64.v mword);
      SpecObject.resolve_infix_spec v g
    end else if getTag hdr = infix_tag then
      SpecObject.resolve_infix_invalid_parent v g
    else
      SpecObject.resolve_non_infix v g
#pop-options

let offset_fits (wz: wosize)
  : Lemma (U64.v wz * U64.v mword + U64.v mword < pow2 64)
  = assert_norm (pow2 54 * 8 < pow2 64)

/// The header address of the closure an infix pointer `v` points into.
let parent_hdr_ok (g: heap_state) (v: obj_addr) (hdr off: U64.t)
  : Lemma (requires hdr == SpecHeap.read_word g (SpecHeap.hd_address v) /\
                    U64.v off == U64.v (getWosize hdr) * U64.v mword /\
                    getTag hdr = infix_tag /\
                    U64.v v >= U64.v off + U64.v mword)
          (ensures U64.v v - U64.v off - U64.v mword < heap_size /\
                   (U64.v v - U64.v off - U64.v mword) % U64.v mword == 0 /\
                   U64.v (SpecObject.resolve_object v g) == U64.v v - U64.v off /\
                   U64.v (SpecHeap.hd_address (SpecObject.resolve_object v g)) ==
                     U64.v v - U64.v off - U64.v mword)
  = resolve_rt g v hdr;
    SpecHeap.hd_address_spec (SpecObject.resolve_object v g);
    ML.lemma_mod_sub (U64.v v - U64.v off) (U64.v mword) 1

let dead_target_ptr (g: heap_state) (v: obj_addr)
  : Lemma (requires SpecFields.is_pointer v)
          (ensures E.dead_target g v == SpecObject.is_white (SpecObject.resolve_object v g) g)
  = ()

let dead_target_nonptr (g: heap_state) (v: U64.t)
  : Lemma (requires ~(SpecFields.is_pointer v)) (ensures E.dead_target g v == false)
  = ()

/// `resolve_rt`, with the offset computed.
let resolve_off (g: heap_state) (v: obj_addr) (hdr off: U64.t)
  : Lemma (requires hdr == SpecHeap.read_word g (SpecHeap.hd_address v) /\
                    U64.v off == U64.v (getWosize hdr) * U64.v mword)
          (ensures (getTag hdr = infix_tag && U64.v v >= U64.v off + U64.v mword) \/
                   SpecObject.resolve_object v g == v)
  = resolve_rt g v hdr

/// **Does `v` name a white block** (`E.dead_target`): a major pointer whose
/// target, resolved through an infix header, is white.
fn dead_target (heap: heap_t) (v: U64.t)
  requires is_heap heap 's
  returns b: bool
  ensures is_heap heap 's ** pure (b == E.dead_target 's v)
{
  let isp = GC.Impl.Fields.is_pointer v;
  if isp {
    let vo : obj_addr = v;
    dead_target_ptr 's vo;
    let hd : hp_addr = U64.sub v mword;
    SpecHeap.hd_address_spec vo;
    let hdr = read_word heap hd;
    let t = getTag hdr;
    let wz = getWosize hdr;
    offset_fits wz;
    let off = U64.mul wz mword;
    resolve_off 's vo hdr off;
    if (t = infix_tag && U64.gte v (U64.add off mword)) {
      parent_hdr_ok 's vo hdr off;
      let phd : hp_addr = U64.sub (U64.sub v off) mword;
      let phdr = read_word heap phd;
      white_rt 's (SpecObject.resolve_object vo 's) phdr;
      is_white phdr
    } else {
      white_rt 's vo hdr;
      is_white hdr
    }
  } else {
    dead_target_nonptr 's v;
    false
  }
}

/// ---------------------------------------------------------------------------
/// The clean
/// ---------------------------------------------------------------------------

let clear_from_unfold (none: U64.t) (g: heap_state) (x: obj_addr) (i n: nat)
  : Lemma (E.clear_from none g x i n ==
           (if i >= n then g
            else let p = U64.v x + i * 8 in
              if p + 8 > heap_size then g
              else
                let a : hp_addr = U64.uint_to_t p in
                let g' = if E.dead_target g (SpecHeap.read_word g a) then SpecHeap.write_word g a none else g in
                E.clear_from none g' x (i + 1) n))
  = ()

let big_index (x: obj_addr) (iv: U64.t)
  : Lemma ((U64.v iv >= 0x40000000000000 ==> U64.v x + U64.v iv * 8 + 8 > heap_size) /\
           (U64.v iv < 0x40000000000000 ==> U64.v iv * 8 < pow2 64 /\
              (U64.v iv * 8 > heap_size - U64.v x ==> U64.v x + U64.v iv * 8 + 8 > heap_size)))
  = assert_norm (0x40000000000000 * 8 == pow2 57);
    assert_norm (pow2 57 < pow2 64)

/// Erase the fields `start .. n-1` of `x` that name white blocks.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
fn clear_fields (heap: heap_t) (none: U64.t) (x: obj_addr) (start: U64.t) (n: U64.t)
  requires is_heap heap 's ** pure (U64.v start >= 1)
  ensures is_heap heap (E.clear_from none 's x (U64.v start) (U64.v n))
{
  let mut i = start;
  let mut go = true;
  while (!go)
    invariant exists* g iv b.
      is_heap heap g ** R.pts_to i iv ** R.pts_to go b **
      pure (U64.v iv >= 1 /\ (b ==> U64.v iv <= U64.v n + U64.v start) /\
            E.clear_from none g x (U64.v iv) (U64.v n) == E.clear_from none 's x (U64.v start) (U64.v n) /\
            (not b ==> E.clear_from none g x (U64.v iv) (U64.v n) == g))
    decreases (if !go then U64.v n + U64.v start + 1 - U64.v !i else 0)
  {
    let iv = !i;
    with g. assert (is_heap heap g);
    clear_from_unfold none g x (U64.v iv) (U64.v n);
    if (U64.gte iv n) {
      go := false
    } else {
      // x + 8 * iv, checked against the heap without overflow
      big_index x iv;
      if (U64.gte iv 0x40000000000000UL) {
        go := false
      } else if (U64.gt (U64.mul iv 8UL) (U64.sub heap_size_u64 x)) {
        go := false
      } else {
        let p = U64.add x (U64.mul iv 8UL);
        if (U64.gt p (U64.sub heap_size_u64 8UL)) {
          go := false
        } else {
          let a : hp_addr = p;
          let v = read_word heap a;
          let d = dead_target heap v;
          if d {
            write_word heap a none;
            i := U64.add iv 1UL
          } else {
            i := U64.add iv 1UL
          }
        }
      }
    }
  };
  with g. assert (is_heap heap g);
  rewrite (is_heap heap g) as (is_heap heap (E.clear_from none 's x (U64.v start) (U64.v n)))
}
#pop-options

let any_dead_unfold (g: heap_state) (x: obj_addr) (i n: nat)
  : Lemma (E.any_dead g x i n ==
           (if i >= n then false
            else let p = U64.v x + i * 8 in
              if p + 8 > heap_size then false
              else E.dead_target g (SpecHeap.read_word g (U64.uint_to_t p)) || E.any_dead g x (i + 1) n))
  = ()

/// **Does a field `start .. n-1` of `x` name a white block** (`E.any_dead`).
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
fn any_dead (heap: heap_t) (x: obj_addr) (start: U64.t) (n: U64.t)
  requires is_heap heap 's
  returns b: bool
  ensures is_heap heap 's ** pure (b == E.any_dead 's x (U64.v start) (U64.v n))
{
  let mut i = start;
  let mut go = true;
  let mut res = false;
  while (!go)
    invariant exists* iv b r.
      is_heap heap 's ** R.pts_to i iv ** R.pts_to go b ** R.pts_to res r **
      pure ((b ==> U64.v iv <= U64.v n + U64.v start) /\
            (b ==> (r || E.any_dead 's x (U64.v iv) (U64.v n)) == E.any_dead 's x (U64.v start) (U64.v n)) /\
            (not b ==> r == E.any_dead 's x (U64.v start) (U64.v n)))
    decreases (if !go then U64.v n + U64.v start + 1 - U64.v !i else 0)
  {
    let iv = !i;
    any_dead_unfold 's x (U64.v iv) (U64.v n);
    if (U64.gte iv n) {
      go := false
    } else {
      big_index x iv;
      if (U64.gte iv 0x40000000000000UL) {
        go := false
      } else if (U64.gt (U64.mul iv 8UL) (U64.sub heap_size_u64 x)) {
        go := false
      } else {
        let p = U64.add x (U64.mul iv 8UL);
        if (U64.gt p (U64.sub heap_size_u64 8UL)) {
          go := false
        } else {
          let a : hp_addr = p;
          let v = read_word heap a;
          let d = dead_target heap v;
          if d {
            res := true;
            go := false
          } else {
            i := U64.add iv 1UL
          }
        }
      }
    }
  };
  !res
}
#pop-options

/// The data of `x` set to `none` when `rel` holds or it names a white block
/// (`E.clear_data`).
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
fn clear_data (heap: heap_t) (none: U64.t) (rel: bool) (x: obj_addr)
  requires is_heap heap 's
  ensures is_heap heap (E.clear_data none rel 's x)
{
  if (U64.gt x (U64.sub heap_size_u64 16UL)) {
    rewrite (is_heap heap 's) as (is_heap heap (E.clear_data none rel 's x))
  } else {
    let a : hp_addr = U64.add x 8UL;
    let v = read_word heap a;
    let d = dead_target heap v;
    if (rel || d) {
      write_word heap a none;
      rewrite (is_heap heap (SpecHeap.write_word 's a none)) as (is_heap heap (E.clear_data none rel 's x))
    } else {
      rewrite (is_heap heap 's) as (is_heap heap (E.clear_data none rel 's x))
    }
  }
}
#pop-options

/// **The clean of one non-white ephemeron** `x` of `n` fields
/// (`E.clean_one`): its keys naming white blocks erased, and its data when
/// one was.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
fn clean_one (heap: heap_t) (none: U64.t) (x: obj_addr) (n: U64.t)
  requires is_heap heap 's
  ensures is_heap heap (E.clean_one none 's x (U64.v n))
{
  let rel = any_dead heap x 2UL n;
  clear_fields heap none x 2UL n;
  clear_data heap none rel x;
  rewrite (is_heap heap (E.clear_data none rel (E.clear_from none 's x 2 (U64.v n)) x))
       as (is_heap heap (E.clean_one none 's x (U64.v n)))
}
#pop-options

inline_for_extraction
let is_obj (v: U64.t) : (b: bool{b == E.is_obj v}) =
  U64.gte v 8UL && U64.lt v heap_size_u64 && U64.eq (U64.rem v 8UL) 0UL

let clean_go_unfold (none: U64.t) (g: heap_state) (hd prev cur: U64.t) (fuel: nat)
  : Lemma (E.clean_go none g hd prev cur fuel ==
           (if fuel = 0 || not (E.is_obj cur) then (g, hd)
            else
              let x : obj_addr = cur in
              let nx = SpecHeap.read_word g x in
              if SpecObject.is_white x g then
                let (g', hd') = E.set_link g hd prev nx in
                E.clean_go none g' hd' prev nx (fuel - 1)
              else
                let g' = E.clean_one none g x (U64.v (SpecObject.wosize_of_object x g)) in
                E.clean_go none g' hd cur nx (fuel - 1)))
  = ()

/// The link to the current ephemeron, set (`E.set_link`).
#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
fn set_link (heap: heap_t) (head: R.ref U64.t) (prev v: U64.t)
  requires is_heap heap 's ** R.pts_to head 'hd
  ensures exists* s2 hd2. is_heap heap s2 ** R.pts_to head hd2 **
          pure ((s2, hd2) == E.set_link 's 'hd prev v)
{
  if (is_obj prev) {
    write_word heap prev v
  } else {
    head := v
  }
}
#pop-options

/// **The clean** of the list at `*head`, for at most `fuel` ephemerons
/// (`E.clean`): the white ones unlinked, the dead fields of the others
/// erased.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
fn clean_ephemerons (heap: heap_t) (head: R.ref U64.t) (none: U64.t) (fuel: U64.t)
  requires is_heap heap 's ** R.pts_to head 'hd
  ensures exists* s2 hd2. is_heap heap s2 ** R.pts_to head hd2 **
          pure ((s2, hd2) == E.clean none 's 'hd (U64.v fuel))
{
  let mut prev = 0UL;
  let h0 = !head;
  let mut cur = h0;
  let mut fl = fuel;
  let mut go = true;
  while (!go)
    invariant exists* g hv pv cv fv b.
      is_heap heap g ** R.pts_to head hv ** R.pts_to prev pv ** R.pts_to cur cv **
      R.pts_to fl fv ** R.pts_to go b **
      pure (E.clean_go none g hv pv cv (U64.v fv) == E.clean none 's 'hd (U64.v fuel) /\
            (not b ==> E.clean_go none g hv pv cv (U64.v fv) == (g, hv)))
    decreases (if !go then U64.v !fl + 1 else 0)
  {
    let f = !fl;
    let c = !cur;
    let pv = !prev;
    with g. assert (is_heap heap g);
    with hv. assert (R.pts_to head hv);
    clean_go_unfold none g hv pv c (U64.v f);
    if (f = 0UL || not (is_obj c)) {
      go := false
    } else {
      let x : obj_addr = c;
      SpecHeap.hd_address_spec x;
      let hdp : hp_addr = U64.sub c mword;
      let nx = read_word heap x;
      let hdr = read_word heap hdp;
      white_rt g x hdr;
      if (is_white hdr) {
        set_link heap head pv nx;
        cur := nx;
        fl := U64.sub f 1UL
      } else {
        getWosize_eq hdr;
        SpecObject.wosize_of_object_spec x g;
        let wz = getWosize hdr;
        clean_one heap none x wz;
        prev := c;
        cur := nx;
        fl := U64.sub f 1UL
      }
    }
  };
  ()
}
#pop-options

/// ---------------------------------------------------------------------------
/// The young keys
/// ---------------------------------------------------------------------------

let fwd_at (farr: Seq.seq U64.t) (fwd: PromoteSpec.forwarding_map) (off: U64.t)
  : Lemma (requires Seq.length farr == fwd_array_size /\ represents_fwd farr fwd /\
                    PromoteSpec.is_minor_pointer off)
          (ensures U64.v off / 8 < Seq.length farr /\
                   Seq.index farr (U64.v off / 8) == fwd off)
  = assert (U64.uint_to_t ((U64.v off / 8) * 8) == off)

noextract
let ms_of (d: GBase.minor_heap) (b: U64.t) : GTot GC.Gen.MinorHeap.minor_state =
  let open GC.Gen.MinorHeap in ({ data = d; bump = b } <: minor_state)

/// The delta of one slot (`E.slot_delta`), read in the nursery before the
/// minor collection.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
inline_for_extraction
fn slot_delta (minor: MH.minor_heap_t) (major: heap_t) (s: U64.t)
  requires MH.is_minor minor 'md 'mb ** is_heap major 'ms
  returns d: U64.t
  ensures MH.is_minor minor 'md 'mb ** is_heap major 'ms **
          pure (d == E.slot_delta (ms_of 'md 'mb) 'ms s)
{
  if (U64.lt s heap_size_u64 && U64.eq (U64.rem s 8UL) 0UL) {
    let a : hp_addr = s;
    let v = read_word major a;
    let off = GBase.to_minor_offset_u64 v;
    if (U64.gte off 8UL && U64.lt off GBase.minor_heap_size_u64 && U64.eq (U64.rem off 8UL) 0UL) {
      let tag = Promote.read_minor_tag minor off;
      if (U64.eq tag 249UL) {
        let wz = Promote.read_minor_wosize minor off;
        if (U64.lte wz (U64.div off 8UL)) {
          let d = U64.mul wz 8UL;
          d
        } else { 0UL }
      } else { 0UL }
    } else { 0UL }
  } else { 0UL }
}
#pop-options

/// **The deltas of the remembered key slots**, before the minor collection
/// clears the nursery: `deltas[i]` is `E.slot_delta` of `slots[i]`.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
fn young_key_deltas (minor: MH.minor_heap_t) (major: heap_t) (slots: array U64.t) (deltas: array U64.t)
                    (n: SZ.t)
  requires MH.is_minor minor 'md 'mb ** is_heap major 'ms ** pts_to slots 'sl ** pts_to deltas 'dl **
           pure (SZ.v n <= Seq.length 'sl /\ SZ.v n <= Seq.length 'dl)
  ensures exists* dl2. MH.is_minor minor 'md 'mb ** is_heap major 'ms ** pts_to slots 'sl **
          pts_to deltas dl2 **
          pure (Seq.length dl2 == Seq.length 'dl /\
                (forall (j: nat). j < SZ.v n /\ j < Seq.length dl2 /\ j < Seq.length 'sl ==>
                   Seq.index dl2 j == E.slot_delta (ms_of 'md 'mb) 'ms (Seq.index 'sl j)))
{
  let mut i = 0sz;
  while (SZ.lt !i n)
    invariant exists* iv dv.
      MH.is_minor minor 'md 'mb ** is_heap major 'ms ** pts_to slots 'sl ** pts_to deltas dv **
      R.pts_to i iv **
      pure (SZ.v iv <= SZ.v n /\ Seq.length dv == Seq.length 'dl /\
            (forall (j: nat). j < SZ.v iv /\ j < Seq.length dv /\ j < Seq.length 'sl ==>
               Seq.index dv j == E.slot_delta (ms_of 'md 'mb) 'ms (Seq.index 'sl j)))
    decreases (SZ.v n - SZ.v !i)
  {
    let iv = !i;
    let s = slots.(iv);
    let d = slot_delta minor major s;
    deltas.(iv) <- d;
    i := SZ.add iv 1sz
  };
  ()
}
#pop-options

/// One remembered key slot (`E.fix_one`).
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
inline_for_extraction
fn fix_one (major: heap_t) (fwd_arr: array U64.t) (none: U64.t) (s: U64.t) (d: U64.t)
           (#fwd: erased PromoteSpec.forwarding_map)
  requires is_heap major 'ms ** pts_to fwd_arr 'farr **
           pure (Seq.length 'farr == fwd_array_size /\ represents_fwd 'farr fwd)
  ensures exists* ms2. is_heap major ms2 ** pts_to fwd_arr 'farr **
          pure (ms2 == E.fix_one none fwd 'ms s d)
{
  if (U64.lt s heap_size_u64 && U64.eq (U64.rem s 8UL) 0UL) {
    let a : hp_addr = s;
    let v = read_word major a;
    let off = GBase.to_minor_offset_u64 v;
    if (U64.gte off 8UL && U64.lt off GBase.minor_heap_size_u64 && U64.eq (U64.rem off 8UL) 0UL) {
      let f =
        if (U64.lte d off) {
          let p = U64.sub off d;
          if (U64.gte p 8UL && U64.eq (U64.rem p 8UL) 0UL) {
            fwd_at 'farr fwd p;
            let idx = SZ.uint64_to_sizet (U64.div p 8UL);
            let f = fwd_arr.(idx);
            f
          } else { 0UL }
        } else { 0UL };
      if (U64.eq f 0UL) {
        write_word major a none
      } else {
        write_word major a (U64.add_mod f d)
      }
    } else {
      ()
    }
  } else {
    ()
  }
}
#pop-options

let fix_slots_step (none: U64.t) (fwd: PromoteSpec.forwarding_map) (g: heap_state)
    (sl dl: Seq.seq U64.t) (i n: nat)
  : Lemma (requires i < n /\ n <= Seq.length sl /\ n <= Seq.length dl)
          (ensures E.fix_slots none fwd g sl dl i n ==
                   E.fix_slots none fwd (E.fix_one none fwd g (Seq.index sl i) (Seq.index dl i)) sl dl (i + 1) n)
  = ()

/// **The young keys** after a minor collection: every remembered key slot
/// `slots[0..n)` (`E.fix_slots`), with the deltas `young_key_deltas` read
/// before it, through the forwarding array the collection left.
#push-options "--z3rlimit 40 --fuel 1 --ifuel 0"
fn fix_young_keys (major: heap_t) (fwd_arr: array U64.t) (slots: array U64.t) (deltas: array U64.t)
                  (n: SZ.t) (none: U64.t) (#fwd: erased PromoteSpec.forwarding_map)
  requires is_heap major 'ms ** pts_to fwd_arr 'farr ** pts_to slots 'sl ** pts_to deltas 'dl **
           pure (SZ.v n <= Seq.length 'sl /\ SZ.v n <= Seq.length 'dl /\
                 Seq.length 'farr == fwd_array_size /\ represents_fwd 'farr fwd)
  ensures exists* ms2. is_heap major ms2 ** pts_to fwd_arr 'farr ** pts_to slots 'sl **
          pts_to deltas 'dl **
          pure (ms2 == E.fix_slots none fwd 'ms 'sl 'dl 0 (SZ.v n))
{
  let mut i = 0sz;
  while (SZ.lt !i n)
    invariant exists* g iv.
      is_heap major g ** pts_to fwd_arr 'farr ** pts_to slots 'sl ** pts_to deltas 'dl **
      R.pts_to i iv **
      pure (SZ.v iv <= SZ.v n /\
            E.fix_slots none fwd g 'sl 'dl (SZ.v iv) (SZ.v n) == E.fix_slots none fwd 'ms 'sl 'dl 0 (SZ.v n))
    decreases (SZ.v n - SZ.v !i)
  {
    let iv = !i;
    with g. assert (is_heap major g);
    fix_slots_step none fwd g 'sl 'dl (SZ.v iv) (SZ.v n);
    let s = slots.(iv);
    let d = deltas.(iv);
    fix_one major fwd_arr none s d #fwd;
    i := SZ.add iv 1sz
  };
  ()
}
#pop-options
