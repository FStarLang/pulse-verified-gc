module GC.SPOT.NurseryIntFields

module U64 = FStar.UInt64
module U8 = FStar.UInt8
module Seq = FStar.Seq

open GC.Gen.Base
open GC.Gen.MinorHeap

module GenInv = GC.Gen.HeapInvariant
module SpecHeap = GC.Spec.Heap

/// ---------------------------------------------------------------------------
/// The words
/// ---------------------------------------------------------------------------

/// wosize 2, colour 0, tag 0:  2 * 1024.
let pair_header : U64.t = 2048UL

/// `Val_int 512` and `Val_int 124`.
let int_512 : U64.t = 1025UL
let int_124 : U64.t = 249UL

let zero_nursery : minor_heap = Seq.create minor_heap_size 0uy

let nursery_room ()
  : Lemma (32 <= minor_heap_size)
  = minor_heap_size_at_least_two_one_field_objects ()

/// Standing hypothesis: statements below mention nursery addresses, and are
/// typechecked before their proofs run.
let nursery_room_fact : squash (32 <= minor_heap_size) = nursery_room ()

/// ---------------------------------------------------------------------------
/// Word-level read/write (as in `GC.SPOT.MinorInfixHeap`)
/// ---------------------------------------------------------------------------

#push-options "--z3rlimit 15 --fuel 0 --ifuel 0"
let read_write_same
      (h: minor_heap)
      (a: U64.t{U64.v a + 8 <= minor_heap_size /\ U64.v a % 8 == 0})
      (v: U64.t)
  : Lemma (ensures minor_read_word (minor_write_word h a v) a == v)
  = SpecHeap.combine_decompose_identity v
#pop-options

#push-options "--z3rlimit 15 --fuel 0 --ifuel 0"
let read_write_different
      (h: minor_heap)
      (a1: U64.t{U64.v a1 + 8 <= minor_heap_size /\ U64.v a1 % 8 == 0})
      (a2: U64.t{U64.v a2 + 8 <= minor_heap_size /\ U64.v a2 % 8 == 0})
      (v: U64.t)
  : Lemma (requires U64.v a1 <> U64.v a2)
          (ensures minor_read_word (minor_write_word h a1 v) a2 == minor_read_word h a2)
  =
  let a1v = U64.v a1 in
  let a2v = U64.v a2 in
  assert (a1v + 8 <= a2v \/ a2v + 8 <= a1v);
  let h' = minor_write_word h a1 v in
  assert (Seq.index h' (a2v + 0) == Seq.index h (a2v + 0));
  assert (Seq.index h' (a2v + 1) == Seq.index h (a2v + 1));
  assert (Seq.index h' (a2v + 2) == Seq.index h (a2v + 2));
  assert (Seq.index h' (a2v + 3) == Seq.index h (a2v + 3));
  assert (Seq.index h' (a2v + 4) == Seq.index h (a2v + 4));
  assert (Seq.index h' (a2v + 5) == Seq.index h (a2v + 5));
  assert (Seq.index h' (a2v + 6) == Seq.index h (a2v + 6));
  assert (Seq.index h' (a2v + 7) == Seq.index h (a2v + 7))
#pop-options

/// ---------------------------------------------------------------------------
/// The nursery
/// ---------------------------------------------------------------------------

let d1 : minor_heap = minor_write_word zero_nursery 0UL pair_header
let d2 : minor_heap = minor_write_word d1 8UL int_512
let nursery_data : minor_heap = minor_write_word d2 16UL int_124

let spot_int_nursery : minor_state = { data = nursery_data; bump = 24UL }

#push-options "--fuel 0 --ifuel 1"
let state_facts ()
  : Lemma (spot_int_nursery.data == nursery_data /\ U64.v spot_int_nursery.bump == 24)
  = ()
#pop-options

#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
let read_0 () : Lemma (minor_read_word nursery_data 0UL == pair_header)
  = read_write_different d2 16UL 0UL int_124;
    read_write_different d1 8UL 0UL int_512;
    read_write_same zero_nursery 0UL pair_header

let read_8 () : Lemma (minor_read_word nursery_data 8UL == int_512)
  = read_write_different d2 16UL 8UL int_124;
    read_write_same d1 8UL int_512

let read_16 () : Lemma (minor_read_word nursery_data 16UL == int_124)
  = read_write_same d2 16UL int_124
#pop-options

/// ---------------------------------------------------------------------------
/// Header decoding
/// ---------------------------------------------------------------------------

#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
let words_decode ()
  : Lemma (ensures
      U64.v (U64.shift_right pair_header 10ul) == 2 /\
      U64.v (U64.logand pair_header 0xFFUL) == 0 /\
      U64.v (U64.shift_right int_512 10ul) == 1 /\
      U64.v (U64.logand int_512 0xFFUL) == 1 /\
      U64.v (U64.shift_right int_124 10ul) == 0 /\
      U64.v (U64.logand int_124 0xFFUL) == 249)
  =
  assert_norm (U64.v (U64.shift_right pair_header 10ul) == 2);
  assert_norm (U64.v (U64.logand pair_header 0xFFUL) == 0);
  assert_norm (U64.v (U64.shift_right int_512 10ul) == 1);
  assert_norm (U64.v (U64.logand int_512 0xFFUL) == 1);
  assert_norm (U64.v (U64.shift_right int_124 10ul) == 0);
  assert_norm (U64.v (U64.logand int_124 0xFFUL) == 249)
#pop-options

#push-options "--z3rlimit 10 --fuel 0 --ifuel 1"
let header_fields_at (ms: minor_state) (obj: U64.t)
    (hdr: U64.t{U64.v hdr + 8 <= minor_heap_size /\ U64.v hdr % 8 == 0}) (h: U64.t)
  : Lemma (requires U64.v obj == U64.v hdr + 8 /\ U64.v obj < minor_heap_size /\
                    minor_read_word ms.data hdr == h)
          (ensures minor_wosize ms obj == U64.v (U64.shift_right h 10ul) /\
                   minor_tag ms obj == U64.v (U64.logand h 0xFFUL))
  = ()
#pop-options

#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
let pair_header_fields ()
  : Lemma (minor_wosize spot_int_nursery pair == 2 /\ minor_tag spot_int_nursery pair == 0)
  = state_facts (); words_decode (); read_0 ();
    header_fields_at spot_int_nursery pair 0UL pair_header

let addr_16_fields ()
  : Lemma (minor_wosize spot_int_nursery 16UL == 1 /\ minor_tag spot_int_nursery 16UL == 1)
  = state_facts (); words_decode (); read_8 ();
    header_fields_at spot_int_nursery 16UL 8UL int_512

let addr_24_fields ()
  : Lemma (minor_wosize spot_int_nursery 24UL == 0 /\ minor_tag spot_int_nursery 24UL == 249)
  = state_facts (); words_decode (); read_16 ();
    header_fields_at spot_int_nursery 24UL 16UL int_124
#pop-options

/// ---------------------------------------------------------------------------
/// The walk
/// ---------------------------------------------------------------------------

#push-options "--z3rlimit 10 --fuel 0 --ifuel 0"
private let walk_step_2 (data: minor_heap)
  : Lemma
      (requires U64.v (U64.shift_right (minor_read_word data (U64.uint_to_t 0)) 10ul) == 2)
      (ensures
        (let hdr = minor_read_word data (U64.uint_to_t 0) in
         let tag = U64.v (U64.logand hdr 0xFFUL) in
         minor_chain_valid data 0 24 == minor_chain_valid data 24 24 /\
         minor_chain_no_infix data 0 24 == (tag <> 249 && minor_chain_no_infix data 24 24) /\
         minor_objects_from data 0 24 ==
           Seq.cons (U64.uint_to_t (0 + 8)) (minor_objects_from data 24 24)))
  = minor_chain_walk_step data 0 24 24
#pop-options

#push-options "--z3rlimit 10 --fuel 0 --ifuel 0"
private let bump_24_facts (ms: minor_state)
  : Lemma (requires U64.v ms.bump == 24)
          (ensures U64.v ms.bump <= minor_heap_size /\ U64.v ms.bump % 8 == 0)
  = nursery_room (); assert_norm (24 % 8 == 0)
#pop-options

#push-options "--z3rlimit 30 --fuel 1 --ifuel 0"
let wf_and_objects ()
  : Lemma (minor_wf spot_int_nursery /\
           minor_objects spot_int_nursery == Seq.cons pair Seq.empty)
  = state_facts ();
    words_decode ();
    read_0 ();
    assert (U64.uint_to_t 0 == 0UL);
    walk_step_2 nursery_data;
    minor_chain_walk_stop nursery_data 24 24;
    bump_24_facts spot_int_nursery;
    minor_objects_from_zero spot_int_nursery;
    assert (U64.uint_to_t (0 + 8) == pair)
#pop-options

#push-options "--z3rlimit 20 --fuel 1 --ifuel 0"
let object_cases (obj: U64.t)
  : Lemma (requires Seq.mem obj (minor_objects spot_int_nursery)) (ensures obj == pair)
  = wf_and_objects ();
    Seq.mem_cons pair (Seq.empty #U64.t)

let pair_mem () : Lemma (Seq.mem pair (minor_objects spot_int_nursery))
  = wf_and_objects ();
    Seq.mem_cons pair (Seq.empty #U64.t)
#pop-options

/// ---------------------------------------------------------------------------
/// The fields
/// ---------------------------------------------------------------------------

#push-options "--z3rlimit 10 --fuel 0 --ifuel 1"
let field_word (ms: minor_state) (obj: U64.t) (j: nat) (off: U64.t)
  : Lemma (requires U64.v off == U64.v obj + j * 8 /\ U64.v off + 8 <= minor_heap_size /\
                    U64.v off % 8 == 0)
          (ensures minor_read_field ms obj j == minor_read_word ms.data off)
  = ()
#pop-options

#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
let fields ()
  : Lemma (minor_read_field spot_int_nursery pair 0 == int_512 /\
           minor_read_field spot_int_nursery pair 1 == int_124)
  = state_facts (); read_8 (); read_16 ();
    field_word spot_int_nursery pair 0 8UL;
    field_word spot_int_nursery pair 1 16UL
#pop-options

let spot_int_nursery_layout () =
  state_facts (); wf_and_objects (); pair_header_fields (); fields ()

/// ---------------------------------------------------------------------------
/// The two addresses
/// ---------------------------------------------------------------------------

#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
let spot_int_nursery_guards_pass () =
  addr_16_fields ();
  FStar.Classical.move_requires object_cases 16UL

let spot_int_nursery_infix_test_passes () =
  nursery_room ();
  addr_24_fields ();
  assert_norm (24 % 8 == 0);
  assert (U64.v 24UL == 24);
  assert (U64.v 24UL < minor_heap_size);
  assert (U64.v 24UL % 8 = 0);
  assert (minor_tag spot_int_nursery 24UL = 249);
  assert (minor_infix_header spot_int_nursery 24UL);
  // An infix header's size is the offset back to its closure, at least two
  // words; this one's is 0.
  minor_infix_at_iff spot_int_nursery 24UL;
  assert (~(minor_infix_conds spot_int_nursery 24UL))
#pop-options

/// ---------------------------------------------------------------------------
/// The whole-nursery conditions fail
/// ---------------------------------------------------------------------------

let guard_ok_elim (ms: minor_state) (addr: U64.t)
  : Lemma (requires minor_guard_ok ms addr /\
                    U64.v addr >= 8 /\ U64.v addr < minor_heap_size /\ U64.v addr % 8 == 0 /\
                    minor_wosize ms addr > 0 /\
                    U64.v addr + minor_wosize ms addr * 8 <= minor_heap_size /\
                    minor_tag ms addr <> 249)
          (ensures Seq.mem addr (minor_objects ms))
  = ()

let spot_int_nursery_not_guards_complete () =
  spot_int_nursery_guards_pass ();
  introduce minor_guards_complete spot_int_nursery ==> False
  with begin
    nursery_room ();
    assert_norm (16 % 8 == 0);
    assert (U64.v 16UL == 16);
    assert (U64.v 16UL < minor_heap_size);
    reveal_opaque (`%minor_guards_complete) (minor_guards_complete spot_int_nursery);
    assert (minor_guard_ok spot_int_nursery 16UL);
    assert (minor_wosize spot_int_nursery 16UL > 0);
    assert (U64.v 16UL + minor_wosize spot_int_nursery 16UL * 8 <= minor_heap_size);
    assert (minor_tag spot_int_nursery 16UL <> 249);
    guard_ok_elim spot_int_nursery 16UL
  end

let spot_int_nursery_not_infix_wf () =
  spot_int_nursery_infix_test_passes ();
  introduce minor_infix_wf spot_int_nursery ==> False
  with begin
    reveal_opaque (`%minor_infix_wf) (minor_infix_wf spot_int_nursery);
    assert (minor_infix_ok spot_int_nursery 24UL)
  end

let spot_int_nursery_not_shape_complete () =
  spot_int_nursery_not_guards_complete ();
  introduce GenInv.minor_heap_shape_complete spot_int_nursery ==> False
  with GenInv.minor_heap_shape_complete_elim spot_int_nursery

/// ---------------------------------------------------------------------------
/// The collection's shape holds
/// ---------------------------------------------------------------------------

/// An odd word is not word-aligned: `to_minor_offset` leaves it alone, and
/// no guard passes at it.
#push-options "--z3rlimit 20 --fuel 0 --ifuel 0"
let odd_followed (v: U64.t)
  : Lemma (requires v == int_512 \/ v == int_124)
          (ensures minor_follow_ok spot_int_nursery (to_minor_offset v))
  = assert_norm (U64.v int_512 % 8 == 1);
    assert_norm (U64.v int_124 % 8 == 1);
    assert (to_minor_offset v == v);
    minor_follow_ok_outside spot_int_nursery v

let scan_window ()
  : Lemma (minor_scan_wosize spot_int_nursery pair == 2)
  = pair_header_fields ();
    minor_scan_wosize_cases spot_int_nursery pair

let field_followed (obj: U64.t) (j: nat)
  : Lemma (requires Seq.mem obj (minor_objects spot_int_nursery) /\
                    j < minor_scan_wosize spot_int_nursery obj)
          (ensures minor_follow_ok spot_int_nursery
                     (to_minor_offset (minor_read_field spot_int_nursery obj j)))
  = object_cases obj;
    scan_window ();
    fields ();
    assert (obj == pair);
    assert (minor_scan_wosize spot_int_nursery obj == 2);
    assert (j < 2);
    assert (minor_read_field spot_int_nursery obj j == minor_read_field spot_int_nursery pair j);
    let v = minor_read_field spot_int_nursery obj j in
    if j = 0 then assert (v == int_512)
    else begin
      assert (j == 1);
      assert (v == minor_read_field spot_int_nursery pair 1);
      assert (v == int_124)
    end;
    odd_followed v
#pop-options

let spot_int_nursery_heap_shape () =
  wf_and_objects ();
  minor_fields_follow_intro spot_int_nursery field_followed;
  GenInv.minor_heap_shape_intro spot_int_nursery
