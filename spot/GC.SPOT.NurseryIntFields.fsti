/// ---------------------------------------------------------------------------
/// GC.SPOT.NurseryIntFields — a nursery whose integer fields read as headers
/// ---------------------------------------------------------------------------
///
/// An OCaml integer `n` is stored as the word `2n + 1`, and the collection
/// reads the word just below an address as that address's header.  So an
/// ordinary integer field makes the address just above it look like an object
/// to the run-time guards:
///
///   * `512` is stored as `1025 = 1 * 1024 + 1`: a header of size 1 and tag
///     1.  The address above it passes every guard (aligned, in the nursery,
///     a positive size whose body fits, not `Infix_tag`) and is no object.
///   * `124` is stored as `249`: a header of size 0 and tag `Infix_tag`.  The
///     address above it passes the run-time infix test and is no infix
///     address of any closure.
///
/// The nursery here is the block `(512, 124)`, laid out as the program builds
/// it (`ref 512` and `ref 124` give the same two words, one per block):
///
///     byte  0 : header   wosize 2, tag 0
///     byte  8 : field 0 = 1025 (Val_int 512)     <- the block, `pair`
///     byte 16 : field 1 =  249 (Val_int 124)     <- passes the guards
///     byte 24 : bump                             <- passes the infix test
///
/// The whole-nursery conditions (`GC.Gen.MinorHeap.minor_guards_complete`,
/// `minor_infix_wf`) are false of it; the nursery's shape, what the minor
/// collection needs (`GC.Gen.HeapInvariant.minor_heap_shape`: every field it
/// reads is followed safely), holds.

module GC.SPOT.NurseryIntFields

module U64 = FStar.UInt64
module Seq = FStar.Seq

open GC.Gen.Base
open GC.Gen.MinorHeap

module GenInv = GC.Gen.HeapInvariant

/// The block's address.
let pair : U64.t = 8UL

val spot_int_nursery : minor_state

/// One object, of two fields, holding the integers 512 and 124.
val spot_int_nursery_layout : unit ->
  Lemma (ensures
    minor_wf spot_int_nursery /\
    U64.v spot_int_nursery.bump == 24 /\
    minor_objects spot_int_nursery == Seq.cons pair Seq.empty /\
    minor_wosize spot_int_nursery pair == 2 /\
    minor_tag spot_int_nursery pair == 0 /\
    minor_read_field spot_int_nursery pair 0 == 1025UL /\
    minor_read_field spot_int_nursery pair 1 == 249UL)

/// The address above `512` passes every run-time guard, and is no object.
val spot_int_nursery_guards_pass : unit ->
  Lemma (ensures
    minor_wosize spot_int_nursery 16UL == 1 /\
    minor_tag spot_int_nursery 16UL == 1 /\
    16 + minor_wosize spot_int_nursery 16UL * 8 <= minor_heap_size /\
    ~(Seq.mem 16UL (minor_objects spot_int_nursery)))

/// The address above `124` passes the run-time infix test, and is no infix
/// address.
val spot_int_nursery_infix_test_passes : unit ->
  Lemma (ensures
    minor_infix_header spot_int_nursery 24UL /\
    minor_wosize spot_int_nursery 24UL == 0 /\
    ~(is_infix_in_minor spot_int_nursery 24UL))

/// **The whole-nursery conditions are false of it.**
val spot_int_nursery_not_guards_complete : unit ->
  Lemma (ensures ~(minor_guards_complete spot_int_nursery))

val spot_int_nursery_not_infix_wf : unit ->
  Lemma (ensures ~(minor_infix_wf spot_int_nursery))

val spot_int_nursery_not_shape_complete : unit ->
  Lemma (ensures ~(GenInv.minor_heap_shape_complete spot_int_nursery))

/// **The collection's shape holds of it**: its fields are integers, which the
/// collection does not follow.
val spot_int_nursery_heap_shape : unit ->
  Lemma (ensures GenInv.minor_heap_shape spot_int_nursery)
