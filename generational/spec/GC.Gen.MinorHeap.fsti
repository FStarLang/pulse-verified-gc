/// ---------------------------------------------------------------------------
/// GC.Gen.MinorHeap — Specification of the bump-pointer minor heap
/// ---------------------------------------------------------------------------
///
/// The minor heap is a contiguous region of memory with a simple bump allocator.
/// Objects are allocated sequentially from the start. The bump pointer tracks
/// the next free position. No free list, no deallocation — the entire minor
/// heap is reset after each minor collection.
///
/// Layout:
///   [obj1_hdr][obj1_fields...][obj2_hdr][obj2_fields...]...[free space...]
///    ^                                                       ^
///    0 (start)                                               bump_ptr
///
/// Each object has the same header format as major heap objects:
///   | wosize (54 bits) | color (2 bits) | tag (8 bits) |

module GC.Gen.MinorHeap

open FStar.Seq
module U64 = FStar.UInt64
module U8 = FStar.UInt8

open GC.Spec.Base
open GC.Gen.Base

/// ---------------------------------------------------------------------------
/// Minor Heap Word Operations (independent of major heap's read_word)
/// ---------------------------------------------------------------------------

/// Combine 8 bytes into a U64 (little-endian, same as GC.Spec.Heap.combine_bytes)
let minor_combine_bytes (b0 b1 b2 b3 b4 b5 b6 b7: U8.t) : U64.t =
  let open U64 in
  FStar.Int.Cast.uint8_to_uint64 b0 |^
  (FStar.Int.Cast.uint8_to_uint64 b1 <<^ 8ul) |^
  (FStar.Int.Cast.uint8_to_uint64 b2 <<^ 16ul) |^
  (FStar.Int.Cast.uint8_to_uint64 b3 <<^ 24ul) |^
  (FStar.Int.Cast.uint8_to_uint64 b4 <<^ 32ul) |^
  (FStar.Int.Cast.uint8_to_uint64 b5 <<^ 40ul) |^
  (FStar.Int.Cast.uint8_to_uint64 b6 <<^ 48ul) |^
  (FStar.Int.Cast.uint8_to_uint64 b7 <<^ 56ul)

/// Read a 64-bit word from the minor heap at a word-aligned offset
noextract
let minor_read_word (h: minor_heap) (addr: U64.t{U64.v addr + 8 <= minor_heap_size /\ U64.v addr % 8 == 0}) : U64.t =
  minor_combine_bytes
    (Seq.index h (U64.v addr))
    (Seq.index h (U64.v addr + 1))
    (Seq.index h (U64.v addr + 2))
    (Seq.index h (U64.v addr + 3))
    (Seq.index h (U64.v addr + 4))
    (Seq.index h (U64.v addr + 5))
    (Seq.index h (U64.v addr + 6))
    (Seq.index h (U64.v addr + 7))

/// Total version of minor_read_word (no argument refinement) for use in Pulse specs
noextract
let minor_read_word_t (h: minor_heap) (addr: U64.t) : U64.t =
  if U64.v addr + 8 <= minor_heap_size && U64.v addr % 8 = 0
  then minor_read_word h addr
  else 0UL

val minor_read_word_zero_heap (addr: U64.t{U64.v addr + 8 <= minor_heap_size /\ U64.v addr % 8 == 0})
  : Lemma (minor_read_word (Seq.create minor_heap_size 0uy) addr == 0UL)

/// Decompose a U64 into its low byte
noextract
let minor_byte_of (x: U64.t) : U8.t =
  FStar.Int.Cast.uint64_to_uint8 x

/// Write a 64-bit word to the minor heap at a word-aligned offset
noextract
let minor_write_word (h: minor_heap) (addr: U64.t{U64.v addr + 8 <= minor_heap_size /\ U64.v addr % 8 == 0}) (v: U64.t)
  : minor_heap =
  let a = U64.v addr in
  let h = Seq.upd h a       (minor_byte_of v) in
  let h = Seq.upd h (a + 1) (minor_byte_of (U64.shift_right v 8ul)) in
  let h = Seq.upd h (a + 2) (minor_byte_of (U64.shift_right v 16ul)) in
  let h = Seq.upd h (a + 3) (minor_byte_of (U64.shift_right v 24ul)) in
  let h = Seq.upd h (a + 4) (minor_byte_of (U64.shift_right v 32ul)) in
  let h = Seq.upd h (a + 5) (minor_byte_of (U64.shift_right v 40ul)) in
  let h = Seq.upd h (a + 6) (minor_byte_of (U64.shift_right v 48ul)) in
  let h = Seq.upd h (a + 7) (minor_byte_of (U64.shift_right v 56ul)) in
  h

/// Total version of minor_write_word (no argument refinement)
noextract
let minor_write_word_t (h: minor_heap) (addr: U64.t) (v: U64.t) : minor_heap =
  if U64.v addr + 8 <= minor_heap_size && U64.v addr % 8 = 0
  then minor_write_word h addr v
  else h

/// ---------------------------------------------------------------------------
/// Minor Heap State
/// ---------------------------------------------------------------------------

/// A minor heap state is the byte array plus the current bump pointer.
/// bump_ptr points to the next free byte (always word-aligned, within bounds).
noeq
type minor_state = {
  data : minor_heap;
  bump : U64.t;  // next free byte offset (0 <= bump <= minor_heap_size, word-aligned)
}

/// Chain validity: the walk from pos to bump never encounters a zero-wosize
/// header or jumps past bump. This guarantees the object enumeration reaches
/// all allocated objects.
val minor_chain_valid (data: minor_heap) (pos: nat{pos % 8 == 0}) (bump: nat{bump <= minor_heap_size /\ bump % 8 == 0})
  : GTot bool

/// Chain no-infix: walking the same chain, no header has tag = 249 (Infix_tag).
/// This is a separate invariant from structural validity to minimize proof impact.
val minor_chain_no_infix (data: minor_heap) (pos: nat{pos % 8 == 0}) (bump: nat{bump <= minor_heap_size /\ bump % 8 == 0})
  : GTot bool

/// Well-formed minor state: bump pointer is word-aligned, in bounds,
/// the chain from 0 to bump is valid, and no chain position has Infix_tag.
let minor_wf (ms: minor_state) : prop =
  U64.v ms.bump % 8 == 0 /\
  U64.v ms.bump <= minor_heap_size /\
  minor_chain_valid ms.data 0 (U64.v ms.bump) == true /\
  minor_chain_no_infix ms.data 0 (U64.v ms.bump) == true

/// Initial (empty) minor heap state
val minor_init (data: minor_heap) : Tot (ms:minor_state{minor_wf ms /\ U64.v ms.bump == 0 /\ ms.data == data})

/// ---------------------------------------------------------------------------
/// Bump Allocation Spec
/// ---------------------------------------------------------------------------

/// Result of a minor allocation attempt
noeq
type minor_alloc_result = {
  ms_out   : minor_state;    // updated minor state
  obj_addr : U64.t;          // allocated object address, or 0 if OOM
}

/// Can we fit an object of `wosize` words in the minor heap?
let minor_can_alloc (ms: minor_state) (wosize: nat) : bool =
  U64.v ms.bump + (wosize + 1) * 8 <= minor_heap_size

/// Bump-allocate an object in the minor heap.
///
/// If there's room: writes header at bump, returns obj_addr = bump + 8,
/// advances bump by (wosize+1)*8.
/// If no room: returns obj_addr = 0, state unchanged.
///
/// The header is written as: wosize in bits 10-63, white color (0), tag.
///
/// `tag <> 249` rules out allocating a block whose own header is `Infix_tag`,
/// which is not a restriction on interior pointers: an infix header is never a
/// *block* header, it lives inside another block's body.  OCaml agrees --- a
/// mutually recursive closure group is one `Alloc_small(blksize, Closure_tag)`
/// followed by plain body stores of `Make_header(i * 3, Infix_tag, ...)`
/// (`runtime/interp.c:575`), so `Alloc_small` is never called with `Infix_tag`.
/// Nursery infix headers are supported (`is_infix_in_minor` below says what
/// a real one is); they arrive through body writes, not through this
/// function.
val minor_alloc_spec (ms: minor_state) (wosize: nat{wosize > 0 /\ wosize <= max_young_wosize})
                     (tag: nat{tag < 256 /\ tag <> 249})
  : Tot minor_alloc_result

/// ---------------------------------------------------------------------------
/// Minor Heap Object Enumeration
/// ---------------------------------------------------------------------------

/// Walk the minor heap from offset 0 to bump, collecting object addresses.
/// Similar to `objects` for the major heap but bounded by bump pointer.
val minor_objects (ms: minor_state) : GTot (seq U64.t)

/// Every address in minor_objects is a valid minor_obj_addr
val minor_objects_valid (ms: minor_state) (x: U64.t)
  : Lemma (requires Seq.mem x (minor_objects ms))
          (ensures U64.v x >= 8 /\ U64.v x < minor_heap_size /\ U64.v x % 8 == 0)

/// ---------------------------------------------------------------------------
/// Minor Heap Liveness
/// ---------------------------------------------------------------------------

/// An object in the minor heap is "live" if it's reachable from:
/// 1. Program roots (stack), OR
/// 2. A major-heap object that points into the minor heap (remembered set)
///
/// We model this abstractly here; the remembered set module provides the scan.

/// `make depgraph` reports this unreachable and it is: nothing ever names
/// it. It is a *fact*, not a callee -- its type sits in the SMT context of
/// every proof below, and deleting it breaks them. Do not prune it.
/// Establish pow2 bounds needed for U64.uint_to_t below
let minor_heap_size_bound : squash (minor_heap_size < pow2 64) =
  assert_norm (pow2 57 < pow2 64)

/// Read a field from a minor heap object
let minor_read_field (ms: minor_state) (obj: U64.t) (field_idx: nat) : GTot U64.t =
  let byte_offset = U64.v obj + field_idx * 8 in
  if byte_offset + 8 <= minor_heap_size && byte_offset % 8 = 0
  then minor_read_word ms.data (U64.uint_to_t byte_offset)
  else 0UL

/// Read the wosize of a minor heap object (from its header)
let minor_wosize (ms: minor_state) (obj: U64.t) : GTot nat =
  if U64.v obj >= 8 && U64.v obj < minor_heap_size then
    let hdr_addr = U64.v obj - 8 in
    if hdr_addr + 8 <= minor_heap_size && hdr_addr % 8 = 0 then
      let hdr = minor_read_word ms.data (U64.uint_to_t hdr_addr) in
      U64.v (U64.shift_right hdr 10ul)
    else 0
  else 0

/// Read the tag of a minor heap object (from its header, bits 0-7)
let minor_tag (ms: minor_state) (obj: U64.t) : GTot nat =
  if U64.v obj >= 8 && U64.v obj < minor_heap_size then
    let hdr_addr = U64.v obj - 8 in
    if hdr_addr + 8 <= minor_heap_size && hdr_addr % 8 = 0 then
      let hdr = minor_read_word ms.data (U64.uint_to_t hdr_addr) in
      U64.v (U64.logand hdr 0xFFUL)
    else 0
  else 0

/// The tag value is always < 256
val minor_tag_bound (ms: minor_state) (obj: U64.t)
  : Lemma (minor_tag ms obj < 256)

/// ---------------------------------------------------------------------------
/// No-Scan Objects
/// ---------------------------------------------------------------------------

/// The number of fields the collector may scan in a minor object.
///
/// An object whose tag is at least `no_scan_tag` (251) holds raw bytes rather
/// than fields: `string`/`Bytes`, boxed `Int64`/`Int32`/`nativeint`, flat float
/// arrays, `Bigarray` and custom blocks.  Its contents are ordinary program
/// data and may hold *any* bit pattern, including words that look exactly like
/// heap addresses, so a collector must never interpret them as pointers.  For
/// scanning purposes such an object therefore has no fields at all.
///
/// This mirrors the major heap, where `GC.Gen.CombinedGraph.major_object_edges`
/// yields no edges for a `GC.Spec.Object.is_no_scan` source and
/// `GC.Gen.Promote.update_live_aux` skips its body.  Using it in
/// `GC.Gen.Cheney.cheney_scan` is what retired the old nursery hypothesis
/// `minor_no_scan_invariant`, which asserted that no-scan bodies happen to
/// contain nothing pointer-shaped — a property real OCaml heaps violate
/// routinely.  See `docs/known-issues.md`.
let minor_scan_wosize (ms: minor_state) (obj: U64.t) : GTot nat =
  if minor_tag ms obj >= 251 then 0 else minor_wosize ms obj

/// A scanned object is scanned in full; an unscanned one has no fields.
val minor_scan_wosize_cases (ms: minor_state) (obj: U64.t)
  : Lemma ((minor_tag ms obj >= 251 ==> minor_scan_wosize ms obj == 0) /\
           (minor_tag ms obj < 251 ==>
              minor_scan_wosize ms obj == minor_wosize ms obj) /\
           minor_scan_wosize ms obj <= minor_wosize ms obj)

/// ---------------------------------------------------------------------------
/// Infix Object Detection
/// ---------------------------------------------------------------------------

/// The run-time test for an infix address: an aligned nursery address whose
/// header word reads as Infix_tag (249).  Infix headers reside WITHIN the body
/// of a parent closure (tag=247) and encode the byte offset back to the parent
/// in the wosize field.  The test reads one word and cannot tell a real infix
/// header from an ordinary field that happens to hold the same bits (the int
/// 124 is the word 249): `is_infix_in_minor` below adds what makes it real.
let minor_infix_header (ms: minor_state) (addr: U64.t) : GTot bool =
  U64.v addr >= 8 && U64.v addr < minor_heap_size && U64.v addr % 8 = 0 &&
  minor_tag ms addr = 249

/// Compute the parent closure's val-address from an infix val-address.
/// The infix header's wosize field encodes the word offset from infix val
/// to parent val: parent = infix_val - wosize * 8.
/// Returns 0 if the offset would underflow (defensive; `minor_infix_conds`
/// rules it out).
///
/// `--fuel 0`: otherwise Z3 5.1 unrolls the bitvector definitions under
/// `minor_wosize` instead of using its `nat` result type.
#push-options "--fuel 0 --ifuel 0"
let infix_parent (ms: minor_state) (addr: U64.t) : GTot U64.t =
  let off = minor_wosize ms addr * 8 in
  if off <= U64.v addr
  then U64.uint_to_t (U64.v addr - off)
  else 0UL
#pop-options

/// `infix_parent` never lies above its argument (both branches).  Stated as an
/// SMT pattern so that the many callers needing `addr >= infix_parent addr`
/// do not have to unfold `infix_parent` (and the bitvector definitions under
/// `minor_wosize`) inside their large proof contexts.
val infix_parent_le (ms: minor_state) (addr: U64.t)
  : Lemma (ensures U64.v (infix_parent ms addr) <= U64.v addr)
          [SMTPat (infix_parent ms addr)]

/// The header word below `addr` is the infix header of a nursery closure.
/// The conjuncts mirror `GC.Spec.Object.infix_addr_conds` one for one.  Two
/// of them hold of stock OCaml by construction (citations to
/// `ocaml-4.14-unchanged`):
///
///   * `wz >= 2` -- `CLOSUREREC` emits `Make_header (i * 3, Infix_tag, _)`
///     for `i >= 1` (`runtime/interp.c:604`), so the smallest encoded offset
///     is three words.  Two words is all the proof needs; it is what makes it
///     impossible for field 0 of an object to be an infix header.
///   * `minor_tag ms parent == 247` -- *"infix headers can only occur in
///     blocks with tag Closure_tag"* (`runtime/caml/mlvalues.h:225`).
let minor_infix_conds (ms: minor_state) (addr: U64.t) : prop =
  let wz = minor_wosize ms addr in
  let parent = infix_parent ms addr in
  wz >= 2 /\
  wz * 8 <= U64.v addr - 8 /\
  U64.v parent >= 8 /\
  U64.v parent % 8 == 0 /\
  Seq.mem parent (minor_objects ms) /\
  // Infix headers occur only inside closures:
  minor_tag ms parent == 247 /\
  // The infix lies within the parent's body:
  U64.v addr - U64.v parent < minor_wosize ms parent * 8

/// `minor_infix_conds` as a (ghost) boolean, kept opaque so that the many
/// proofs that case on `is_infix_in_minor` do not unfold the object walk.
[@@"opaque_to_smt"]
let minor_infix_at (ms: minor_state) (addr: U64.t) : GTot bool =
  FStar.IndefiniteDescription.strong_excluded_middle (minor_infix_conds ms addr)

val minor_infix_at_iff (ms: minor_state) (addr: U64.t)
  : Lemma (minor_infix_at ms addr <==> minor_infix_conds ms addr)

/// An infix address of the nursery: the run-time test passes, and the header
/// it reads really is a closure's infix header.  An address where the test
/// passes on an ordinary field is no infix address (nor an object): the
/// collection does not follow it as one, and nothing is resolved through it.
let is_infix_in_minor (ms: minor_state) (addr: U64.t) : GTot bool =
  minor_infix_header ms addr && minor_infix_at ms addr

/// What an infix address gives, at every address at once.
val is_infix_in_minor_conds (ms: minor_state)
  : Lemma (forall (addr: U64.t). is_infix_in_minor ms addr ==> minor_infix_conds ms addr)

/// Introduce an infix address from its conditions.
val is_infix_in_minor_intro (ms: minor_state) (addr: U64.t)
  : Lemma (requires minor_infix_header ms addr /\ minor_infix_conds ms addr)
          (ensures is_infix_in_minor ms addr)

/// ---------------------------------------------------------------------------
/// What following a value needs
/// ---------------------------------------------------------------------------
///
/// The minor collection follows a word `v` (a root, the target of a
/// remembered slot, or a scanned field of a nursery object it copies) by
/// run-time guards on the header word below it: `v` is aligned and in the
/// nursery, that header has a positive size whose body fits, and its tag is
/// not `Infix_tag`; a tag of `Infix_tag` instead sends it to the enclosing
/// closure.  The specification forwards `v` iff it is one of `minor_objects`
/// (the walk of the headers from 0 to the bump pointer), or an infix address
/// (`is_infix_in_minor`) of one.
///
/// The two agree at `v` when `v` is followed safely (`minor_follow_ok`): if
/// the guards pass, `v` is an object (`minor_guard_ok`), and if the header
/// word reads as `Infix_tag`, `v` is an infix address (`minor_infix_ok`).
/// Nothing is asked of the addresses the collection never follows: an
/// ordinary field can hold a word that reads as a plausible header
/// (`ref 512` stores `Val_int 512 = 1025`, a header of size 1 and tag 1;
/// `ref 124` stores `249`, which reads as `Infix_tag`), and the address just
/// above such a field is no object, but the collection only reads that word
/// as a header if something points there.
///
/// The collection asks it of its roots (`minor_roots_follow`) and of the
/// scanned fields of nursery objects (`minor_fields_follow`, part of
/// `GC.Gen.HeapInvariant.minor_heap_shape`).  A nursery pointer that resolves
/// to an object -- it is one, or an infix address of one -- is followed safely
/// (`minor_resolve_follow`; what the program's stores and the roots give); so
/// is any word outside the nursery's aligned range
/// (`minor_follow_ok_outside`).

/// The guards pass at `addr` only for a nursery object.
let minor_guard_ok (ms: minor_state) (addr: U64.t) : prop =
  U64.v addr >= 8 /\ U64.v addr < minor_heap_size /\ U64.v addr % 8 == 0 /\
  minor_wosize ms addr > 0 /\
  U64.v addr + minor_wosize ms addr * 8 <= minor_heap_size /\
  minor_tag ms addr <> 249 ==>
  Seq.mem addr (minor_objects ms)

/// A header word below `addr` that reads as `Infix_tag` is a closure's.
let minor_infix_ok (ms: minor_state) (addr: U64.t) : prop =
  minor_infix_header ms addr ==> is_infix_in_minor ms addr

/// `addr` is followed safely.
let minor_follow_ok (ms: minor_state) (addr: U64.t) : prop =
  minor_guard_ok ms addr /\ minor_infix_ok ms addr

/// Every scanned field of a nursery object is followed safely.
[@@"opaque_to_smt"]
let minor_fields_follow (ms: minor_state) : prop =
  forall (obj: U64.t) (j: nat).
    Seq.mem obj (minor_objects ms) /\ j < minor_scan_wosize ms obj ==>
    minor_follow_ok ms (to_minor_offset (minor_read_field ms obj j))

val minor_fields_follow_elim (ms: minor_state) (obj: U64.t) (j: nat)
  : Lemma (requires minor_fields_follow ms /\ Seq.mem obj (minor_objects ms) /\
                    j < minor_scan_wosize ms obj)
          (ensures minor_follow_ok ms (to_minor_offset (minor_read_field ms obj j)))

val minor_fields_follow_intro (ms: minor_state)
  (h: (obj: U64.t) -> (j: nat) ->
      Lemma (requires Seq.mem obj (minor_objects ms) /\ j < minor_scan_wosize ms obj)
            (ensures minor_follow_ok ms (to_minor_offset (minor_read_field ms obj j))))
  : Lemma (minor_fields_follow ms)

/// Every root is followed safely.
[@@"opaque_to_smt"]
let minor_roots_follow (ms: minor_state) (roots: Seq.seq U64.t) : prop =
  forall (r: U64.t). Seq.mem r roots ==> minor_follow_ok ms r

val minor_roots_follow_elim (ms: minor_state) (roots: Seq.seq U64.t) (r: U64.t)
  : Lemma (requires minor_roots_follow ms roots /\ Seq.mem r roots)
          (ensures minor_follow_ok ms r)

val minor_roots_follow_intro (ms: minor_state) (roots: Seq.seq U64.t)
  (h: (r: U64.t) -> Lemma (requires Seq.mem r roots) (ensures minor_follow_ok ms r))
  : Lemma (minor_roots_follow ms roots)

/// A word outside the nursery's aligned range is followed safely: every guard
/// asks for an aligned nursery address.
val minor_follow_ok_outside (ms: minor_state) (addr: U64.t)
  : Lemma (requires ~(U64.v addr >= 8 /\ U64.v addr < minor_heap_size /\ U64.v addr % 8 == 0))
          (ensures minor_follow_ok ms addr)

/// ---------------------------------------------------------------------------
/// Whole-nursery conditions (used by the pages instance only)
/// ---------------------------------------------------------------------------

/// The guards identify objects at *every* address of the nursery, and every
/// word that reads as an infix header is a closure's.  These are much
/// stronger than what the collection needs, and false of ordinary nurseries:
/// after `let r = ref 512`, the address just above `r`'s field passes every
/// guard and is no object; after `let r = ref 124`, it reads as an infix
/// header of size 0.  `GC.Gen` assumes neither (it asks for `minor_follow_ok`
/// where it follows a value); the mark-and-sweep pages instance still states
/// its minor collection with them.  They imply the per-value conditions
/// (`minor_follow_ok_of_complete`).
[@@"opaque_to_smt"]
let minor_guards_complete (ms: minor_state) : prop =
  forall (addr: U64.t). minor_guard_ok ms addr

[@@"opaque_to_smt"]
let minor_infix_wf (ms: minor_state) : prop =
  forall (addr: U64.t). minor_infix_ok ms addr

val minor_follow_ok_of_complete (ms: minor_state) (addr: U64.t)
  : Lemma (requires minor_guards_complete ms /\ minor_infix_wf ms)
          (ensures minor_follow_ok ms addr)

val minor_infix_ok_of_wf (ms: minor_state) (addr: U64.t)
  : Lemma (requires minor_infix_wf ms)
          (ensures minor_infix_ok ms addr)

val minor_fields_follow_of_complete (ms: minor_state)
  : Lemma (requires minor_guards_complete ms /\ minor_infix_wf ms)
          (ensures minor_fields_follow ms)

/// ---------------------------------------------------------------------------
/// Properties
/// ---------------------------------------------------------------------------

/// When addr is an infix sub-object, the parent's value is addr
/// minus the encoded offset (wosize*8).
val infix_parent_value (ms: minor_state) (addr: U64.t)
  : Lemma (requires is_infix_in_minor ms addr)
          (ensures U64.v (infix_parent ms addr) == U64.v addr - minor_wosize ms addr * 8 /\
                   U64.v (infix_parent ms addr) <= U64.v addr)

/// When addr is an infix sub-object, the parent is a valid minor
/// object with expected bounds.
val infix_parent_in_minor_objects (ms: minor_state) (addr: U64.t)
  : Lemma (requires is_infix_in_minor ms addr)
          (ensures (let parent = infix_parent ms addr in
                    Seq.mem parent (minor_objects ms) /\
                    U64.v parent >= 8 /\
                    U64.v parent % 8 == 0 /\
                    minor_wosize ms addr >= 2 /\
                    minor_tag ms parent == 247 /\
                    U64.v addr - U64.v parent < minor_wosize ms parent * 8))

/// Resolve a nursery address: an infix sub-object resolves to its enclosing
/// closure, exactly as `GC.Spec.Object.resolve_object` does in the major heap.
///
/// Stock OCaml creates such pointers on every path that builds a mutually
/// recursive closure small enough for the nursery (`runtime/interp.c:575`,
/// `asmcomp/cmm_helpers.ml:797`, with `Max_young_wosize = 256`), so anything
/// that walks nursery pointers --- the reachability relation, the combined
/// graph, the Cheney forwarding map --- has to name the closure an interior
/// pointer keeps alive rather than dropping it.
let resolve_minor (ms: minor_state) (v: U64.t) : GTot U64.t =
  if is_infix_in_minor ms v then infix_parent ms v else v

/// A non-interior nursery address resolves to itself.
val resolve_minor_non_infix (ms: minor_state) (v: U64.t)
  : Lemma (requires ~(is_infix_in_minor ms v))
          (ensures resolve_minor ms v == v)

/// The resolution of a nursery address is a valid minor object whenever the
/// address is a well-formed infix; for non-infix addresses it is the identity.
val resolve_minor_in_objects (ms: minor_state) (v: U64.t)
  : Lemma (requires is_infix_in_minor ms v)
          (ensures Seq.mem (resolve_minor ms v) (minor_objects ms) /\
                   U64.v (resolve_minor ms v) >= 8 /\
                   U64.v (resolve_minor ms v) % 8 == 0)

val minor_objects_not_infix (ms: minor_state) (addr: U64.t)
  : Lemma (requires minor_wf ms /\ Seq.mem addr (minor_objects ms))
          (ensures minor_tag ms addr <> 249)

/// A nursery address that resolves to an object -- it is one, or an infix
/// address of one -- is followed safely.
val minor_resolve_follow (ms: minor_state) (v: U64.t)
  : Lemma (requires minor_wf ms /\ Seq.mem (resolve_minor ms v) (minor_objects ms))
          (ensures minor_follow_ok ms v)


/// Every object in minor_objects has wosize that fits in the heap
val minor_objects_wosize_bound (ms: minor_state) (obj: U64.t)
  : Lemma (requires Seq.mem obj (minor_objects ms))
          (ensures (minor_wosize ms obj + 1) * 8 <= minor_heap_size)

/// The body of a minor object fits within the heap:
/// obj + wosize*8 <= minor_heap_size (and wosize > 0)
val minor_objects_body_bound (ms: minor_state) (obj: U64.t)
  : Lemma (requires minor_wf ms /\ Seq.mem obj (minor_objects ms))
          (ensures minor_wosize ms obj > 0 /\
                   U64.v obj + minor_wosize ms obj * 8 <= minor_heap_size /\
                   minor_wosize ms obj < minor_heap_size)

/// After allocation, the new object appears in minor_objects
val minor_alloc_success_layout (ms: minor_state) (wosize: nat{wosize > 0 /\ wosize <= max_young_wosize})
                               (tag: nat{tag < 256 /\ tag <> 249})
  : Lemma (requires minor_wf ms /\ minor_can_alloc ms wosize)
          (ensures (let res = minor_alloc_spec ms wosize tag in
                    res.obj_addr == U64.uint_to_t (U64.v ms.bump + 8) /\
                    U64.v res.ms_out.bump == U64.v ms.bump + (wosize + 1) * 8))

val minor_alloc_success_wosize (ms: minor_state) (wosize: nat{wosize > 0 /\ wosize <= max_young_wosize})
                               (tag: nat{tag < 256 /\ tag <> 249})
  : Lemma (requires minor_wf ms /\ minor_can_alloc ms wosize)
          (ensures (let res = minor_alloc_spec ms wosize tag in
                    minor_wosize res.ms_out res.obj_addr == wosize))

val minor_alloc_success_tag (ms: minor_state) (wosize: nat{wosize > 0 /\ wosize <= max_young_wosize})
                            (tag: nat{tag < 256 /\ tag <> 249})
  : Lemma (requires minor_wf ms /\ minor_can_alloc ms wosize)
          (ensures (let res = minor_alloc_spec ms wosize tag in
                    minor_tag res.ms_out res.obj_addr == tag))

val minor_alloc_adds_object (ms: minor_state) (wosize: nat{wosize > 0 /\ wosize <= max_young_wosize})
                            (tag: nat{tag < 256 /\ tag <> 249})
  : Lemma (requires minor_wf ms /\ minor_can_alloc ms wosize)
          (ensures (let res = minor_alloc_spec ms wosize tag in
                    minor_wf res.ms_out /\
                    res.obj_addr <> 0UL /\
                    Seq.mem res.obj_addr (minor_objects res.ms_out)))

/// Allocation preserves existing objects' data
val minor_alloc_preserves_existing (ms: minor_state) 
                                    (wosize: nat{wosize > 0 /\ wosize <= max_young_wosize})
                                    (tag: nat{tag < 256 /\ tag <> 249})
                                    (x: U64.t)
  : Lemma (requires minor_wf ms /\ minor_can_alloc ms wosize /\
                    Seq.mem x (minor_objects ms))
          (ensures (let res = minor_alloc_spec ms wosize tag in
                    Seq.mem x (minor_objects res.ms_out) /\
                    minor_wosize res.ms_out x == minor_wosize ms x /\
                    (forall (i:nat). i < minor_wosize ms x ==>
                      minor_read_field res.ms_out x i == minor_read_field ms x i)))

val minor_alloc_preserves_word_outside_header
  (ms: minor_state)
  (wosize: nat{wosize > 0 /\ wosize <= max_young_wosize})
  (tag: nat{tag < 256 /\ tag <> 249})
  (addr: U64.t{U64.v addr + 8 <= minor_heap_size /\ U64.v addr % 8 == 0})
  : Lemma (requires minor_wf ms /\ minor_can_alloc ms wosize /\
                    U64.v addr <> U64.v ms.bump)
          (ensures (let res = minor_alloc_spec ms wosize tag in
                    minor_read_word res.ms_out.data addr == minor_read_word ms.data addr))

val minor_alloc_fresh_field_read
  (ms: minor_state)
  (wosize: nat{wosize > 0 /\ wosize <= max_young_wosize})
  (tag: nat{tag < 256 /\ tag <> 249})
  (j: nat)
  : Lemma (requires minor_wf ms /\ minor_can_alloc ms wosize /\ j < wosize)
          (ensures (let res = minor_alloc_spec ms wosize tag in
                    let field_addr = U64.uint_to_t (U64.v ms.bump + 8 + j * 8) in
                    minor_read_field res.ms_out res.obj_addr j ==
                    minor_read_word ms.data field_addr))

/// Resetting the minor heap (after collection) clears stale object headers and
/// bodies before making the heap empty again.
val minor_reset (ms: minor_state)
  : Tot (ms':minor_state{
      minor_wf ms' /\
      U64.v ms'.bump == 0 /\
      ms'.data == Seq.create minor_heap_size 0uy
    })

val minor_reset_wosize_zero (ms: minor_state) (addr: U64.t)
  : Lemma (ensures minor_wosize (minor_reset ms) addr == 0)

val minor_reset_objects_empty (ms: minor_state)
  : Lemma (ensures minor_objects (minor_reset ms) == Seq.empty)

val minor_reset_objects_not_mem (ms: minor_state) (addr: U64.t)
  : Lemma (ensures ~(Seq.mem addr (minor_objects (minor_reset ms))))

val minor_reset_no_infix (ms: minor_state) (addr: U64.t)
  : Lemma (ensures ~(minor_infix_header (minor_reset ms) addr) /\
                   ~(is_infix_in_minor (minor_reset ms) addr))

/// The number of minor objects is bounded by minor_heap_size / 16.
/// Each object uses at least 16 bytes (8 for header + 8 for body with wosize >= 1).
/// Since queue_size = minor_heap_size / 8, we get |minor_objects| < queue_size.
val minor_objects_count_bound (ms: minor_state)
  : Lemma (requires minor_wf ms)
          (ensures Seq.length (minor_objects ms) <= minor_heap_size / 16 /\
                   Seq.length (minor_objects ms) < minor_heap_size / 8)

/// ---------------------------------------------------------------------------
/// Defining equations of the chain walk
/// ---------------------------------------------------------------------------
///
/// `minor_chain_valid`, `minor_chain_no_infix` and the object enumeration are
/// abstract, and every ordinary client reasons about them only through
/// `minor_init` and `minor_alloc_spec`.  That is deliberate, but it also puts
/// every nursery that `minor_alloc_spec` cannot build out of reach --- and
/// `minor_alloc_spec` only ever writes a *header*, leaving the body zero.
///
/// In particular it cannot produce a nursery containing an infix header.  That
/// is not because infix headers are unsupported --- `is_infix_in_minor`
/// above recognises them and `resolve_minor` interprets them --- but because an infix
/// header is never a block header.  `minor_alloc_spec`'s `tag <> 249` mirrors
/// OCaml exactly: `CLOSUREREC` (`runtime/interp.c:575`) makes a *single*
/// `Alloc_small(blksize, Closure_tag)` for a whole mutually recursive group and
/// then stores `Make_header(i * 3, Infix_tag, ...)` into the block's *body*.
/// `Alloc_small` is never called with `Infix_tag`.
///
/// So a nursery holding an OCaml interior pointer has to be written out word by
/// word --- as the mutator does, through `GC.Gen.Impl.MinorHeap.minor_write` ---
/// and the three lemmas below are what let such a nursery be checked against
/// `minor_wf`: they are the walk's defining equations and nothing more.
/// `spot/GC.SPOT.MinorInfixHeap` is the only user.

/// The enumeration of the objects laid out between `pos` and `bump`.
/// `minor_objects ms` is this walk started at 0.
val minor_objects_from (data: minor_heap) (pos: nat{pos % 8 == 0})
                       (bump: nat{bump <= minor_heap_size /\ bump % 8 == 0})
  : GTot (seq U64.t)

val minor_objects_from_zero (ms: minor_state)
  : Lemma (requires U64.v ms.bump <= minor_heap_size /\ U64.v ms.bump % 8 == 0)
          (ensures minor_objects ms == minor_objects_from ms.data 0 (U64.v ms.bump))

/// The walk stops once fewer than a header's worth of bytes remain.
val minor_chain_walk_stop
      (data: minor_heap) (pos: nat{pos % 8 == 0})
      (bump: nat{bump <= minor_heap_size /\ bump % 8 == 0})
  : Lemma (requires pos + 8 > bump)
          (ensures minor_chain_valid data pos bump == true /\
                   minor_chain_no_infix data pos bump == true /\
                   minor_objects_from data pos bump == Seq.empty)

/// One step of the walk across a header whose wosize is non-zero and whose
/// successor does not overshoot `bump`.  The successor is passed in already
/// refined so that the conclusion typechecks without appealing to the
/// hypotheses.
val minor_chain_walk_step
      (data: minor_heap)
      (pos: nat{pos % 8 == 0 /\ pos + 8 <= minor_heap_size})
      (bump: nat{bump <= minor_heap_size /\ bump % 8 == 0})
      (next: nat{next % 8 == 0 /\ next <= bump})
  : Lemma
      (requires
        (let hdr = minor_read_word data (U64.uint_to_t pos) in
         let wz = U64.v (U64.shift_right hdr 10ul) in
         pos + 8 <= bump /\ wz > 0 /\ next == pos + (wz + 1) * 8))
      (ensures
        (let hdr = minor_read_word data (U64.uint_to_t pos) in
         let tag = U64.v (U64.logand hdr 0xFFUL) in
         minor_chain_valid data pos bump == minor_chain_valid data next bump /\
         minor_chain_no_infix data pos bump ==
           (tag <> 249 && minor_chain_no_infix data next bump) /\
         minor_objects_from data pos bump ==
           Seq.cons (U64.uint_to_t (pos + 8)) (minor_objects_from data next bump)))
