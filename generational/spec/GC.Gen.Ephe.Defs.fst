/// ---------------------------------------------------------------------------
/// GC.Gen.Ephe.Defs - weak arrays: the list of ephemerons, and what the
/// collector does to them
/// ---------------------------------------------------------------------------
///
/// OCaml 4.14 represents a weak array of length `n` (`Weak.create n`) as an
/// ephemeron with `n` keys and no data (runtime/caml/weak.h): a major block
/// with `Abstract_tag` (251, no-scan) and `n + 2` fields,
///
///   field 0        the link to the next ephemeron (`CAML_EPHE_LINK_OFFSET`)
///   field 1        the data (`CAML_EPHE_DATA_OFFSET`; `caml_ephe_none` for a
///                  weak array)
///   fields 2..n+1  the keys (`CAML_EPHE_FIRST_KEY`); `caml_ephe_none` when
///                  unset.
///
/// Every ephemeron is created in the major heap (`caml_alloc_shr`) and pushed
/// onto a list threaded through field 0, from the C global
/// `caml_ephe_list_head`, ending at 0.  `caml_ephe_none` is a static outside
/// both heaps (`none_ok`).  The collector never scans an ephemeron's fields (its
/// tag is no-scan), so a key keeps nothing alive.  Two collector passes
/// look at them instead:
///
///   * **clean** (4.14's `Phase_clean`), between the end of marking and the
///     sweep: an ephemeron left white is unlinked from the list in place
///     (`prev.link := cur.link`), and in a black one every field (data and
///     keys) naming a white block -- resolved, an interior pointer names its
///     closure -- is set to `caml_ephe_none` (`clean_go`);
///   * **the young keys**, after a minor collection: a key slot that held a
///     nursery pointer (the runtime remembers it, `Caml_state->ephe_ref_table`)
///     gets the forwarded address if its target was promoted, and
///     `caml_ephe_none` otherwise (`fix_slots`).
///
/// Both are total functions over any heap, with the run-time checks of the
/// Pulse code (`GC.Gen.Impl.Ephe`), which computes exactly them.  What they
/// do to a well-formed list is in `GC.Gen.Ephe`.

module GC.Gen.Ephe.Defs

open FStar.Seq
open FStar.List.Tot
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.MinorHeap

module U64 = FStar.UInt64
module SPI = GC.Spec.SweepPhase.Intrinsic
module GB = GC.Gen.Barrier
module GBase = GC.Gen.Base
module Promote = GC.Gen.Promote

/// ---------------------------------------------------------------------------
/// Words
/// ---------------------------------------------------------------------------

/// `Abstract_tag`: an ephemeron's tag (no-scan).
let abstract_tag : U64.t = 251UL

/// `caml_ephe_none` is neither a major pointer nor a nursery pointer.
let none_ok (none: U64.t) : prop =
  ~(is_pointer none) /\ ~(GB.is_young none)

/// A word that may be the address of a major object: what the Pulse code
/// checks before it follows a link.
let is_obj (v: U64.t) : bool =
  U64.v v >= 8 && U64.v v < heap_size && U64.v v % 8 = 0

/// The `i`-th field of the major object `x` (0 out of the heap).
let field (g: heap) (x: obj_addr) (i: nat) : GTot U64.t =
  let p = U64.v x + i * 8 in
  if p + 8 <= heap_size then read_word g (U64.uint_to_t p) else 0UL

/// A field naming a white block (resolved): what the clean erases.
let dead_target (g: heap) (v: U64.t) : GTot bool =
  is_pointer v && is_white (resolve_object (v <: obj_addr) g) g

/// ---------------------------------------------------------------------------
/// The clean
/// ---------------------------------------------------------------------------

/// Erase the fields `i .. n-1` of `x` that name white blocks.
let rec clear_from (none: U64.t) (g: heap) (x: obj_addr) (i: nat) (n: nat)
  : GTot heap (decreases (n - i)) =
  if i >= n then g
  else
    let p = U64.v x + i * 8 in
    if p + 8 > heap_size then g
    else
      let a : hp_addr = U64.uint_to_t p in
      let g' = if dead_target g (read_word g a) then write_word g a none else g in
      clear_from none g' x (i + 1) n

/// The link that points at the current ephemeron: the list head when `prev`
/// is not an object (0), else field 0 of `prev`.
let set_link (g: heap) (hd: U64.t) (prev: U64.t) (v: U64.t) : GTot (heap & U64.t) =
  if is_obj prev then (write_word g (prev <: hp_addr) v, hd) else (g, v)

/// **The clean**, from `cur` (with `prev` the last ephemeron kept, 0 for
/// none), for at most `fuel` ephemerons: the heap and the list head it
/// leaves.  A white ephemeron is unlinked; a black (any non-white) one has
/// its dead fields erased, from field 1 (its data, then its keys), and
/// becomes `prev`.  It stops at a word that is not an object address (the
/// list ends at 0, the initial `caml_ephe_list_head`), or when the fuel runs
/// out.
let rec clean_go (none: U64.t) (g: heap) (hd: U64.t) (prev: U64.t) (cur: U64.t) (fuel: nat)
  : GTot (heap & U64.t) (decreases fuel) =
  if fuel = 0 || not (is_obj cur) then (g, hd)
  else
    let x : obj_addr = cur in
    let nx = read_word g x in
    if is_white x g then
      let (g', hd') = set_link g hd prev nx in
      clean_go none g' hd' prev nx (fuel - 1)
    else
      let g' = clear_from none g x 1 (U64.v (wosize_of_object x g)) in
      clean_go none g' hd cur nx (fuel - 1)

/// The clean of the whole list from the head `hd`.
let clean (none: U64.t) (g: heap) (hd: U64.t) (fuel: nat) : GTot (heap & U64.t) =
  clean_go none g hd 0UL hd fuel

/// ---------------------------------------------------------------------------
/// The young keys after a minor collection
/// ---------------------------------------------------------------------------

/// The offset from a nursery value to the start of its block, read in the
/// nursery before the collection: for an interior (infix) pointer, the offset
/// back to its closure (`GC.Gen.MinorHeap.infix_parent`), else 0.
let delta_fits (wz: nat) (off: nat)
  : Lemma (requires wz <= off / 8 /\ off < pow2 64) (ensures wz * 8 <= off /\ wz * 8 < pow2 64)
  = FStar.Math.Lemmas.lemma_mult_le_right 8 wz (off / 8);
    FStar.Math.Lemmas.lemma_div_mod off 8

let delta_of (wz: nat) (off: U64.t{wz <= U64.v off / 8}) : (d: U64.t{U64.v d == wz * 8 /\ U64.v d <= U64.v off}) =
  delta_fits wz (U64.v off);
  U64.uint_to_t (wz * 8)

let key_delta (ms: minor_state) (v: U64.t) : GTot U64.t =
  let off = GBase.to_minor_offset v in
  let wz : nat = minor_wosize ms off in
  if is_infix_in_minor ms off && wz <= U64.v off / 8
  then delta_of wz off
  else 0UL

/// The delta of a remembered key slot (0 unless it holds a nursery pointer).
let slot_delta (ms: minor_state) (g: heap) (s: U64.t) : GTot U64.t =
  if U64.v s >= heap_size || U64.v s % 8 <> 0 then 0UL
  else
    let v = read_word g (s <: hp_addr) in
    if GB.is_young v then key_delta ms v else 0UL

/// What a nursery key `v` with delta `d` becomes: the forwarded address of
/// its block plus `d` (an interior pointer is re-applied to its closure's
/// promoted copy, as the minor collection does) if the minor collection
/// promoted the block, `none` otherwise.
let fixed_key (none: U64.t) (fwd: Promote.forwarding_map) (v: U64.t) (d: U64.t) : GTot U64.t =
  let off = GBase.to_minor_offset v in
  let p = U64.uint_to_t ((U64.v off - U64.v d) % pow2 64) in
  let f = if U64.v d <= U64.v off && Promote.is_minor_pointer p then fwd p else 0UL in
  if f <> 0UL then U64.add_mod f d else none

/// One remembered key slot, with `d` its delta: a nursery pointer becomes
/// `fixed_key`; any other word stays.
let fix_one (none: U64.t) (fwd: Promote.forwarding_map) (g: heap) (s: U64.t) (d: U64.t) : GTot heap =
  if U64.v s >= heap_size || U64.v s % 8 <> 0 then g
  else
    let a : hp_addr = s in
    let v = read_word g a in
    if GB.is_young v then write_word g a (fixed_key none fwd v d)
    else g

/// The slots `i .. n-1`, with their deltas.
let rec fix_slots (none: U64.t) (fwd: Promote.forwarding_map) (g: heap) (slots deltas: seq U64.t) (i n: nat)
  : GTot heap (decreases (n - i)) =
  if i >= n || i >= Seq.length slots || i >= Seq.length deltas then g
  else fix_slots none fwd (fix_one none fwd g (Seq.index slots i) (Seq.index deltas i)) slots deltas (i + 1) n
