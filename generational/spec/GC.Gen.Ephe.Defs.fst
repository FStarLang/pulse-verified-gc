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
///   * **the ephemeron marking**, at the end of marking (4.14's
///     `mark_ephe_aux`): the data of an ephemeron that marking left non-white
///     and none of whose keys names a white block is darkened, and marking
///     goes on; marking ends when a pass over the list darkens nothing
///     (`darken_go`);
///   * **clean** (4.14's `Phase_clean`), between the end of marking and the
///     sweep: an ephemeron left white is unlinked from the list in place
///     (`prev.link := cur.link`), and in a black one every key naming a white
///     block -- resolved, an interior pointer names its closure -- is set to
///     `caml_ephe_none`, and the data is released (set to `caml_ephe_none`;
///     nothing is freed) if a key was (`clean_go`, `clean_one`).  The data
///     itself is not looked at: once the ephemeron marking has run, the data
///     of a black ephemeron names a white block only if a key does
///     (`data_guarded`);
///   * **the young keys**, after a minor collection: a key slot that held a
///     nursery pointer (the runtime remembers it, `Caml_state->ephe_ref_table`)
///     gets the forwarded address if its target was promoted, and
///     `caml_ephe_none` otherwise (`fix_slots`); the data of an ephemeron one
///     of whose keys was not promoted is set to `caml_ephe_none`
///     (`release_slots`, 4.14's `caml_empty_minor_heap`).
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
module MM = GC.Spec.MarkPhase.Mutator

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

/// Does one of the fields `i .. n-1` of `x` name a white block?
let rec any_dead (g: heap) (x: obj_addr) (i: nat) (n: nat)
  : GTot bool (decreases (n - i)) =
  if i >= n then false
  else
    let p = U64.v x + i * 8 in
    if p + 8 > heap_size then false
    else dead_target g (read_word g (U64.uint_to_t p)) || any_dead g x (i + 1) n

/// **Release** the data (field 1) of `x` when `rel` holds: set it to
/// `none` (4.14's `caml_ephe_clean`, `release_data`).  This drops the
/// ephemeron's reference to the data; it frees nothing.
let clear_data (none: U64.t) (rel: bool) (g: heap) (x: obj_addr) : GTot heap =
  let p = U64.v x + 8 in
  if p + 8 > heap_size || not rel then g
  else write_word g (U64.uint_to_t p) none

/// **The clean of one non-white ephemeron** `x` of `n` fields: every key
/// (fields `2 .. n-1`) naming a white block is set to `none`, and the data
/// released if a key was (4.14's `caml_ephe_clean`).
let clean_one (none: U64.t) (g: heap) (x: obj_addr) (n: nat) : GTot heap =
  let rel = any_dead g x 2 n in
  clear_data none rel (clear_from none g x 2 n) x

/// **The data of `x` names a white block only if a key does**: what the
/// ephemeron marking leaves when it ends (a non-white ephemeron is then
/// not `to_darken`), and what lets the clean release the data on a dead
/// key alone, as 4.14 does, without looking at the data.
let data_guarded (g: heap) (x: obj_addr) : prop =
  dead_target g (field g x 1) == true ==> any_dead g x 2 (U64.v (wosize_of_object x g)) == true

/// ... for every non-white ephemeron of `l`.
let datas_guarded (g: heap) (l: list obj_addr) : prop =
  forall (x: obj_addr). memP x l /\ ~(is_white x g) ==> data_guarded g x

/// The link that points at the current ephemeron: the list head when `prev`
/// is not an object (0), else field 0 of `prev`.
let set_link (g: heap) (hd: U64.t) (prev: U64.t) (v: U64.t) : GTot (heap & U64.t) =
  if is_obj prev then (write_word g (prev <: hp_addr) v, hd) else (g, v)

/// **The clean**, from `cur` (with `prev` the last ephemeron kept, 0 for
/// none), for at most `fuel` ephemerons: the heap and the list head it
/// leaves.  A white ephemeron is unlinked; a black (any non-white) one is
/// cleaned (`clean_one`) and becomes `prev`.  It stops at a word that is not an object address (the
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
      let g' = clean_one none g x (U64.v (wosize_of_object x g)) in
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

/// ---------------------------------------------------------------------------
/// The data after a minor collection
/// ---------------------------------------------------------------------------

/// The forwarded address of the block of a nursery key `v` with delta `d`,
/// 0 if the minor collection did not promote it (`fixed_key`'s test).
let key_fwd (fwd: Promote.forwarding_map) (v: U64.t) (d: U64.t) : GTot U64.t =
  let off = GBase.to_minor_offset v in
  let p = U64.uint_to_t ((U64.v off - U64.v d) % pow2 64) in
  if U64.v d <= U64.v off && Promote.is_minor_pointer p then fwd p else 0UL

let fixed_key_fwd (none: U64.t) (fwd: Promote.forwarding_map) (v: U64.t) (d: U64.t)
  : Lemma (fixed_key none fwd v d ==
           (if key_fwd fwd v d <> 0UL then U64.add_mod (key_fwd fwd v d) d else none))
  = ()

/// **The minor collection dropped the key at slot `s`**: it holds, after the
/// collection (before the pass), a nursery pointer whose block was not
/// promoted.
let key_dropped (fwd: Promote.forwarding_map) (g: heap) (s: U64.t) (d: U64.t) : GTot bool =
  if U64.v s >= heap_size || U64.v s % 8 <> 0 then false
  else
    let v = read_word g (s <: hp_addr) in
    GB.is_young v && key_fwd fwd v d = 0UL

/// The drop flag of a slot, as the bridge holds it (1 dropped, 0 not).
let drop_flag (fwd: Promote.forwarding_map) (g: heap) (s: U64.t) (d: U64.t) : GTot U64.t =
  if key_dropped fwd g s d then 1UL else 0UL

/// The data slot `e` of the ephemeron whose key was dropped (`dr <> 0`)
/// gets `none`.
let release_one (none: U64.t) (g: heap) (e: U64.t) (dr: U64.t) : GTot heap =
  if dr = 0UL || U64.v e >= heap_size || U64.v e % 8 <> 0 then g
  else write_word g (e <: hp_addr) none

/// The data slots `i .. n-1`, with their drop flags (4.14's
/// `caml_empty_minor_heap`: a key not copied clears the data).
let rec release_slots (none: U64.t) (g: heap) (es drs: seq U64.t) (i n: nat)
  : GTot heap (decreases (n - i)) =
  if i >= n || i >= Seq.length es || i >= Seq.length drs then g
  else release_slots none (release_one none g (Seq.index es i) (Seq.index drs i)) es drs (i + 1) n

/// ---------------------------------------------------------------------------
/// The ephemeron marking
/// ---------------------------------------------------------------------------

/// **The data of `x` is to be darkened**: `x` is not white, none of its keys
/// names a white block (4.14's `mark_ephe_aux`: a key that is not set holds
/// `caml_ephe_none`, which names nothing), and the data names a white block.
let to_darken (g: heap) (x: obj_addr) : GTot bool =
  not (is_white x g) && not (any_dead g x 2 (U64.v (wosize_of_object x g))) &&
  dead_target g (field g x 1)

/// **A pass of the ephemeron marking** over the list from `cur`, for at most
/// `fuel` ephemerons: the heap with the data of every ephemeron `to_darken`
/// darkened (`MM.darken`, 4.14's `caml_darken`), and whether any was.
let rec darken_go (g: heap) (cur: U64.t) (fuel: nat) : GTot (heap & bool) (decreases fuel) =
  if fuel = 0 || not (is_obj cur) then (g, false)
  else
    let x : obj_addr = cur in
    let nx = read_word g x in
    let d = to_darken g x in
    let g1 = if d then MM.darken g (field g x 1) else g in
    let (g2, c) = darken_go g1 nx (fuel - 1) in
    (g2, d || c)

/// **When the ephemeron marking ends**, nothing listed is `to_darken`: the
/// data of every non-white one is guarded by its keys.
let not_to_darken_guarded (g: heap) (l: list obj_addr)
  : Lemma (requires forall (x: obj_addr). memP x l ==> not (to_darken g x))
          (ensures datas_guarded g l)
  = ()
