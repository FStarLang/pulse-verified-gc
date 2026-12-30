/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.Words - used, live, allocated and freed words of a run
/// ---------------------------------------------------------------------------
///
/// GC.Spec.Top has these as sets of blocks; here they are numbers.  All
/// count headers.  `conclusions` below are those of `gc_correct`
/// (GC.Spec.Top.Run); `cyc` is the part of Top's step lemma that its cycle
/// clauses use (GC.Spec.Top.StepBase: a step keeps the heap's size and the
/// size of a block that stays in use).
///
/// Proved, for one step:
///   used_grows      a step that keeps every block in use adds `new_words`
///   new_none        only a direct allocation and a minor collection bring
///                   words into use (clause (5))
///   new_direct      a direct allocation brings in at most its block
///                   (clause (2))

module GC.Spec.Pacing.Words

open GC.Spec.Top.Heap
open GC.Spec.Top.Rep
open GC.Spec.Top.Iface
open GC.Spec.Top.Run
open GC.Spec.Pacing.Sum
module L = FStar.List.Tot
module C = FStar.Classical
module W = GC.Spec.Top.Words
module SB = GC.Spec.Top.StepBase

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

let holds (p: prop) : GTot bool = FStar.IndefiniteDescription.strong_excluded_middle p

/// ---------------------------------------------------------------------------
/// At a point
/// ---------------------------------------------------------------------------

/// The words of block `o`, header included, if it is in use.
let used_at (#c: comps) (x: config c) (o: nat) : GTot nat =
  if in_use_c x o then wz_of (mj x) o + 1 else 0

/// **Used words**: the blocks in use.
let used_words (#c: comps) (x: config c) : GTot nat = sum (mj x).size (used_at x)

let live_at (#c: comps) (x: config c) (o: nat) : GTot nat =
  if is_block (mj x) o && holds (reachable (wv x) o) then wz_of (mj x) o + 1 else 0

/// **Live words**: the major blocks reachable from the roots and the nursery.
let live_words (#c: comps) (x: config c) : GTot nat = sum (mj x).size (live_at x)

/// ---------------------------------------------------------------------------
/// Over a step, and over a run
/// ---------------------------------------------------------------------------

let new_at (#c: comps) (x x': config c) (o: nat) : GTot nat =
  if in_use_c x' o && not (in_use_c x o) then wz_of (mj x') o + 1 else 0

/// The words that come into use from `x` to `x'`.
let new_words (#c: comps) (x x': config c) : GTot nat = sum (mj x').size (new_at x x')

/// **Words allocated by event `i`**: a direct block, or the copies of a minor
/// collection.
let alloc_at (c: comps) (n ny: nat) (es: list event) (i: nat) : GTot nat =
  new_words (at c n ny es i) (at c n ny es (i + 1))

/// Words allocated by the events a .. b-1.
let rec alloc_words (c: comps) (n ny: nat) (es: list event) (a b: nat) : GTot nat (decreases b) =
  if b <= a then 0 else alloc_at c n ny es (b - 1) + alloc_words c n ny es a (b - 1)

let freed_at (c: comps) (n ny: nat) (es: list event) (s j o: nat) : GTot nat =
  if holds (freed_in c n ny es s j o) then wz_of (mj (at c n ny es s)) o + 1 else 0

/// **Words freed by the cycle s..j.**
let freed_words (c: comps) (n ny: nat) (es: list event) (s j: nat) : GTot nat =
  sum (mj (at c n ny es s)).size (freed_at c n ny es s j)

/// ---------------------------------------------------------------------------
/// One step
/// ---------------------------------------------------------------------------

/// A step that keeps every block in use.
let used_grows (#c: comps) (x x': config c)
  : Lemma (requires SB.cyc x x' /\ (forall (o: nat). in_use_c x o ==> in_use_c x' o))
          (ensures used_words x' == used_words x + new_words x x')
  = sum_add (mj x').size (used_at x) (new_at x x') (used_at x')

/// A block that comes into use lies on a word that was free.
let new_was_free (#c: comps) (x x': config c) (o: nat)
  : Lemma (requires SB.cyc x x' /\ well_formed (mj x) /\ well_formed (mj x') /\
                    (forall (z: nat). in_use_c x z ==> in_use_c x' z) /\
                    in_use_c x' o /\ not (in_use_c x o))
          (ensures o < (mj x).size /\ free_word_c x o /\ in_use_word_c x' o)
  = assert (covers (mj x') o o);
    W.word_xor c.a x.ast x.w.cmaj (mj x) o;
    if holds (in_use_word_c x o) then
      eliminate exists (z: nat). covers (mj x) z o /\ in_use_c x z
      with begin
        assert (covers (mj x') z o);
        W.cover_unique (mj x') z o o
      end

/// Clause (5): only EAlloc and EMinor bring words into use.
let new_none (#c: comps) (x: config c) (e: event) (x': config c)
  : Lemma (requires SB.cyc x x' /\ concl_step x e x' /\ well_formed (mj x) /\ well_formed (mj x') /\
                    (forall (o: nat). in_use_c x o ==> in_use_c x' o) /\ ~(EAlloc? e) /\ ~(EMinor? e))
          (ensures new_words x x' == 0)
  = let aux (o: nat) : Lemma (new_at x x' o == 0)
      = if in_use_c x' o && not (in_use_c x o) then new_was_free x x' o in
    C.forall_intro aux;
    sum_zero (mj x').size (new_at x x')

/// Clause (2): EAlloc brings in its block, or nothing.
let new_direct (#c: comps) (x: config c) (sz: size_t) (tag: tag_t) (vs: list value) (x': config c)
  : Lemma (requires alloc_step x sz tag vs x') (ensures new_words x x' <= sz + 1)
  = let (_, _, r) = c.a.alloc x.ph x.w.cmaj x.ast sz tag in
    match r with
    | NoRoom -> sum_zero (mj x').size (new_at x x')
    | Ok o -> sum_one (mj x').size (new_at x x') o
