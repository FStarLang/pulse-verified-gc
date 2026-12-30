/// ---------------------------------------------------------------------------
/// GC.Spec.Pacing.Sum - sums over [0, n), and the words of a nursery
/// ---------------------------------------------------------------------------
///
/// `sum` is GC.Spec.Top.Heap's.  No run here:
///   sum_ext, sum_le, sum_add   pointwise equal, at most, added
///   sum_one                    all but one term are 0
///   sum_image                  every non-zero term of the first sum is at
///                              most a term of the second, a different one
///                              for each: the first sum is at most the second
///   young_le                   the blocks of a nursery, headers included,
///                              take at most its size

module GC.Spec.Pacing.Sum

open GC.Spec.Top.Heap

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

let rec sum_le (n: nat) (f g: nat -> GTot nat)
  : Lemma (requires forall (o: nat). o < n ==> f o <= g o) (ensures sum n f <= sum n g) (decreases n)
  = if n > 0 then sum_le (n - 1) f g

let sum_ext (n: nat) (f g: nat -> GTot nat)
  : Lemma (requires forall (o: nat). o < n ==> f o == g o) (ensures sum n f == sum n g)
  = sum_le n f g; sum_le n g f

let rec sum_add (n: nat) (f g h: nat -> GTot nat)
  : Lemma (requires forall (o: nat). o < n ==> h o == f o + g o) (ensures sum n h == sum n f + sum n g)
          (decreases n)
  = if n > 0 then sum_add (n - 1) f g h

let rec sum_zero (n: nat) (f: nat -> GTot nat)
  : Lemma (requires forall (o: nat). o < n ==> f o == 0) (ensures sum n f == 0) (decreases n)
  = if n > 0 then sum_zero (n - 1) f

/// `f` without its term at `c`.
let skip (f: nat -> GTot nat) (c o: nat) : GTot nat = if o = c then 0 else f o

let rec sum_skip (n: nat) (f: nat -> GTot nat) (c: nat)
  : Lemma (ensures sum n f <= sum n (skip f c) + f c) (decreases n)
  = if n > 0 then begin
      if c = n - 1 then sum_le (n - 1) f (skip f c)
      else sum_skip (n - 1) f c
    end

let sum_one (n: nat) (f: nat -> GTot nat) (c: nat)
  : Lemma (requires forall (o: nat). o < n /\ o <> c ==> f o == 0) (ensures sum n f <= f c)
  = sum_skip n f c;
    sum_zero n (skip f c)

/// The term `z` of `f` is at most the term `q` of `h`, for the `q` below `m`
/// that `fwd` sends to `z`.
let from_below (fwd: nat -> option nat) (h: nat -> GTot nat) (m z v: nat) : prop =
  exists (q: nat). q < m /\ fwd q == Some z /\ v <= h q

let from_shrink (fwd: nat -> option nat) (h: nat -> GTot nat) (m z v: nat)
  : Lemma (requires m > 0 /\ from_below fwd h m z v /\ ~(fwd (m - 1) == Some z /\ v <= h (m - 1)))
          (ensures from_below fwd h (m - 1) z v)
  = ()

let rec sum_image (n: nat) (f: nat -> GTot nat) (fwd: nat -> option nat) (m: nat) (h: nat -> GTot nat)
  : Lemma (requires forall (z: nat). z < n /\ f z > 0 ==> from_below fwd h m z (f z))
          (ensures sum n f <= sum m h) (decreases m)
  = if m = 0 then sum_zero n f
    else begin
      let q : nat = m - 1 in
      match fwd q with
      | Some c ->
        if f c <= h q then begin
          let aux (z: nat) : Lemma (requires z < n /\ skip f c z > 0) (ensures from_below fwd h q z (skip f c z))
            = from_shrink fwd h m z (f z) in
          FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
          sum_image n (skip f c) fwd q h;
          sum_skip n f c
        end else begin
          let aux (z: nat) : Lemma (requires z < n /\ f z > 0) (ensures from_below fwd h q z (f z))
            = from_shrink fwd h m z (f z) in
          FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
          sum_image n f fwd q h
        end
      | None ->
        let aux (z: nat) : Lemma (requires z < n /\ f z > 0) (ensures from_below fwd h q z (f z))
          = from_shrink fwd h m z (f z) in
        FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
        sum_image n f fwd q h
    end

/// ---------------------------------------------------------------------------
/// A nursery
/// ---------------------------------------------------------------------------

/// The words of the block at `o`, if there is one.
let block_at (y: mheap) (o: nat) : nat = if is_block y o then wz_of y o + 1 else 0

/// The words of a nursery's blocks.
let young_words (y: mheap) : GTot nat = sum y.size (block_at y)

/// Two blocks, the first below the second: it ends before it.
let young_before (y: mheap) (k o: nat)
  : Lemma (requires young_ok y /\ is_block y o /\ is_block y k /\ o < k) (ensures o + wz_of y o < k)
  = if o + wz_of y o >= k then begin
      assert (covers y o k);
      assert (covers y k k)
    end

/// If the blocks below `k` end below `m`, they take at most `m` words.
let rec young_upto (y: mheap) (k m: nat)
  : Lemma (requires young_ok y /\ (forall (o: nat). o < k /\ is_block y o ==> o + wz_of y o < m))
          (ensures sum k (block_at y) <= m) (decreases k)
  = if k > 0 then begin
      if is_block y (k - 1) then begin
        FStar.Classical.forall_intro (FStar.Classical.move_requires (young_before y (k - 1)));
        young_upto y (k - 1) (k - 1)
      end else young_upto y (k - 1) m
    end

/// **The blocks of a nursery take at most its size.**
let young_le (y: mheap)
  : Lemma (requires young_ok y) (ensures young_words y <= y.size)
  = young_upto y y.size y.size
