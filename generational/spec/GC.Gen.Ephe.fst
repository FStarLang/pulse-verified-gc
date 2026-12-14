/// ---------------------------------------------------------------------------
/// GC.Gen.Ephe - weak arrays: the list of ephemerons, and what the collector
/// keeps of it
/// ---------------------------------------------------------------------------
///
/// The list of ephemerons from `caml_ephe_list_head` is modelled as the
/// ghost list of the blocks it threads through field 0 (`chain`): each an
/// allocated major block of `Abstract_tag` with a link and a data field,
/// the last one's link 0.  **`ephe_ok`** is the memory-safety invariant of
/// weak arrays: the list is such a chain, and every field after the link
/// (the data and the keys) of every listed ephemeron is `key_ok`: not a
/// pointer (an immediate, `caml_ephe_none`, a static), a major pointer to an
/// allocated block (resolved: an interior pointer names its closure; what
/// counts as free is the phase's), or a nursery pointer to a nursery object.
///
/// The collector's passes over them (`GC.Gen.Ephe.Defs`):
///
///   * `clean_ok`: the clean, right after marking (nothing grey, the nursery
///     empty), leaves the list of the ephemerons that were not white, in
///     order, with every field naming a white block erased -- `ephe_ok` at
///     the start of the sweep (`free_incremental zero_addr`: a white block is
///     pending free).  It changes only the links of listed ephemerons and
///     the fields of listed black ones that named white blocks, to `none`
///     (**erasure soundness**, `clean_changes`);
///   * `ephe_transport`: a change that keeps every allocated block allocated
///     with its size, tag and fields (marking, a sweep slice, promotion)
///     keeps `ephe_ok`.

module GC.Gen.Ephe

open FStar.Seq
open FStar.List.Tot
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.MinorHeap
open GC.Gen.Ephe.Defs

module U64 = FStar.UInt64
module SPI = GC.Spec.SweepPhase.Intrinsic
module SPM = GC.Spec.SweepPhase.Mutator
module GB = GC.Gen.Barrier
module GBase = GC.Gen.Base
module L = FStar.List.Tot
module W = GC.Spec.Walk

/// ---------------------------------------------------------------------------
/// The list
/// ---------------------------------------------------------------------------

/// An ephemeron: an allocated (not free) block of `Abstract_tag` with at
/// least a link and a data field, inside the heap.
let is_ephe (free: free_def) (g: heap) (x: obj_addr) : prop =
  in_use free g x /\ tag_of_object x g == abstract_tag /\
  U64.v (wosize_of_object x g) >= 2 /\
  U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size

/// `k` is the list of blocks from `p` along the links to `q`.
let rec segment (free: free_def) (g: heap) (p: U64.t) (k: list obj_addr) (q: U64.t)
  : Tot prop (decreases k) =
  match k with
  | [] -> p == q
  | x :: tl -> p == x /\ is_ephe free g x /\ segment free g (field g x 0) tl q

/// **The list from `p`**: the links end at 0.
let chain (free: free_def) (g: heap) (p: U64.t) (l: list obj_addr) : prop =
  segment free g p l 0UL

/// What a field after the link of a listed ephemeron may hold.
let key_ok (free: free_def) (ms: minor_state) (g: heap) (v: U64.t) : prop =
  SPI.storable free g v /\
  (GB.is_young v ==> Seq.mem (resolve_minor ms (GBase.to_minor_offset v)) (minor_objects ms))

let keys_ok (free: free_def) (ms: minor_state) (g: heap) (x: obj_addr) : prop =
  forall (i: nat). 1 <= i /\ i < U64.v (wosize_of_object x g) ==> key_ok free ms g (field g x i)

/// **The invariant of weak arrays.**
let ephe_ok (none: U64.t) (free: free_def) (ms: minor_state) (g: heap) (hd: U64.t) (l: list obj_addr) : prop =
  none_ok none /\ chain free g hd l /\ L.noRepeats l /\
  (forall (x: obj_addr). L.memP x l ==> keys_ok free ms g x)

/// ---------------------------------------------------------------------------
/// Fields and bodies
/// ---------------------------------------------------------------------------

/// The address of field `i` of `x`, inside its block.
let field_addr (g: heap) (x: obj_addr) (i: nat)
  : Pure hp_addr (requires U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size /\
                           i < U64.v (wosize_of_object x g))
                 (ensures fun a -> U64.v a == U64.v x + i * 8)
  = U64.uint_to_t (U64.v x + i * 8)

let field_at (g: heap) (x: obj_addr) (i: nat)
  : Lemma (requires U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size /\
                    i < U64.v (wosize_of_object x g))
          (ensures field g x i == read_word g (field_addr g x i) /\
                   SPM.in_body g x (field_addr g x i))
  = ()

/// A write into the body of an allocated block that is not a closure.
let body_write_pre (g: heap) (x: obj_addr) (i: nat) : prop =
  Seq.mem x (objects zero_addr g) /\ ~(is_blue x g) /\ ~(is_closure x g) /\
  U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size /\
  i < U64.v (wosize_of_object x g)

/// Two different word addresses do not overlap.
let aligned_apart (a b: nat)
  : Lemma (requires a % 8 == 0 /\ b % 8 == 0 /\ a <> b) (ensures a + 8 <= b \/ b + 8 <= a)
  = ()

#push-options "--z3rlimit 40"
/// **What a body write keeps**: the walk and every header (`same_heads`),
/// so every block's colour, size, tag and freeness; every field of every
/// other block; what a storable word names.
let body_write (g: heap) (fp: U64.t) (x: obj_addr) (i: nat) (v: U64.t)
  : Lemma (requires body_write_pre g x i)
          (ensures (let g' = write_word g (field_addr g x i) v in
                    SPI.same_heads g g' /\
                    objects zero_addr g' == objects zero_addr g /\
                    (forall (y: obj_addr). Seq.mem y (objects zero_addr g) ==>
                       read_word g' (hd_address y) == read_word g (hd_address y)) /\
                    field g' x i == v /\
                    (forall (j: nat). j <> i ==> field g' x j == field g x j) /\
                    (forall (y: obj_addr) (j: nat). Seq.mem y (objects zero_addr g) /\ y <> x /\
                       j < U64.v (wosize_of_object y g) ==> field g' y j == field g y j)))
  = let a = field_addr g x i in
    let g' = write_word g a v in
    SPM.in_body_block g x a;
    SPI.colour_of g x;
    SPI.body_write g fp (hd_address x) a v;
    SPI.same_heads_facts g g';
    read_write_same g a v;
    let other_x (j: nat) : Lemma (j <> i ==> field g' x j == field g x j)
      = let p = U64.v x + j * 8 in
        if j <> i && p + 8 <= heap_size then begin
          FStar.Math.Lemmas.lemma_mod_plus (U64.v x) j 8;
          aligned_apart (U64.v a) p;
          read_write_different g a (U64.uint_to_t p) v
        end
    in
    FStar.Classical.forall_intro other_x;
    let other_y (y: obj_addr) (j: nat)
      : Lemma (Seq.mem y (objects zero_addr g) /\ y <> x /\ j < U64.v (wosize_of_object y g) ==>
               field g' y j == field g y j)
      = let p = U64.v y + j * 8 in
        if Seq.mem y (objects zero_addr g) && y <> x && j < U64.v (wosize_of_object y g) &&
           p + 8 <= heap_size then begin
          FStar.Math.Lemmas.lemma_mod_plus (U64.v y) j 8;
          let b : hp_addr = U64.uint_to_t p in
          SPM.other_body g x y a;
          FStar.Math.Lemmas.lemma_mult_lt_right 8 j (U64.v (wosize_of_object y g));
          assert (SPM.in_body g y b);
          SPM.in_body_block g y b;
          aligned_apart (U64.v a) (U64.v b);
          read_write_different g a b v
        end
    in
    FStar.Classical.forall_intro_2 other_y
#pop-options

/// ---------------------------------------------------------------------------
/// Headers and frames
/// ---------------------------------------------------------------------------

/// An object whose header word is the same in `g'` has the same size, tag
/// and colour there.
let same_header (g g': heap) (x: obj_addr)
  : Lemma (requires read_word g' (hd_address x) == read_word g (hd_address x))
          (ensures wosize_of_object x g' == wosize_of_object x g /\
                   tag_of_object x g' == tag_of_object x g /\
                   is_white x g' == is_white x g /\ is_blue x g' == is_blue x g /\
                   is_closure x g' == is_closure x g)
  = wosize_of_object_spec x g; wosize_of_object_spec x g';
    tag_of_object_spec x g; tag_of_object_spec x g';
    color_of_object_spec x g; color_of_object_spec x g';
    is_white_iff x g; is_white_iff x g'; is_blue_iff x g; is_blue_iff x g';
    is_closure_spec x g; is_closure_spec x g'

/// A block of `Abstract_tag` inside the heap, allocated (not blue).
let eblock (g: heap) (x: obj_addr) : prop =
  Seq.mem x (objects zero_addr g) /\ ~(is_blue x g) /\ tag_of_object x g == abstract_tag /\
  U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size

let eblock_of_ephe (free: free_def) (g: heap) (x: obj_addr)
  : Lemma (requires free_def_ok free /\ is_ephe free g x) (ensures eblock g x)
  = in_use_not_blue free g x

/// An ephemeron is not a closure.
let eblock_not_closure (g: heap) (x: obj_addr)
  : Lemma (requires eblock g x) (ensures ~(is_closure x g))
  = is_closure_spec x g; closure_tag_val ()

/// Two different word addresses do not overlap; a write changes one word.
let write_other (g: heap) (a b: hp_addr) (v: U64.t)
  : Lemma (requires a <> b) (ensures read_word (write_word g a v) b == read_word g b)
  = aligned_apart (U64.v a) (U64.v b); read_write_different g a b v

/// The bodies of two different objects are disjoint.
let bodies_disjoint (g: heap) (x y: obj_addr) (a: hp_addr)
  : Lemma (requires Seq.mem x (objects zero_addr g) /\ Seq.mem y (objects zero_addr g) /\ x <> y /\
                    SPM.in_body g x a)
          (ensures ~(SPM.in_body g y a))
  = SPM.other_body g x y a;
    FStar.Classical.move_requires (SPM.in_body_block g y) a

/// Field `i` of `x` is the word at `x + 8 i`, in its body.
let field_in_body (g: heap) (x: obj_addr) (i: nat)
  : Lemma (requires U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size /\
                    i < U64.v (wosize_of_object x g))
          (ensures (let p = U64.v x + i * 8 in
                    p + 8 <= heap_size /\ p % 8 == 0 /\
                    field g x i == read_word g (U64.uint_to_t p) /\
                    SPM.in_body g x (U64.uint_to_t p)))
  = FStar.Math.Lemmas.lemma_mult_lt_right 8 i (U64.v (wosize_of_object x g));
    FStar.Math.Lemmas.lemma_mod_plus (U64.v x) i 8

/// `g'` agrees with `g` outside the bodies (in `g`) of the blocks of `s`.
let outside (g: heap) (s: list obj_addr) (g': heap) : prop =
  forall (b: hp_addr). (forall (x: obj_addr). L.memP x s ==> ~(SPM.in_body g x b)) ==>
    read_word g' b == read_word g b

/// **Headers and closures kept**: a change that keeps every header and
/// touches only bodies of ephemerons keeps what a storable word names.
let heads_kept_outside (free: free_def) (g g': heap) (s: list obj_addr)
  : Lemma (requires SPI.same_heads g g' /\ outside g s g' /\ (forall (x: obj_addr). L.memP x s ==> eblock g x))
          (ensures SPI.heads_kept free g g')
  = SPI.same_heads_facts g g';
    let aux (y: obj_addr)
      : Lemma (in_use free g y ==>
                 read_word g' (hd_address y) == read_word g (hd_address y) /\
                 (is_closure y g ==> SPI.same_block g g' (hd_address y)))
      = if in_use free g y && is_closure y g then begin
          let q = hd_address y in
          let inner (a: hp_addr)
            : Lemma (U64.v q < U64.v a /\ U64.v a < W.bnext g q ==> read_word g' a == read_word g a)
            = if U64.v q < U64.v a && U64.v a < W.bnext g q then begin
                let notin (x: obj_addr)
                  : Lemma (requires L.memP x s /\ SPM.in_body g x a) (ensures False)
                  = eblock_not_closure g x;
                    SPM.other_body g x y a
                in
                FStar.Classical.forall_intro (FStar.Classical.move_requires notin)
              end
          in
          FStar.Classical.forall_intro inner
        end
    in
    FStar.Classical.forall_intro aux

/// **What a storable word names is unchanged**, white or not, across such a
/// change.
let dead_target_kept (g g': heap) (s: list obj_addr) (v: U64.t)
  : Lemma (requires SPI.storable free_stw g v /\ no_infix_block g /\
                    SPI.same_heads g g' /\ outside g s g' /\ (forall (x: obj_addr). L.memP x s ==> eblock g x))
          (ensures dead_target g' v == dead_target g v /\ SPI.storable free_stw g' v)
  = free_stw_ok ();
    heads_kept_outside free_stw g g' s;
    SPM.same_heads_part4 g g';
    SPI.same_heads_facts g g';
    SPI.storable_transfer g g' free_stw free_stw v;
    if is_pointer v then begin
      let r = resolve_object (v <: obj_addr) g in
      same_header g g' r
    end

/// ---------------------------------------------------------------------------
/// Clearing the fields of one ephemeron
/// ---------------------------------------------------------------------------

/// An object of `g0` is one of `g`, with its header, if `g` keeps the heads.
let same_heads_obj (g0 g: heap) (x: obj_addr)
  : Lemma (requires SPI.same_heads g0 g /\ Seq.mem x (objects zero_addr g0))
          (ensures Seq.mem x (objects zero_addr g) /\
                   read_word g (hd_address x) == read_word g0 (hd_address x) /\
                   wosize_of_object x g == wosize_of_object x g0 /\
                   tag_of_object x g == tag_of_object x g0 /\
                   is_white x g == is_white x g0 /\ is_blue x g == is_blue x g0 /\
                   is_closure x g == is_closure x g0)
  = SPI.same_heads_facts g0 g; same_header g0 g x

/// What the clean leaves in field `i` of a kept ephemeron `x`: the field as
/// it was, naming no white block, or `none` where it named one.
let cleared (none: U64.t) (g0 g: heap) (x: obj_addr) (i: nat) : prop =
  (field g x i == field g0 x i /\ ~(dead_target g0 (field g0 x i))) \/
  (field g x i == none /\ dead_target g0 (field g0 x i))

/// The fields after the link of `x` are storable (stop-the-world: not blue).
let keys_storable (g: heap) (x: obj_addr) : prop =
  forall (i: nat). 1 <= i /\ i < U64.v (wosize_of_object x g) ==> SPI.storable free_stw g (field g x i)

#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
let rec clear_from_ok (none: U64.t) (g0 g: heap) (s: list obj_addr) (x: obj_addr) (i n: nat)
  : Lemma (requires none_ok none /\ no_infix_block g0 /\
                    L.memP x s /\ (forall (y: obj_addr). L.memP y s ==> eblock g0 y) /\
                    SPI.same_heads g0 g /\ outside g0 s g /\
                    1 <= i /\ n <= U64.v (wosize_of_object x g0) /\
                    keys_storable g0 x /\
                    (forall (j: nat). i <= j /\ j < n ==> field g x j == field g0 x j))
          (ensures (let g' = clear_from none g x i n in
                    SPI.same_heads g0 g' /\ outside g0 s g' /\
                    (forall (b: hp_addr). ~(U64.v x + i * 8 <= U64.v b /\ U64.v b < U64.v x + n * 8) ==>
                       read_word g' b == read_word g b) /\
                    (forall (j: nat). i <= j /\ j < n ==> cleared none g0 g' x j)))
          (decreases (n - i))
  = if i >= n then ()
    else begin
      same_heads_obj g0 g x;
      field_in_body g0 x i;
      let p = U64.v x + i * 8 in
      let a : hp_addr = U64.uint_to_t p in
      let v = read_word g a in
      assert (v == field g0 x i);
      dead_target_kept g0 g s v;
      let g1 = if dead_target g v then write_word g a none else g in
      if dead_target g v then begin
        eblock_not_closure g0 x;
        body_write g 0UL x i none;
        SPM.same_heads_trans g0 g g1;
        read_write_same g a none;
        let fr (b: hp_addr) : Lemma (b <> a ==> read_word g1 b == read_word g b)
          = if b <> a then write_other g a b none in
        FStar.Classical.forall_intro fr
      end;
      let still (j: nat) : Lemma (i + 1 <= j /\ j < n ==> field g1 x j == field g0 x j)
        = if i + 1 <= j && j < n then field_in_body g0 x j in
      FStar.Classical.forall_intro still;
      clear_from_ok none g0 g1 s x (i + 1) n;
      let g' = clear_from none g x i n in
      assert (g' == clear_from none g1 x (i + 1) n);
      assert ((i + 1) * 8 == i * 8 + 8);
      assert (~(U64.v x + (i + 1) * 8 <= U64.v a /\ U64.v a < U64.v x + n * 8));
      assert (read_word g' a == read_word g1 a);
      assert (field g' x i == read_word g' a);
      assert (field g0 x i == v);
      assert (cleared none g0 g' x i);
      let all (j: nat) : Lemma (i <= j /\ j < n ==> cleared none g0 g' x j) = () in
      FStar.Classical.forall_intro all
    end
#pop-options
