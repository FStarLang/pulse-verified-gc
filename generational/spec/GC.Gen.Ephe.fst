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
///     order, with every key naming a white block erased, and the data
///     released (set to `none`) when a key was -- `ephe_ok` at the start of
///     the sweep (`free_incremental zero_addr`: a white block is pending
///     free), given that the data of a listed black ephemeron names a white
///     block only if a key does (`datas_guarded`, what the ephemeron marking
///     leaves).  It changes only the links of listed ephemerons, the keys of
///     listed black ones that named white blocks, and the data of one a key
///     of which did, to `none` (**erasure soundness**);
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
  U64.v (wosize_of_object x g) >= 2 /\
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

/// Whether the clean releases the data (field 1) of a kept ephemeron `x`:
/// when a key named a white block (4.14's `caml_ephe_clean`).  Releasing
/// sets the data to `none`; it frees nothing.  What the clean leaves there:
/// the data as it was if no key named a white block, `none` otherwise.
let data_rel (g0: heap) (x: obj_addr) : GTot bool =
  any_dead g0 x 2 (U64.v (wosize_of_object x g0))

let data_cleared (none: U64.t) (g0 g: heap) (x: obj_addr) : prop =
  (field g x 1 == field g0 x 1 /\ ~(data_rel g0 x)) \/
  (field g x 1 == none /\ data_rel g0 x)

/// The fields after the link of `x` are storable (stop-the-world: not blue).
let keys_storable (g: heap) (x: obj_addr) : prop =
  forall (i: nat). 1 <= i /\ i < U64.v (wosize_of_object x g) ==> SPI.storable free_stw g (field g x i)

/// One step of `clear_from`.
let clear_at (none: U64.t) (g: heap) (x: obj_addr) (i: nat) : GTot heap =
  let p = U64.v x + i * 8 in
  if p + 8 > heap_size then g
  else
    let a : hp_addr = U64.uint_to_t p in
    if dead_target g (read_word g a) then write_word g a none else g

let clear_from_step (none: U64.t) (g: heap) (x: obj_addr) (i n: nat)
  : Lemma (requires i < n)
          (ensures clear_from none g x i n ==
                   (if U64.v x + i * 8 + 8 > heap_size then g
                    else clear_from none (clear_at none g x i) x (i + 1) n))
  = ()

let clear_from_base (none: U64.t) (g: heap) (x: obj_addr) (i n: nat)
  : Lemma (requires i >= n) (ensures clear_from none g x i n == g)
  = ()

[@@"opaque_to_smt"]
let clear_pre (none: U64.t) (g0 g: heap) (s: list obj_addr) (x: obj_addr) : prop =
  none_ok none /\ no_infix_block g0 /\
  L.memP x s /\ (forall (y: obj_addr). L.memP y s ==> eblock g0 y) /\
  SPI.same_heads g0 g /\ outside g0 s g /\ keys_storable g0 x

#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let clear_at_ok (none: U64.t) (g0 g: heap) (s: list obj_addr) (x: obj_addr) (i: nat)
  : Lemma (requires clear_pre none g0 g s x /\ 1 <= i /\ i < U64.v (wosize_of_object x g0) /\
                    field g x i == field g0 x i)
          (ensures (let g1 = clear_at none g x i in
                    U64.v x + i * 8 + 8 <= heap_size /\
                    U64.v x + U64.v (wosize_of_object x g0) * 8 <= heap_size /\
                    clear_pre none g0 g1 s x /\
                    (forall (b: hp_addr). U64.v b <> U64.v x + i * 8 ==> read_word g1 b == read_word g b) /\
                    cleared none g0 g1 x i))
  = reveal_opaque (`%clear_pre) clear_pre;
    same_heads_obj g0 g x;
    field_in_body g0 x i;
    let p = U64.v x + i * 8 in
    let a : hp_addr = U64.uint_to_t p in
    let v = read_word g a in
    dead_target_kept g0 g s v;
    let g1 = clear_at none g x i in
    if dead_target g v then begin
      eblock_not_closure g0 x;
      body_write g 0UL x i none;
      SPM.same_heads_trans g0 g g1;
      read_write_same g a none;
      let fr (b: hp_addr) : Lemma (U64.v b <> p ==> read_word g1 b == read_word g b)
        = if U64.v b <> p then write_other g a b none in
      FStar.Classical.forall_intro fr;
      // `a` is in `x`'s body, `x` in `s`
      let out (b: hp_addr)
        : Lemma ((forall (y: obj_addr). L.memP y s ==> ~(SPM.in_body g0 y b)) ==> read_word g1 b == read_word g0 b)
        = ()
      in
      FStar.Classical.forall_intro out
    end
#pop-options

/// One step of `clear_data`, on a kept block: the data set to `none` when
/// `rel` holds.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let clear_data_ok (none: U64.t) (g0 g: heap) (s: list obj_addr) (x: obj_addr) (rel: bool)
  : Lemma (requires clear_pre none g0 g s x /\ 2 <= U64.v (wosize_of_object x g0) /\
                    field g x 1 == field g0 x 1)
          (ensures (let g1 = clear_data none rel g x in
                    clear_pre none g0 g1 s x /\
                    (forall (b: hp_addr). U64.v b <> U64.v x + 8 ==> read_word g1 b == read_word g b) /\
                    field g1 x 1 == (if rel then none else field g0 x 1)))
  = reveal_opaque (`%clear_pre) clear_pre;
    same_heads_obj g0 g x;
    field_in_body g0 x 1;
    field_in_body g x 1;
    let p = U64.v x + 8 in
    let a : hp_addr = U64.uint_to_t p in
    let g1 = clear_data none rel g x in
    if rel then begin
      eblock_not_closure g0 x;
      body_write g 0UL x 1 none;
      SPM.same_heads_trans g0 g g1;
      read_write_same g a none;
      let fr (b: hp_addr) : Lemma (U64.v b <> p ==> read_word g1 b == read_word g b)
        = if U64.v b <> p then write_other g a b none in
      FStar.Classical.forall_intro fr;
      let out (b: hp_addr)
        : Lemma ((forall (y: obj_addr). L.memP y s ==> ~(SPM.in_body g0 y b)) ==> read_word g1 b == read_word g0 b)
        = ()
      in
      FStar.Classical.forall_intro out
    end
#pop-options

/// `any_dead` reads the fields, and whether each names a white block.
#push-options "--z3rlimit 40 --fuel 1 --ifuel 0"
let rec any_dead_eq (g0 g: heap) (s: list obj_addr) (x: obj_addr) (i n: nat)
  : Lemma (requires eblock g0 x /\ n <= U64.v (wosize_of_object x g0) /\ 1 <= i /\
                    keys_storable g0 x /\ no_infix_block g0 /\
                    SPI.same_heads g0 g /\ outside g0 s g /\ (forall (y: obj_addr). L.memP y s ==> eblock g0 y) /\
                    (forall (j: nat). i <= j /\ j < n ==> field g x j == field g0 x j))
          (ensures any_dead g x i n == any_dead g0 x i n)
          (decreases (n - i))
  = if i >= n then ()
    else begin
      field_in_body g0 x i;
      dead_target_kept g0 g s (field g0 x i);
      any_dead_eq g0 g s x (i + 1) n
    end
#pop-options

#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let rec clear_from_ok (none: U64.t) (g0 g: heap) (s: list obj_addr) (x: obj_addr) (i n: nat)
  : Lemma (requires clear_pre none g0 g s x /\
                    1 <= i /\ n <= U64.v (wosize_of_object x g0) /\
                    (forall (j: nat). i <= j /\ j < n ==> field g x j == field g0 x j))
          (ensures (let g' = clear_from none g x i n in
                    clear_pre none g0 g' s x /\
                    (forall (b: hp_addr). ~(U64.v x + i * 8 <= U64.v b /\ U64.v b < U64.v x + n * 8) ==>
                       read_word g' b == read_word g b) /\
                    (forall (j: nat). i <= j /\ j < n ==> cleared none g0 g' x j)))
          (decreases (n - i))
  = if i >= n then clear_from_base none g x i n
    else begin
      clear_at_ok none g0 g s x i;
      clear_from_step none g x i n;
      let g1 = clear_at none g x i in
      let still (j: nat) : Lemma (i + 1 <= j /\ j < n ==> field g1 x j == field g0 x j)
        = if i + 1 <= j && j < n then begin
            field_in_body g0 x j; field_in_body g0 x i;
            FStar.Math.Lemmas.lemma_mult_lt_right 8 i j;
            assert (U64.v x + j * 8 <> U64.v x + i * 8);
            assert (field g1 x j == field g x j)
          end in
      FStar.Classical.forall_intro still;
      clear_from_ok none g0 g1 s x (i + 1) n;
      let g' = clear_from none g x i n in
      assert (U64.v x + i * 8 + 8 <= heap_size);
      assert (g' == clear_from none g1 x (i + 1) n);
      field_in_body g0 x i;
      FStar.Math.Lemmas.distributivity_add_left i 1 8;
      let all (j: nat) : Lemma (i <= j /\ j < n ==> cleared none g0 g' x j)
        = if j = i then begin
            field_in_body g0 x i;
            let a : hp_addr = U64.uint_to_t (U64.v x + i * 8) in
            assert (~(U64.v x + (i + 1) * 8 <= U64.v a /\ U64.v a < U64.v x + n * 8));
            assert (read_word g' a == read_word g1 a);
            assert (field g' x i == field g1 x i)
          end
          else if i <= j && j < n then assert (cleared none g0 (clear_from none g1 x (i + 1) n) x j) in
      FStar.Classical.forall_intro all
    end
#pop-options

/// **The clean of one kept ephemeron** (`clean_one`): its keys cleared,
/// its data released, nothing else touched.
#push-options "--z3rlimit 100 --fuel 0 --ifuel 0"
let clean_one_ok (none: U64.t) (g0 g: heap) (s: list obj_addr) (x: obj_addr)
  : Lemma (requires clear_pre none g0 g s x /\ 2 <= U64.v (wosize_of_object x g0) /\
                    (forall (j: nat). 1 <= j /\ j < U64.v (wosize_of_object x g0) ==> field g x j == field g0 x j))
          (ensures (let wz = U64.v (wosize_of_object x g0) in
                    let g' = clean_one none g x wz in
                    clear_pre none g0 g' s x /\
                    (forall (b: hp_addr). ~(U64.v x + 8 <= U64.v b /\ U64.v b < U64.v x + wz * 8) ==>
                       read_word g' b == read_word g b) /\
                    (forall (j: nat). 2 <= j /\ j < wz ==> cleared none g0 g' x j) /\
                    data_cleared none g0 g' x))
  = let wz = U64.v (wosize_of_object x g0) in
    reveal_opaque (`%clear_pre) clear_pre;
    any_dead_eq g0 g s x 2 wz;
    let rel = any_dead g x 2 wz in
    clear_from_ok none g0 g s x 2 wz;
    let g1 = clear_from none g x 2 wz in
    field_in_body g0 x 1;
    let a1 : hp_addr = U64.uint_to_t (U64.v x + 8) in
    assert (~(U64.v x + 2 * 8 <= U64.v a1 /\ U64.v a1 < U64.v x + wz * 8));
    assert (read_word g1 a1 == read_word g a1);
    assert (field g1 x 1 == field g x 1);
    clear_data_ok none g0 g1 s x rel;
    let g2 = clear_data none rel g1 x in
    assert (g2 == clean_one none g x wz);
    let keys (j: nat) : Lemma (2 <= j /\ j < wz ==> cleared none g0 g2 x j)
      = if 2 <= j && j < wz then begin
          field_in_body g0 x j;
          assert (U64.v x + j * 8 <> U64.v x + 8);
          assert (field g2 x j == field g1 x j)
        end in
    FStar.Classical.forall_intro keys;
    assert (rel == any_dead g0 x 2 wz);
    assert (data_cleared none g0 g2 x)
#pop-options

/// ---------------------------------------------------------------------------
/// Segments of the list
/// ---------------------------------------------------------------------------

let rec segment_frame (free free': free_def) (g g': heap) (p: U64.t) (k: list obj_addr) (q: U64.t)
  : Lemma (requires segment free g p k q /\
                    (forall (y: obj_addr). L.memP y k ==> field g' y 0 == field g y 0 /\ is_ephe free' g' y))
          (ensures segment free' g' p k q)
          (decreases k)
  = match k with
    | [] -> ()
    | x :: tl -> segment_frame free free' g g' (field g x 0) tl q

let rec segment_snoc (free: free_def) (g: heap) (p: U64.t) (k: list obj_addr) (x: obj_addr)
  : Lemma (requires segment free g p k x /\ is_ephe free g x)
          (ensures segment free g p (k @ [x]) (field g x 0))
          (decreases k)
  = match k with
    | [] -> ()
    | y :: tl -> segment_snoc free g (field g y 0) tl x

let rec segment_unsnoc (free: free_def) (g: heap) (p: U64.t) (k: list obj_addr) (x: obj_addr) (q: U64.t)
  : Lemma (requires segment free g p (k @ [x]) q)
          (ensures segment free g p k x /\ is_ephe free g x /\ field g x 0 == q)
          (decreases k)
  = match k with
    | [] -> ()
    | y :: tl -> segment_unsnoc free g (field g y 0) tl x q

let rec segment_mem (free: free_def) (g: heap) (p: U64.t) (k: list obj_addr) (q: U64.t)
  : Lemma (requires segment free g p k q)
          (ensures forall (y: obj_addr). L.memP y k ==> is_ephe free g y)
          (decreases k)
  = match k with
    | [] -> ()
    | x :: tl -> segment_mem free g (field g x 0) tl q

/// The blocks of the list that were not white: what the clean keeps.
let rec kept_of (g: heap) (l: list obj_addr) : GTot (list obj_addr) (decreases l) =
  match l with
  | [] -> []
  | x :: tl -> if is_white x g then kept_of g tl else x :: kept_of g tl

let rec kept_of_mem (g: heap) (l: list obj_addr) (y: obj_addr)
  : Lemma (L.memP y (kept_of g l) <==> L.memP y l /\ ~(is_white y g))
          (decreases l)
  = match l with
    | [] -> ()
    | _ :: tl -> kept_of_mem g tl y

let rec kept_of_norepeats (g: heap) (l: list obj_addr)
  : Lemma (requires L.noRepeats l) (ensures L.noRepeats (kept_of g l)) (decreases l)
  = match l with
    | [] -> ()
    | x :: tl -> kept_of_norepeats g tl; kept_of_mem g tl x

/// ---------------------------------------------------------------------------
/// The clean, one ephemeron at a time
/// ---------------------------------------------------------------------------

let finc : free_def = SPI.free_incremental zero_addr

/// The kept list so far: `ki` then the last kept one, if any.
let kp_of (ki: list obj_addr) (lst: option obj_addr) : list obj_addr =
  match lst with None -> [] | Some p -> ki @ [p]

let prev_of (lst: option obj_addr) : U64.t =
  match lst with None -> 0UL | Some p -> p

/// A kept ephemeron after the clean of its fields.
let kept_one (none: U64.t) (g0 g: heap) (y: obj_addr) : prop =
  eblock g0 y /\ ~(is_white y g0) /\
  (forall (i: nat). 2 <= i /\ i < U64.v (wosize_of_object y g0) ==> cleared none g0 g y i) /\
  data_cleared none g0 g y

let kept_one_key (none: U64.t) (g0 g: heap) (y: obj_addr) (i: nat)
  : Lemma (requires kept_one none g0 g y /\ 2 <= i /\ i < U64.v (wosize_of_object y g0))
          (ensures cleared none g0 g y i)
  = ()

let kept_one_data (none: U64.t) (g0 g: heap) (y: obj_addr)
  : Lemma (requires kept_one none g0 g y) (ensures data_cleared none g0 g y)
  = ()

/// **The invariant of the clean** at `cur`, with `r` the rest of the list
/// (in the heap before, `g0`) and `kp` the ephemerons kept so far.
[@@"opaque_to_smt"]
let clean_inv (none: U64.t) (g0 g: heap) (hd cur: U64.t) (ki: list obj_addr) (lst: option obj_addr)
              (r: list obj_addr) : prop =
  let kp = kp_of ki lst in
  none_ok none /\ no_infix_block g0 /\
  (None? lst ==> ki == []) /\
  segment free_stw g0 cur r 0UL /\ L.noRepeats r /\
  (forall (y: obj_addr). L.memP y r ==> keys_storable g0 y) /\
  L.noRepeats kp /\ (forall (y: obj_addr). L.memP y kp ==> ~(L.memP y r)) /\
  (forall (y: obj_addr). L.memP y kp ==> kept_one none g0 g y) /\
  SPI.same_heads g0 g /\ outside g0 kp g /\
  segment finc g hd kp cur

/// A kept ephemeron is one under `finc`, at any heap with the same heads.
let kept_is_ephe (g0 g: heap) (y: obj_addr)
  : Lemma (requires eblock g0 y /\ ~(is_white y g0) /\ SPI.same_heads g0 g)
          (ensures is_ephe finc g y /\ eblock g y)
  = same_heads_obj g0 g y

/// A field of an ephemeron outside the blocks of `s` is unchanged.
let outside_field (g0 g: heap) (s: list obj_addr) (x: obj_addr) (i: nat)
  : Lemma (requires outside g0 s g /\ eblock g0 x /\ ~(L.memP x s) /\
                    (forall (y: obj_addr). L.memP y s ==> eblock g0 y) /\
                    i < U64.v (wosize_of_object x g0))
          (ensures field g x i == field g0 x i)
  = field_in_body g0 x i;
    let b : hp_addr = U64.uint_to_t (U64.v x + i * 8) in
    let nb (y: obj_addr) : Lemma (requires L.memP y s) (ensures ~(SPM.in_body g0 y b))
      = bodies_disjoint g0 x y b
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires nb)

let clean_go_unfold (none: U64.t) (g: heap) (hd prev cur: U64.t) (fuel: nat)
  : Lemma (requires fuel > 0 /\ is_obj cur)
          (ensures clean_go none g hd prev cur fuel ==
                   (let x : obj_addr = cur in
                    let nx = read_word g x in
                    if is_white x g then
                      (let (g', hd') = set_link g hd prev nx in clean_go none g' hd' prev nx (fuel - 1))
                    else clean_go none (clean_one none g x (U64.v (wosize_of_object x g))) hd cur nx (fuel - 1)))
  = ()

let clean_go_stop (none: U64.t) (g: heap) (hd prev cur: U64.t) (fuel: nat)
  : Lemma (requires fuel = 0 \/ not (is_obj cur))
          (ensures clean_go none g hd prev cur fuel == (g, hd))
  = ()

/// `outside` grows with the set.
let outside_mono (g0 g: heap) (s s': list obj_addr)
  : Lemma (requires outside g0 s g /\ (forall (y: obj_addr). L.memP y s ==> L.memP y s'))
          (ensures outside g0 s' g)
  = ()

/// A field of `y` is unchanged by a change confined to `[lo, hi)` inside the
/// body of another block `x`.
let field_frame (g0 g g1: heap) (x y: obj_addr) (j: nat) (lo hi: nat)
  : Lemma (requires eblock g0 x /\ eblock g0 y /\ x <> y /\ SPI.same_heads g0 g /\
                    U64.v x <= lo /\ hi <= U64.v x + U64.v (wosize_of_object x g0) * 8 /\
                    j < U64.v (wosize_of_object y g0) /\
                    (forall (b: hp_addr). ~(lo <= U64.v b /\ U64.v b < hi) ==> read_word g1 b == read_word g b))
          (ensures field g1 y j == field g y j)
  = field_in_body g0 y j;
    let b : hp_addr = U64.uint_to_t (U64.v y + j * 8) in
    bodies_disjoint g0 y x b

let snoc_norepeats (kp: list obj_addr) (x: obj_addr)
  : Lemma (requires L.noRepeats kp /\ ~(L.memP x kp)) (ensures L.noRepeats (kp @ [x]))
  = L.mem_memP x kp; L.noRepeats_append_intro kp [x]

let clear_pre_intro (none: U64.t) (g0 g: heap) (s: list obj_addr) (x: obj_addr)
  : Lemma (requires none_ok none /\ no_infix_block g0 /\
                    L.memP x s /\ (forall (y: obj_addr). L.memP y s ==> eblock g0 y) /\
                    SPI.same_heads g0 g /\ outside g0 s g /\ keys_storable g0 x)
          (ensures clear_pre none g0 g s x)
  = reveal_opaque (`%clear_pre) clear_pre

let clear_pre_elim (none: U64.t) (g0 g: heap) (s: list obj_addr) (x: obj_addr)
  : Lemma (requires clear_pre none g0 g s x)
          (ensures SPI.same_heads g0 g /\ outside g0 s g)
  = reveal_opaque (`%clear_pre) clear_pre

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
let black_step (none: U64.t) (g0 g: heap) (hd: U64.t) (x: obj_addr) (ki: list obj_addr)
               (lst: option obj_addr) (r': list obj_addr)
  : Lemma (requires clean_inv none g0 g hd x ki lst (x :: r') /\ ~(is_white x g0))
          (ensures read_word g x == field g0 x 0 /\ is_white x g == is_white x g0 /\
                   wosize_of_object x g == wosize_of_object x g0 /\
                   clean_inv none g0 (clean_one none g x (U64.v (wosize_of_object x g)))
                     hd (field g0 x 0) (kp_of ki lst) (Some x) r')
  = reveal_opaque (`%clean_inv) clean_inv;
    let kp = kp_of ki lst in
    free_stw_ok ();
    eblock_of_ephe free_stw g0 x;
    same_heads_obj g0 g x;
    let wz = U64.v (wosize_of_object x g0) in
    let unchanged (i: nat) : Lemma (i < wz ==> field g x i == field g0 x i)
      = if i < wz then outside_field g0 g kp x i in
    FStar.Classical.forall_intro unchanged;
    field_in_body g0 x 0;
    let s = kp @ [x] in
    FStar.Classical.forall_intro (L.append_memP kp [x]);
    outside_mono g0 g kp s;
    let eb (y: obj_addr) : Lemma (requires L.memP y s) (ensures eblock g0 y)
      = L.append_memP kp [x] y;
        assert_norm (L.memP y [x] <==> y == x);
        if y = x then () else assert (kept_one none g0 g y)
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires eb);
    clear_pre_intro none g0 g s x;
    clean_one_ok none g0 g s x;
    let g1 = clean_one none g x wz in
    clear_pre_elim none g0 g1 s x;
    // the fields of the ephemerons kept before
    let kept_before (y: obj_addr) (j: nat)
      : Lemma (requires L.memP y kp /\ j < U64.v (wosize_of_object y g0))
              (ensures field g1 y j == field g y j)
      = field_frame g0 g g1 x y j (U64.v x + 8) (U64.v x + wz * 8)
    in
    FStar.Classical.forall_intro_2 (fun y -> FStar.Classical.move_requires (kept_before y));
    snoc_norepeats kp x;
    same_heads_obj g0 g1 x;
    kept_is_ephe g0 g1 x;
    let ephe_after (y: obj_addr)
      : Lemma (requires L.memP y kp) (ensures field g1 y 0 == field g y 0 /\ is_ephe finc g1 y)
      = kept_is_ephe g0 g1 y; kept_before y 0
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires ephe_after);
    segment_frame finc finc g g1 hd kp x;
    segment_snoc finc g1 hd kp x;
    assert (~(U64.v x + 8 <= U64.v x /\ U64.v x < U64.v x + wz * 8));
    assert (field g1 x 0 == field g x 0);
    let kp' = kp_of kp (Some x) in
    assert (kp' == s);
    assert (segment free_stw g0 (field g0 x 0) r' 0UL);
    assert (L.noRepeats r');
    assert (forall (y: obj_addr). L.memP y r' ==> keys_storable g0 y);
    assert (L.noRepeats kp');
    assert (forall (y: obj_addr). L.memP y kp' ==> ~(L.memP y r'));
    let kept_moved (y: obj_addr) : Lemma (requires L.memP y kp) (ensures kept_one none g0 g1 y)
      = assert (kept_one none g0 g y);
        let c (i: nat) : Lemma (2 <= i /\ i < U64.v (wosize_of_object y g0) ==> cleared none g0 g1 y i)
          = if 2 <= i && i < U64.v (wosize_of_object y g0) then kept_before y i in
        FStar.Classical.forall_intro c;
        kept_before y 1
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires kept_moved);
    assert (kept_one none g0 g1 x);
    let all_kept (y: obj_addr) : Lemma (requires L.memP y kp') (ensures kept_one none g0 g1 y)
      = L.append_memP kp [x] y;
        assert_norm (L.memP y [x] <==> y == x);
        if y = x then () else kept_moved y
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires all_kept);
    assert (SPI.same_heads g0 g1);
    assert (outside g0 kp' g1);
    assert (segment finc g1 hd kp' (field g0 x 0))
#pop-options

let write_field_frame (g0 g: heap) (p y: obj_addr) (j: nat) (v: U64.t)
  : Lemma (requires eblock g0 p /\ eblock g0 y /\ p <> y /\ SPI.same_heads g0 g /\
                    j < U64.v (wosize_of_object y g0))
          (ensures field (write_word g p v) y j == field g y j)
  = let g1 = write_word g p v in
    let fr (b: hp_addr) : Lemma (~(U64.v p <= U64.v b /\ U64.v b < U64.v p + 8) ==> read_word g1 b == read_word g b)
      = if b <> p then write_other g p b v in
    FStar.Classical.forall_intro fr;
    field_frame g0 g g1 p y j (U64.v p) (U64.v p + 8)

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
/// Unlinking: the link of the last kept ephemeron `p` now skips to `nx`.
let relink_ok (none: U64.t) (g0 g: heap) (hd: U64.t) (ki: list obj_addr) (p: obj_addr) (nx: U64.t)
  : Lemma (requires L.noRepeats (ki @ [p]) /\
                    (forall (y: obj_addr). L.memP y (ki @ [p]) ==> kept_one none g0 g y) /\
                    SPI.same_heads g0 g /\ outside g0 (ki @ [p]) g /\
                    segment finc g hd ki p)
          (ensures (let g1 = write_word g p nx in
                    (forall (y: obj_addr). L.memP y (ki @ [p]) ==> kept_one none g0 g1 y) /\
                    SPI.same_heads g0 g1 /\ outside g0 (ki @ [p]) g1 /\
                    segment finc g1 hd (ki @ [p]) nx /\
                    (forall (b: hp_addr). b <> p ==> read_word g1 b == read_word g b)))
  = let kp = ki @ [p] in
    L.append_memP ki [p] p;
    assert_norm (L.memP p [p]);
    assert (kept_one none g0 g p);
    same_heads_obj g0 g p;
    field_in_body g0 p 0;
    assert (field_addr g p 0 == p);
    eblock_not_closure g0 p;
    body_write g 0UL p 0 nx;
    let g1 = write_word g p nx in
    SPM.same_heads_trans g0 g g1;
    let fr (b: hp_addr) : Lemma (b <> p ==> read_word g1 b == read_word g b)
      = if b <> p then write_other g p b nx in
    FStar.Classical.forall_intro fr;
    L.noRepeats_append_elim ki [p];
    L.mem_memP p ki;
    let other (y: obj_addr) (j: nat)
      : Lemma (requires L.memP y kp /\ y <> p /\ j < U64.v (wosize_of_object y g0))
              (ensures field g1 y j == field g y j)
      = assert (kept_one none g0 g y);
        write_field_frame g0 g p y j nx
    in
    let kept1 (y: obj_addr) : Lemma (requires L.memP y kp) (ensures kept_one none g0 g1 y)
      = let same (i: nat) : Lemma (requires 1 <= i /\ i < U64.v (wosize_of_object y g0))
                                  (ensures field g1 y i == field g y i)
          = if y = p then () else other y i in
        let c (i: nat) : Lemma (2 <= i /\ i < U64.v (wosize_of_object y g0) ==> cleared none g0 g1 y i)
          = if 2 <= i && i < U64.v (wosize_of_object y g0) then same i in
        FStar.Classical.forall_intro c;
        same 1
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires kept1);
    let in_ki (y: obj_addr)
      : Lemma (requires L.memP y ki) (ensures field g1 y 0 == field g y 0 /\ is_ephe finc g1 y)
      = L.append_memP ki [p] y;
        kept_is_ephe g0 g1 y; other y 0
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires in_ki);
    segment_frame finc finc g g1 hd ki p;
    kept_is_ephe g0 g1 p;
    segment_snoc finc g1 hd ki p;
    assert (field g1 p 0 == nx);
    let out (b: hp_addr)
      : Lemma ((forall (y: obj_addr). L.memP y kp ==> ~(SPM.in_body g0 p b) /\ ~(SPM.in_body g0 y b)) \/ True)
      = () in
    assert (SPM.in_body g0 p p);
    assert (outside g0 kp g1)
#pop-options

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
let white_step (none: U64.t) (g0 g: heap) (hd: U64.t) (x: obj_addr) (ki: list obj_addr)
               (lst: option obj_addr) (r': list obj_addr)
  : Lemma (requires clean_inv none g0 g hd x ki lst (x :: r') /\ is_white x g0)
          (ensures read_word g x == field g0 x 0 /\ is_white x g == is_white x g0 /\
                   (let (g1, hd1) = set_link g hd (prev_of lst) (field g0 x 0) in
                    clean_inv none g0 g1 hd1 (field g0 x 0) ki lst r'))
  = reveal_opaque (`%clean_inv) clean_inv;
    let kp = kp_of ki lst in
    free_stw_ok ();
    eblock_of_ephe free_stw g0 x;
    same_heads_obj g0 g x;
    outside_field g0 g kp x 0;
    field_in_body g0 x 0;
    let nx = field g0 x 0 in
    assert (segment free_stw g0 nx r' 0UL);
    match lst with
    | None -> ()
    | Some p ->
      L.append_memP ki [p] p;
      assert_norm (L.memP p [p]);
      segment_unsnoc finc g hd ki p x;
      relink_ok none g0 g hd ki p nx;
      let g1 = write_word g p nx in
      assert (set_link g hd (prev_of lst) nx == (g1, hd));
      assert (forall (y: obj_addr). L.memP y kp ==> ~(L.memP y r'))
#pop-options

/// What the clean leaves: the kept list `kp'`, chained under `finc`.
let clean_post (none: U64.t) (g0 g': heap) (hd': U64.t) (kp': list obj_addr) : prop =
  L.noRepeats kp' /\ (forall (y: obj_addr). L.memP y kp' ==> kept_one none g0 g' y) /\
  SPI.same_heads g0 g' /\ outside g0 kp' g' /\ segment finc g' hd' kp' 0UL

let clean_inv_stop (none: U64.t) (g0 g: heap) (hd cur: U64.t) (ki: list obj_addr) (lst: option obj_addr)
  : Lemma (requires clean_inv none g0 g hd cur ki lst [])
          (ensures cur == 0UL /\ clean_post none g0 g hd (kp_of ki lst @ kept_of g0 []))
  = reveal_opaque (`%clean_inv) clean_inv;
    L.append_l_nil (kp_of ki lst)

let clean_inv_cons (none: U64.t) (g0 g: heap) (hd cur: U64.t) (ki: list obj_addr) (lst: option obj_addr)
                   (x: obj_addr) (r': list obj_addr)
  : Lemma (requires clean_inv none g0 g hd cur ki lst (x :: r'))
          (ensures cur == x)
  = reveal_opaque (`%clean_inv) clean_inv

#push-options "--z3rlimit 60 --fuel 1 --ifuel 1"
let rec clean_go_ok (none: U64.t) (g0 g: heap) (hd cur: U64.t) (ki: list obj_addr) (lst: option obj_addr)
                    (r: list obj_addr) (fuel: nat)
  : Lemma (requires clean_inv none g0 g hd cur ki lst r /\ L.length r <= fuel)
          (ensures (let (g', hd') = clean_go none g hd (prev_of lst) cur fuel in
                    clean_post none g0 g' hd' (kp_of ki lst @ kept_of g0 r)))
          (decreases r)
  = match r with
    | [] ->
      clean_inv_stop none g0 g hd cur ki lst;
      clean_go_stop none g hd (prev_of lst) cur fuel
    | x :: r' ->
      clean_inv_cons none g0 g hd cur ki lst x r';
      clean_go_unfold none g hd (prev_of lst) cur fuel;
      if is_white x g0 then begin
        white_step none g0 g hd x ki lst r';
        let (g1, hd1) = set_link g hd (prev_of lst) (field g0 x 0) in
        clean_go_ok none g0 g1 hd1 (field g0 x 0) ki lst r' (fuel - 1)
      end else begin
        black_step none g0 g hd x ki lst r';
        let kp = kp_of ki lst in
        clean_go_ok none g0 (clean_one none g x (U64.v (wosize_of_object x g))) hd (field g0 x 0)
          kp (Some x) r' (fuel - 1);
        L.append_assoc kp [x] (kept_of g0 r');
        assert (kept_of g0 (x :: r') == x :: kept_of g0 r');
        assert_norm ([x] @ kept_of g0 r' == x :: kept_of g0 r');
        assert (kp_of kp (Some x) @ kept_of g0 r' == kp @ kept_of g0 (x :: r'))
      end
#pop-options

/// ---------------------------------------------------------------------------
/// The clean
/// ---------------------------------------------------------------------------

let storable_finc (g: heap) (v: U64.t)
  : Lemma (requires SPI.storable free_stw g v /\ ~(dead_target g v))
          (ensures SPI.storable finc g v)
  = ()

/// A field of a kept ephemeron after the clean is `key_ok` at the start of
/// the sweep.
#push-options "--z3rlimit 40 --fuel 0 --ifuel 0"
let kept_field_ok (none: U64.t) (ms: minor_state) (g0 g': heap) (y: obj_addr) (i: nat)
  : Lemma (requires none_ok none /\ kept_one none g0 g' y /\ 1 <= i /\ i < U64.v (wosize_of_object y g0) /\
                    key_ok free_stw ms g0 (field g0 y i) /\ no_infix_block g0 /\ data_guarded g0 y /\
                    SPI.same_heads g0 g' /\ SPI.heads_kept finc g0 g')
          (ensures key_ok finc ms g' (field g' y i))
  = let v = field g0 y i in
    SPI.free_incremental_ok zero_addr;
    SPI.same_heads_facts g0 g';
    SPM.same_heads_part4 g0 g';
    let keep () : Lemma (requires ~(dead_target g0 v) /\ field g' y i == v)
                        (ensures key_ok finc ms g' (field g' y i))
      = storable_finc g0 v;
        SPI.storable_transfer g0 g' finc finc v in
    if i = 1 then begin
      kept_one_data none g0 g' y;
      if data_rel g0 y then () else keep ()
    end else begin
      kept_one_key none g0 g' y i;
      if dead_target g0 v then () else keep ()
    end
#pop-options

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
/// **The clean, at the end of marking** (`clean_ok`).  From weak arrays in
/// order stop-the-world (nothing listed is free, nor anything a key names),
/// the clean of the whole list leaves:
///
/// Given that the data of every listed ephemeron that is not white names a
/// white block only if a key does (`datas_guarded`: the ephemeron marking
/// has ended; for a weak array, the data is `none`),
///
///   * the list of the ephemerons that were not white, in order, chained
///     from the new head, every key of them `key_ok` at the start of the
///     sweep (`finc`: a white block is pending free) -- `ephe_ok`;
///   * every header as it was (`same_heads`), and every word outside the
///     bodies of the kept ephemerons as it was (`outside`);
///   * **erasure soundness**: a key of a listed ephemeron either is as it
///     was, or named a white block and is now `none`, in a kept (not white)
///     ephemeron; its data either is as it was, or a key of a kept one
///     named a white block and the data is now `none` (released).
let clean_ok (none: U64.t) (ms: minor_state) (g0: heap) (hd: U64.t) (l: list obj_addr) (fuel: nat)
  : Lemma (requires no_infix_block g0 /\ ephe_ok none free_stw ms g0 hd l /\ datas_guarded g0 l /\
                    L.length l <= fuel)
          (ensures (let (g', hd') = clean none g0 hd fuel in
                    let l' = kept_of g0 l in
                    ephe_ok none finc ms g' hd' l' /\
                    (forall (y: obj_addr). L.memP y l' <==> L.memP y l /\ ~(is_white y g0)) /\
                    SPI.same_heads g0 g' /\ outside g0 l' g' /\
                    (forall (y: obj_addr) (i: nat). L.memP y l /\ 2 <= i /\ i < U64.v (wosize_of_object y g0) ==>
                       field g' y i == field g0 y i \/
                       (dead_target g0 (field g0 y i) /\ field g' y i == none /\ ~(is_white y g0))) /\
                    (forall (y: obj_addr). L.memP y l ==>
                       field g' y 1 == field g0 y 1 \/
                       (data_rel g0 y /\ field g' y 1 == none /\ ~(is_white y g0)))))
  = free_stw_ok ();
    SPI.free_incremental_ok zero_addr;
    segment_mem free_stw g0 hd l 0UL;
    let ks (y: obj_addr) : Lemma (L.memP y l ==> keys_storable g0 y) = () in
    FStar.Classical.forall_intro ks;
    SPM.same_heads_refl g0;
    reveal_opaque (`%clean_inv) clean_inv;
    assert (clean_inv none g0 g0 hd hd [] None l);
    clean_go_ok none g0 g0 hd hd [] None l fuel;
    let (g', hd') = clean none g0 hd fuel in
    let l' = kept_of g0 l in
    assert (clean_post none g0 g' hd' l');
    FStar.Classical.forall_intro (kept_of_mem g0 l);
    kept_of_norepeats g0 l;
    // the kept ones are ephemerons under `finc`, with their keys
    segment_mem finc g' hd' l' 0UL;
    SPM.same_heads_part4 g0 g';
    let eb (y: obj_addr) : Lemma (L.memP y l' ==> eblock g0 y) = () in
    FStar.Classical.forall_intro eb;
    heads_kept_outside finc g0 g' l';
    SPI.same_heads_facts g0 g';
    let keys (y: obj_addr) : Lemma (requires L.memP y l') (ensures keys_ok finc ms g' y)
      = same_heads_obj g0 g' y;
        let k (i: nat) : Lemma (1 <= i /\ i < U64.v (wosize_of_object y g') ==> key_ok finc ms g' (field g' y i))
          = if 1 <= i && i < U64.v (wosize_of_object y g') then begin
              assert (key_ok free_stw ms g0 (field g0 y i));
              kept_field_ok none ms g0 g' y i
            end
        in
        FStar.Classical.forall_intro k
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires keys);
    // the white ones are untouched
    let white_untouched (y: obj_addr) (i: nat)
      : Lemma (requires L.memP y l /\ is_white y g0 /\ 1 <= i /\ i < U64.v (wosize_of_object y g0))
              (ensures field g' y i == field g0 y i)
      = eblock_of_ephe free_stw g0 y;
        kept_of_mem g0 l y;
        outside_field g0 g' l' y i
    in
    FStar.Classical.forall_intro_2 (fun y -> FStar.Classical.move_requires (white_untouched y))
#pop-options

/// ---------------------------------------------------------------------------
/// The list is shorter than the heap
/// ---------------------------------------------------------------------------

let rec remove_one (v: obj_addr) (l: list obj_addr) : list obj_addr =
  match l with
  | [] -> []
  | x :: tl -> if x = v then tl else x :: remove_one v tl

let rec remove_one_ok (v: obj_addr) (l: list obj_addr)
  : Lemma (requires L.noRepeats l /\ L.memP v l)
          (ensures L.length (remove_one v l) == L.length l - 1 /\ L.noRepeats (remove_one v l) /\
                   (forall (y: obj_addr). L.memP y (remove_one v l) ==> L.memP y l /\ y <> v))
          (decreases l)
  = match l with
    | x :: tl ->
      L.mem_memP x tl;
      if x = v then () else begin
        remove_one_ok v tl;
        L.mem_memP x (remove_one v tl)
      end

let rec pigeon (n: nat) (l: list obj_addr)
  : Lemma (requires L.noRepeats l /\ (forall (y: obj_addr). L.memP y l ==> U64.v y < n))
          (ensures L.length l <= n)
          (decreases n)
  = if n = 0 then (match l with [] -> () | _ :: _ -> ())
    else if n - 1 < 8 || (n - 1) % 8 <> 0 || n - 1 >= heap_size then begin
      // no object address is n - 1
      let lt (y: obj_addr) : Lemma (L.memP y l ==> U64.v y < n - 1) = () in
      FStar.Classical.forall_intro lt;
      pigeon (n - 1) l
    end else begin
      let v : obj_addr = U64.uint_to_t (n - 1) in
      L.mem_memP v l;
      if L.mem v l then begin
        remove_one_ok v l;
        pigeon (n - 1) (remove_one v l)
      end else pigeon (n - 1) l
    end

/// **Fuel enough**: the clean with the fuel `UINT64_MAX` reaches the end.
let list_fits (l: list obj_addr)
  : Lemma (requires L.noRepeats l) (ensures L.length l <= pow2 64 - 1)
  = pigeon heap_size l

/// ---------------------------------------------------------------------------
/// Transport: marking and sweeping keep `ephe_ok`
/// ---------------------------------------------------------------------------

/// What a mark move, a mark slice and a sweep slice supply: every block not
/// free before is not free after (under the phase's definition of free
/// there), with its size, tag and fields.
let blocks_kept (free free': free_def) (g g': heap) : prop =
  forall (y: obj_addr). in_use free g y ==> in_use free' g' y /\ SPI.same_block g g' (hd_address y)

let block_fields_kept (free free': free_def) (g g': heap) (x: obj_addr) (i: nat)
  : Lemma (requires free_def_ok free /\ blocks_kept free free' g g' /\ in_use free g x /\
                    U64.v x + U64.v (wosize_of_object x g) * 8 <= heap_size /\
                    i < U64.v (wosize_of_object x g))
          (ensures field g' x i == field g x i /\
                   wosize_of_object x g' == wosize_of_object x g /\ tag_of_object x g' == tag_of_object x g)
  = in_use_not_blue free g x;
    field_in_body g x i;
    SPM.in_body_block g x (U64.uint_to_t (U64.v x + i * 8));
    wosize_of_object_spec x g; wosize_of_object_spec x g';
    tag_of_object_spec x g; tag_of_object_spec x g'

let rec segment_transport (free free': free_def) (g g': heap) (p: U64.t) (k: list obj_addr) (q: U64.t)
  : Lemma (requires free_def_ok free /\ blocks_kept free free' g g' /\ segment free g p k q)
          (ensures segment free' g' p k q)
          (decreases k)
  = match k with
    | [] -> ()
    | x :: tl ->
      block_fields_kept free free' g g' x 0;
      segment_transport free free' g g' (field g x 0) tl q

#push-options "--z3rlimit 60"
/// **`ephe_ok` across marking and sweeping** (and anything else that keeps
/// the blocks in use, with their contents).
let ephe_transport (none: U64.t) (free free': free_def) (ms: minor_state) (g g': heap) (hd: U64.t)
                   (l: list obj_addr)
  : Lemma (requires free_def_ok free /\ blocks_kept free free' g g' /\
                    no_infix_block g /\ no_infix_block g' /\ ephe_ok none free ms g hd l)
          (ensures ephe_ok none free' ms g' hd l)
  = segment_transport free free' g g' hd l 0UL;
    segment_mem free g hd l 0UL;
    let keys (x: obj_addr) : Lemma (requires L.memP x l) (ensures keys_ok free' ms g' x)
      = let k (i: nat)
          : Lemma (1 <= i /\ i < U64.v (wosize_of_object x g') ==> key_ok free' ms g' (field g' x i))
          = block_fields_kept free free' g g' x 0;
            if 1 <= i && i < U64.v (wosize_of_object x g') then begin
              block_fields_kept free free' g g' x i;
              SPI.storable_transfer_blocks g g' free free' (field g x i)
            end
        in
        FStar.Classical.forall_intro k
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires keys)
#pop-options

/// ---------------------------------------------------------------------------
/// The young keys after a minor collection
/// ---------------------------------------------------------------------------

/// The delta of a nursery pointer leads to its block: `off - key_delta` is
/// `resolve_minor` (the closure of an interior pointer, else itself).
let key_delta_resolves (ms: minor_state) (v: U64.t)
  : Lemma (requires minor_infix_wf ms /\ GB.is_young v)
          (ensures (let off = GBase.to_minor_offset v in
                    U64.v (key_delta ms v) <= U64.v off /\
                    U64.v off - U64.v (key_delta ms v) == U64.v (resolve_minor ms off)))
  = let off = GBase.to_minor_offset v in
    if is_infix_in_minor ms off then resolve_minor_in_objects ms off
    else resolve_minor_non_infix ms off

/// **Erasure soundness at a minor collection**, per slot.  With `d` the
/// delta read before the collection, a slot holding a nursery pointer gets
/// the promoted copy of its block (the closure, for an interior pointer)
/// plus `d`, or `none` exactly when the minor collection did not promote
/// that block (`fwd` is 0 there); any other slot, and every other word,
/// stays.
let fix_one_ok (none: U64.t) (fwd: Promote.forwarding_map) (ms: minor_state) (g: heap) (s: hp_addr)
  : Lemma (requires minor_infix_wf ms)
          (ensures (let v = read_word g s in
                    let d = key_delta ms v in
                    let g' = fix_one none fwd g s d in
                    (forall (b: hp_addr). b <> s ==> read_word g' b == read_word g b) /\
                    (GB.is_young v ==>
                       (let blk = resolve_minor ms (GBase.to_minor_offset v) in
                        let f = if Promote.is_minor_pointer blk then fwd blk else 0UL in
                        read_word g' s == (if f <> 0UL then U64.add_mod f d else none))) /\
                    (~(GB.is_young v) ==> read_word g' s == v)))
  = let v = read_word g s in
    let d = key_delta ms v in
    if GB.is_young v then begin
      key_delta_resolves ms v;
      let off = GBase.to_minor_offset v in
      FStar.Math.Lemmas.small_mod (U64.v off - U64.v d) (pow2 64);
      let p = U64.uint_to_t ((U64.v off - U64.v d) % pow2 64) in
      U64.v_inj p (resolve_minor ms off);
      assert (p == resolve_minor ms off);
      let f = if U64.v d <= U64.v off && Promote.is_minor_pointer p then fwd p else 0UL in
      let w = if f <> 0UL then U64.add_mod f d else none in
      read_write_same g s w;
      let fr (b: hp_addr) : Lemma (b <> s ==> read_word (write_word g s w) b == read_word g b)
        = if b <> s then write_other g s b w in
      FStar.Classical.forall_intro fr
    end

/// The pass over the remembered key slots changes only those slots.
let rec fix_slots_frame (none: U64.t) (fwd: Promote.forwarding_map) (g: heap) (slots deltas: seq U64.t) (i n: nat)
  : Lemma (ensures (forall (b: hp_addr). (forall (j: nat). i <= j /\ j < n /\ j < Seq.length slots ==>
                                           Seq.index slots j <> b) ==>
                      read_word (fix_slots none fwd g slots deltas i n) b == read_word g b))
          (decreases (n - i))
  = if i >= n || i >= Seq.length slots || i >= Seq.length deltas then ()
    else begin
      let s = Seq.index slots i in
      let d = Seq.index deltas i in
      let g1 = fix_one none fwd g s d in
      fix_slots_frame none fwd g1 slots deltas (i + 1) n;
      if U64.v s < heap_size && U64.v s % 8 = 0 then begin
        let a : hp_addr = s in
        let v = read_word g a in
        if GB.is_young v then begin
          let off = GBase.to_minor_offset v in
          let p = U64.uint_to_t ((U64.v off - U64.v d) % pow2 64) in
          let f = if U64.v d <= U64.v off && Promote.is_minor_pointer p then fwd p else 0UL in
          let w = if f <> 0UL then U64.add_mod f d else none in
          let fr (b: hp_addr) : Lemma (b <> a ==> read_word (write_word g a w) b == read_word g b)
            = if b <> a then write_other g a b w in
          FStar.Classical.forall_intro fr
        end
      end
    end
