/// ---------------------------------------------------------------------------
/// GC.Gen.Run.WeakData - the data of ephemerons after a minor collection
/// ---------------------------------------------------------------------------
///
/// After a minor collection the bridge sets to `caml_ephe_none` the data of
/// every ephemeron one of whose young keys the collection dropped
/// (`GC.Gen.Ephe.Defs.release_slots`, 4.14's `caml_empty_minor_heap`): the
/// runtime gives, for each remembered key slot, the data address of its
/// ephemeron and the slot's drop flag.  This module proves, of a
/// well-formed list (`ephe_ok`), that the release keeps it well formed, and
/// that it changes only data fields of listed ephemerons, each to `none`
/// and only when a slot naming it was flagged (**erasure soundness**).

module GC.Gen.Run.WeakData

open FStar.Seq
open FStar.List.Tot
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.MinorHeap
open GC.Gen.Ephe.Defs
open GC.Gen.Ephe
open GC.Gen.Run.Weak

module U64 = FStar.UInt64
module L = FStar.List.Tot
module SPI = GC.Spec.SweepPhase.Intrinsic
module SPM = GC.Spec.SweepPhase.Mutator

/// The data slot of a listed ephemeron.
let data_slot (l: list obj_addr) (e: U64.t) : prop =
  exists (x: obj_addr). L.memP x l /\ U64.v e == U64.v x + 8

/// Setting the data of a listed ephemeron to `none`.
#push-options "--z3rlimit 80 --fuel 0 --ifuel 0"
let write_data_none (none: U64.t) (free: free_def) (ms: minor_state) (g: heap) (hd: U64.t)
                    (l: list obj_addr) (x: obj_addr)
  : Lemma (requires free_def_ok free /\ no_infix_block g /\ ephe_ok none free ms g hd l /\ L.memP x l)
          (ensures U64.v x + 16 <= heap_size /\
                   (let g' = write_word g (U64.uint_to_t (U64.v x + 8)) none in
                    ephe_ok none free ms g' hd l /\ no_infix_block g' /\ SPI.same_heads g g' /\
                    field g' x 1 == none /\
                    (forall (y: obj_addr). L.memP y l ==> wosize_of_object y g' == wosize_of_object y g) /\
                    (forall (y: obj_addr) (j: nat). L.memP y l /\ j < U64.v (wosize_of_object y g) /\
                       (y <> x \/ j <> 1) ==> field g' y j == field g y j)))
  = segment_mem free g hd l 0UL;
    eblock_of_ephe free g x;
    field_in_body g x 1;
    set_key_ok none free ms g hd l x 1 none;
    let a : hp_addr = U64.uint_to_t (U64.v x + 8) in
    let g' = write_word g a none in
    eblock_not_closure g x;
    body_write g 0UL x 1 none;
    SPM.same_heads_part4 g g';
    read_write_same g a none;
    let fr (b: hp_addr) : Lemma (~(U64.v a <= U64.v b /\ U64.v b < U64.v a + 8) ==> read_word g' b == read_word g b)
      = if b <> a then write_other g a b none in
    FStar.Classical.forall_intro fr;
    let sz (y: obj_addr) : Lemma (requires L.memP y l) (ensures wosize_of_object y g' == wosize_of_object y g)
      = eblock_of_ephe free g y; same_heads_obj g g' y in
    FStar.Classical.forall_intro (FStar.Classical.move_requires sz);
    let same_field (y: obj_addr) (j: nat)
      : Lemma (requires L.memP y l /\ j < U64.v (wosize_of_object y g) /\ (y <> x \/ j <> 1))
              (ensures field g' y j == field g y j)
      = eblock_of_ephe free g y;
        if y = x then other_field_of_write g x 1 j none
        else field_frame g g g' x y j (U64.v a) (U64.v a + 8)
    in
    FStar.Classical.forall_intro_2 (fun y j -> FStar.Classical.move_requires (same_field y) j)
#pop-options

/// **The release** of the data slots `i .. n-1`: it keeps `ephe_ok`, and
/// changes only data fields of listed ephemerons, to `none`, each named by
/// a flagged slot.
#push-options "--z3rlimit 80 --fuel 1 --ifuel 0"
let rec release_ok (none: U64.t) (free: free_def) (ms: minor_state) (g: heap) (hd: U64.t)
                   (l: list obj_addr) (es drs: seq U64.t) (i n: nat)
  : Lemma (requires free_def_ok free /\ no_infix_block g /\ ephe_ok none free ms g hd l /\
                    n <= Seq.length es /\ n <= Seq.length drs /\
                    (forall (j: nat). i <= j /\ j < n /\ Seq.index drs j <> 0UL ==> data_slot l (Seq.index es j)))
          (ensures (let g' = release_slots none g es drs i n in
                    ephe_ok none free ms g' hd l /\ no_infix_block g' /\ SPI.same_heads g g' /\
                    (forall (y: obj_addr). L.memP y l ==> wosize_of_object y g' == wosize_of_object y g) /\
                    (forall (y: obj_addr) (j: nat). L.memP y l /\ j < U64.v (wosize_of_object y g) /\ j <> 1 ==>
                       field g' y j == field g y j) /\
                    (forall (y: obj_addr). L.memP y l ==>
                       field g' y 1 == field g y 1 \/
                       (field g' y 1 == none /\
                        (exists (j: nat). i <= j /\ j < n /\ Seq.index drs j <> 0UL /\
                           U64.v (Seq.index es j) == U64.v y + 8)))))
          (decreases (n - i))
  = SPM.same_heads_refl g;
    if i >= n then ()
    else begin
      let e = Seq.index es i in
      let dr = Seq.index drs i in
      let g1 = release_one none g e dr in
      if dr = 0UL || U64.v e >= heap_size || U64.v e % 8 <> 0 then
        release_ok none free ms g hd l es drs (i + 1) n
      else begin
        assert (data_slot l e);
        let x : obj_addr = FStar.IndefiniteDescription.indefinite_description_ghost obj_addr
                             (fun (x: obj_addr) -> L.memP x l /\ U64.v e == U64.v x + 8) in
        write_data_none none free ms g hd l x;
        assert (e == U64.uint_to_t (U64.v x + 8));
        release_ok none free ms g1 hd l es drs (i + 1) n;
        let g' = release_slots none g1 es drs (i + 1) n in
        assert (release_slots none g es drs i n == g');
        SPM.same_heads_trans g g1 g';
        let keys (y: obj_addr) (j: nat)
          : Lemma (requires L.memP y l /\ j < U64.v (wosize_of_object y g) /\ j <> 1)
                  (ensures field g' y j == field g y j)
          = assert (field g1 y j == field g y j)
        in
        FStar.Classical.forall_intro_2 (fun y j -> FStar.Classical.move_requires (keys y) j);
        let data (y: obj_addr)
          : Lemma (requires L.memP y l)
                  (ensures field g' y 1 == field g y 1 \/
                           (field g' y 1 == none /\
                            (exists (j: nat). i <= j /\ j < n /\ Seq.index drs j <> 0UL /\
                               U64.v (Seq.index es j) == U64.v y + 8)))
          = if y = x then begin
              assert (field g' y 1 == none);
              FStar.Classical.exists_intro
                (fun (j: nat) -> i <= j /\ j < n /\ Seq.index drs j <> 0UL /\
                               U64.v (Seq.index es j) == U64.v y + 8) i
            end else begin
              segment_mem free g hd l 0UL;
              assert (1 < U64.v (wosize_of_object y g));
              assert (field g1 y 1 == field g y 1);
              if field g' y 1 = field g1 y 1 then ()
              else begin
                assert (field g' y 1 == none);
                assert (exists (j: nat). i + 1 <= j /\ j < n /\ Seq.index drs j <> 0UL /\
                          U64.v (Seq.index es j) == U64.v y + 8)
              end
            end
        in
        FStar.Classical.forall_intro (FStar.Classical.move_requires data)
      end
    end
#pop-options
