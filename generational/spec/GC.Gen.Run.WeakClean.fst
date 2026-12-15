/// ---------------------------------------------------------------------------
/// GC.Gen.Run.WeakClean - the clean keeps the run invariant
/// ---------------------------------------------------------------------------
///
/// The clean (`GC.Gen.Ephe.Defs.clean`), run when marking ends, before any
/// sweeping (`Ph.Sweeping zero_addr`), writes only into the bodies of
/// ephemerons that marking left non-white -- a link (field 0) when it
/// unlinks the white one after, a key it erases -- so each of its writes is a
/// raw store into the body of a no-scan block not free at the phase, and it
/// keeps the run invariant and the history
/// (`GC.Gen.Run.Invariant.Write.store_keeps`): `clean_keeps_run_invariant`.

module GC.Gen.Run.WeakClean

open FStar.Seq
open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Gen.Run.Step
open GC.Gen.Ephe.Defs
open GC.Gen.Ephe

module U64 = FStar.UInt64
module L = FStar.List.Tot
module SPI = GC.Spec.SweepPhase.Intrinsic
module SPM = GC.Spec.SweepPhase.Mutator
module Ph = GC.Spec.Phase
module GI = GC.Gen.Incremental
module PD = GC.Gen.Run.Invariant.Defs
module PW = GC.Gen.Run.Invariant.Write
module H = GC.Gen.Run.History
module WM = GC.Gen.Run.WeakMinor

/// One store into field `i` of a non-white ephemeron of `g0`, mid-clean.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let store_field_keeps (r: real_state) (h: H.cycle_history) (g0: heap) (x: obj_addr) (i: nat) (v: U64.t)
  : Lemma (requires PD.run_invariant r h /\ r.phase == Ph.Sweeping zero_addr /\
                    SPI.same_heads g0 r.memory.major /\ eblock g0 x /\ ~(is_white x g0) /\
                    i < U64.v (wosize_of_object x g0))
          (ensures U64.v x + i * 8 + 8 <= heap_size /\
                   PD.run_invariant (WM.with_major r (write_word r.memory.major (U64.uint_to_t (U64.v x + i * 8)) v)) h)
  = let g = r.memory.major in
    same_heads_obj g0 g x;
    field_in_body g x i;
    let a : hp_addr = U64.uint_to_t (U64.v x + i * 8) in
    is_no_scan_spec x g; no_scan_tag_val ();
    SPI.free_incremental_ok zero_addr;
    assert (in_use (GI.phase_free r.phase) g x);
    PW.store_keeps r h x a v (WM.with_major r (write_word g a v))
#pop-options

/// Erasing the dead fields of a non-white ephemeron.
#push-options "--z3rlimit 60 --fuel 1 --ifuel 0"
let rec clear_from_keeps (none: U64.t) (r: real_state) (h: H.cycle_history) (g0: heap) (x: obj_addr) (i n: nat)
  : Lemma (requires PD.run_invariant r h /\ r.phase == Ph.Sweeping zero_addr /\
                    SPI.same_heads g0 r.memory.major /\ eblock g0 x /\ ~(is_white x g0) /\
                    n <= U64.v (wosize_of_object x g0))
          (ensures PD.run_invariant (WM.with_major r (clear_from none r.memory.major x i n)) h /\
                   SPI.same_heads g0 (clear_from none r.memory.major x i n))
          (decreases (n - i))
  = let g = r.memory.major in
    if i >= n then ()
    else begin
      let p = U64.v x + i * 8 in
      same_heads_obj g0 g x;
      field_in_body g x i;
      let a : hp_addr = U64.uint_to_t p in
      if dead_target g (read_word g a) then begin
        store_field_keeps r h g0 x i none;
        let g1 = write_word g a none in
        eblock_not_closure g0 x;
        assert (Seq.mem x (objects zero_addr g) /\ ~(is_blue x g) /\ ~(is_closure x g));
        assert (body_write_pre g x i);
        assert (field_addr g x i == a);
        body_write g 0UL x i none;
        SPM.same_heads_trans g0 g g1;
        clear_from_keeps none (WM.with_major r g1) h g0 x (i + 1) n
      end
      else clear_from_keeps none r h g0 x (i + 1) n
    end
#pop-options

/// Setting the data of a non-white ephemeron to `none`, when due.
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let clear_data_keeps (none: U64.t) (rel: bool) (r: real_state) (h: H.cycle_history) (g0: heap) (x: obj_addr)
  : Lemma (requires PD.run_invariant r h /\ r.phase == Ph.Sweeping zero_addr /\
                    SPI.same_heads g0 r.memory.major /\ eblock g0 x /\ ~(is_white x g0))
          (ensures PD.run_invariant (WM.with_major r (clear_data none rel r.memory.major x)) h /\
                   SPI.same_heads g0 (clear_data none rel r.memory.major x))
  = let g = r.memory.major in
    same_heads_obj g0 g x;
    field_in_body g x 1;
    let a : hp_addr = U64.uint_to_t (U64.v x + 8) in
    if rel || dead_target g (read_word g a) then begin
      store_field_keeps r h g0 x 1 none;
      eblock_not_closure g0 x;
      body_write g 0UL x 1 none;
      SPM.same_heads_trans g0 g (write_word g a none)
    end
#pop-options

/// The clean of one non-white ephemeron (`clean_one`).
#push-options "--z3rlimit 60 --fuel 0 --ifuel 0"
let clean_one_keeps (none: U64.t) (r: real_state) (h: H.cycle_history) (g0: heap) (x: obj_addr) (n: nat)
  : Lemma (requires PD.run_invariant r h /\ r.phase == Ph.Sweeping zero_addr /\
                    SPI.same_heads g0 r.memory.major /\ eblock g0 x /\ ~(is_white x g0) /\
                    n <= U64.v (wosize_of_object x g0))
          (ensures PD.run_invariant (WM.with_major r (clean_one none r.memory.major x n)) h)
  = let g = r.memory.major in
    let rel = any_dead g x 2 n in
    clear_from_keeps none r h g0 x 2 n;
    let g1 = clear_from none g x 2 n in
    clear_data_keeps none rel (WM.with_major r g1) h g0 x
#pop-options

/// What `clean_inv` gives for this.
#push-options "--z3rlimit 60 --fuel 1 --ifuel 1"
let clean_inv_facts (none: U64.t) (g0 g: heap) (hd cur: U64.t) (ki: list obj_addr) (lst: option obj_addr)
                    (r: list obj_addr)
  : Lemma (requires clean_inv none g0 g hd cur ki lst r)
          (ensures SPI.same_heads g0 g /\
                   (Cons? r ==> eblock g0 (L.hd r)) /\
                   (Some? lst ==> eblock g0 (Some?.v lst) /\ ~(is_white (Some?.v lst) g0)))
  = reveal_opaque (`%clean_inv) clean_inv;
    free_stw_ok ();
    (match r with
     | [] -> ()
     | x :: _ -> eblock_of_ephe free_stw g0 x);
    (match lst with
     | None -> ()
     | Some p -> L.append_memP ki [p] p)
#pop-options

let clean_r (r: real_state) (g: heap) : real_state = WM.with_major r g

/// **The clean, step by step, keeps the run invariant.**
#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
let rec clean_go_keeps (none: U64.t) (r0: real_state) (h: H.cycle_history) (g0 g: heap) (hd cur: U64.t)
                       (ki: list obj_addr) (lst: option obj_addr) (r: list obj_addr) (fuel: nat)
  : Lemma (requires clean_inv none g0 g hd cur ki lst r /\ L.length r <= fuel /\
                    PD.run_invariant (clean_r r0 g) h /\ r0.phase == Ph.Sweeping zero_addr)
          (ensures PD.run_invariant (clean_r r0 (fst (clean_go none g hd (prev_of lst) cur fuel))) h)
          (decreases r)
  = match r with
    | [] ->
      clean_inv_stop none g0 g hd cur ki lst;
      clean_go_stop none g hd (prev_of lst) cur fuel
    | x :: r' ->
      clean_inv_cons none g0 g hd cur ki lst x r';
      clean_inv_facts none g0 g hd cur ki lst r;
      clean_go_unfold none g hd (prev_of lst) cur fuel;
      same_heads_obj g0 g x;
      if is_white x g0 then begin
        white_step none g0 g hd x ki lst r';
        let (g1, hd1) = set_link g hd (prev_of lst) (field g0 x 0) in
        (match lst with
         | None -> ()
         | Some p ->
           same_heads_obj g0 g p;
           field_in_body g p 0;
           store_field_keeps (clean_r r0 g) h g0 p 0 (field g0 x 0));
        clean_go_keeps none r0 h g0 g1 hd1 (field g0 x 0) ki lst r' (fuel - 1)
      end else begin
        black_step none g0 g hd x ki lst r';
        clean_one_keeps none (clean_r r0 g) h g0 x (U64.v (wosize_of_object x g));
        clean_go_keeps none r0 h g0 (clean_one none g x (U64.v (wosize_of_object x g))) hd (field g0 x 0)
          (kp_of ki lst) (Some x) r' (fuel - 1)
      end
#pop-options

/// **The clean keeps the run invariant**, at the start of the sweep.
#push-options "--z3rlimit 60 --fuel 1 --ifuel 1"
let clean_keeps_run_invariant (none: U64.t) (r: real_state) (h: H.cycle_history) (hd: U64.t) (l: list obj_addr)
                              (fuel: nat)
  : Lemma (requires PD.run_invariant r h /\ r.phase == Ph.Sweeping zero_addr /\
                    no_infix_block r.memory.major /\
                    ephe_ok none free_stw r.memory.nursery r.memory.major hd l /\ L.length l <= fuel)
          (ensures PD.run_invariant (WM.with_major r (fst (clean none r.memory.major hd fuel))) h)
  = let g0 = r.memory.major in
    free_stw_ok ();
    segment_mem free_stw g0 hd l 0UL;
    let ks (y: obj_addr) : Lemma (L.memP y l ==> keys_storable g0 y) = () in
    FStar.Classical.forall_intro ks;
    SPM.same_heads_refl g0;
    reveal_opaque (`%clean_inv) clean_inv;
    assert (clean_inv none g0 g0 hd hd [] None l);
    assert (clean_r r g0 == r);
    clean_go_keeps none r h g0 g0 hd hd [] None l fuel
#pop-options
