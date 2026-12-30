/// ---------------------------------------------------------------------------
/// GC.Spec.Pages.Ready - the reserve moves out of the way of an allocation
/// ---------------------------------------------------------------------------
///
/// Before the allocator uses free pages `i .. i + k - 1`, any of them that are
/// in the reserve must leave it (`GC.Spec.Pages.Carve`).  The allocator writes
/// every header the pages need itself, and their entries, so all that is left
/// to do is to write the header of the smaller reserve, at page `i + k`:
/// `ready`, one word, or none when no reserve page is taken or none is left.
///
/// `ready_spec` relates it to `carve_to`: the heap in which the pages are
/// carved differs from `ready`'s only in the first words of the pages taken.
/// So the allocator's proofs go through the carved heap, where every page is
/// an ordinary free page, and no middle page of a large run is touched.

module GC.Spec.Pages.Ready

open GC.Spec.Base
open GC.Spec.Heap
open GC.Spec.Object
open GC.Spec.Fields
open GC.Lib.Header
open GC.Spec.Pages.Params
open GC.Spec.Pages.Layout
open GC.Spec.Pages.Map
open GC.Spec.Pages.Walk
open GC.Spec.Pages.Shape
open GC.Spec.Pages.Inv
open GC.Spec.Pages.Frame
open GC.Spec.Pages.Replace
open GC.Spec.Pages.Blocks
open GC.Spec.Pages.Theorems
open GC.Spec.Pages.Step
open GC.Spec.Pages.Carve

module U64 = FStar.UInt64
module Seq = FStar.Seq

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// Taking pages `i .. i + k - 1` takes from the reserve.
let takes (pm: page_map) (i: nat) (k: pos{i + k <= n_pages}) : bool = reserved pm (i + k - 1)

/// The header of the reserve that is left.
let ready (g: heap) (pm: page_map) (i: nat) (k: pos{i + k <= n_pages}) : GTot heap =
  if takes pm i k && i + k < n_pages then wr g (page_base (i + k)) (rest_hdr (i + k)) else g

/// No page before `i` is in the reserve.
let none_before (pm: page_map) (i: nat) : prop =
  forall (j: nat{j < n_pages}). j < i ==> not (reserved pm j)

/// `ready` writes one word at most, the header of the first page after the
/// pages taken.
let ready_read (g: heap) (pm: page_map) (i: nat) (k: pos{i + k <= n_pages}) (x: hp_addr)
  : Lemma (read_word (ready g pm i k) x ==
           (if takes pm i k && i + k < n_pages && U64.v x = page_base (i + k)
            then rest_hdr (i + k) else read_word g x))
  = if takes pm i k && i + k < n_pages then wr_read g (page_base (i + k)) (rest_hdr (i + k)) x

/// The heap and state with the pages carved.
let cut (g: heap) (st: pstate) (i: nat) (k: pos{i + k <= n_pages}) : GTot (heap & pstate) =
  if takes st.pm i k then begin
    let f = find_frontier st.pm i in
    if f <= i + k then carve_to g st f (i + k) else (g, st)
  end
  else (g, st)

/// The reserve starts among the pages taken.
let takes_frontier (pm: page_map) (i: nat) (k: pos{i + k <= n_pages})
  : Lemma (requires map_ok pm /\ none_before pm i /\ takes pm i k)
          (ensures frontier pm (find_frontier pm i) /\ find_frontier pm i < i + k)
  = find_frontier_spec pm i

/// The header `carve_to` leaves at the new frontier.
let rec carve_to_last (g: heap) (st: pstate) (i: nat) (j: nat{i < j /\ j < n_pages}) (x: hp_addr)
  : Lemma (requires U64.v x == page_base j)
          (ensures read_word (fst (carve_to g st i j)) x == rest_hdr j)
          (decreases (j - i))
  = carve_to_step g st i j;
    page_base_mono i (i + 1);
    if i + 1 = j then begin
      carve_to_nil (carve_heap g i) (carve_st st i) (i + 1);
      carve_read g i x
    end
    else carve_to_last (carve_heap g i) (carve_st st i) (i + 1) j x

/// Page starts are distinct.
let base_inj (i j: nat) : Lemma (requires page_base i == page_base j) (ensures i == j)
  = if i < j then page_base_mono (i + 1) j else if j < i then page_base_mono (j + 1) i

/// The two heaps differ only in the first words of the pages taken.
let cut_read (g: heap) (st: pstate) (i: nat) (k: pos{i + k <= n_pages}) (x: hp_addr)
  : Lemma (requires map_ok st.pm /\ none_before st.pm i /\
                    (forall (j: nat). i <= j /\ j < i + k ==> U64.v x <> page_base j))
          (ensures read_word (fst (cut g st i k)) x == read_word (ready g st.pm i k) x)
  = ready_read g st.pm i k x;
    if takes st.pm i k then begin
      takes_frontier st.pm i k;
      let f = find_frontier st.pm i in
      if i + k < n_pages && U64.v x = page_base (i + k) then carve_to_last g st f (i + k) x
      else carve_to_touches g st f (i + k) x
    end

/// **Making the pages ready is carving them**: the invariant holds of the
/// carved heap and state, nothing in use changes, no page taken is in the
/// reserve any more, and no other entry and no list changes.
let cut_ok (g: heap) (st: pstate) (i: nat) (k: pos{i + k <= n_pages})
  : Lemma (requires pages_ok g st /\ well_formed_heap g /\ none_before st.pm i /\ free_run st.pm i k)
          (ensures (let (gc, sc) = cut g st i k in
                    pages_ok gc sc /\ well_formed_heap gc /\ step_ok g gc st sc /\
                    free_run sc.pm i k /\ not (reserved sc.pm (i + k - 1)) /\
                    (forall (j: nat{j < n_pages}). j < i \/ j >= i + k ==> entry sc.pm j == entry st.pm j) /\
                    sc.avail == st.avail /\ sc.atail == st.atail /\ sc.large == st.large))
  = pages_ok_elim g st;
    if takes st.pm i k then begin
      takes_frontier st.pm i k;
      carve_to_ok g st (find_frontier st.pm i) (i + k)
    end

/// One free page is a run.
let one_free (pm: page_map) (i: nat{i < n_pages})
  : Lemma (requires (entry pm i).kind == Free) (ensures free_run pm i 1)
  = ()

let ok_map (g: heap) (st: pstate) : Lemma (requires pages_ok g st) (ensures map_ok st.pm)
  = pages_ok_elim g st
