/// ---------------------------------------------------------------------------
/// GC.Impl.Pages.Init - the empty heap of pages, in Pulse
/// ---------------------------------------------------------------------------
///
/// `init` computes exactly `GC.Spec.Pages.Init.init_heap` and `init_state`:
/// every page in the reserve, which is one blue block over all of them, the
/// heap's tail after the last whole page one blue block when it has room for a
/// header and a field, and every list empty.  Only those two headers are
/// written, so a page's memory is not touched before its first use.
/// `Init.init_pages_ok` proves that this state satisfies `pages_ok`, and
/// `Allocator.init_inv` that it satisfies the allocator's invariant in every
/// phase.

module GC.Impl.Pages.Init

#lang-pulse

open Pulse.Lib.Pervasives
open GC.Spec.Pages.Params
open GC.Spec.Pages.Layout
open GC.Spec.Pages.Map
open GC.Spec.Pages.Inv
open GC.Impl.Heap
open GC.Impl.Pages.Params
open GC.Impl.Pages.State
open GC.Impl.Pages.Heap

module U64 = FStar.UInt64
module Seq = FStar.Seq
module R = Pulse.Lib.Reference
module Base = GC.Spec.Base
module SH = GC.Spec.Heap
module FLs = GC.Spec.FreeLists
module In = GC.Spec.Pages.Init
module LI = GC.Impl.Pages.Large
module PL = GC.Impl.Pages.Pool

#set-options "--fuel 0 --ifuel 1 --z3rlimit 20"

/// The reserve's header, at page 0, by cases.
let reserve_some (g: Base.heap) (a: Base.hp_addr) (v: U64.t)
  : Lemma (requires n_pages > 0 /\ U64.v a == page_base 0 /\ v == In.reserve_hdr)
          (ensures In.put_reserve g == SH.write_word g a v)
  = ()

let reserve_none (g: Base.heap)
  : Lemma (requires n_pages == 0) (ensures In.put_reserve g == g)
  = ()

/// The header of the reserve over all `np` pages.
inline_for_extraction
let reserve_hdr_u64 (np: U64.t{U64.v np == n_pages /\ n_pages > 0}) : r: U64.t{r == In.reserve_hdr} =
  In.reserve_w_bound ();
  FStar.Math.Lemmas.pow2_lt_compat 64 54;
  bhdr_u64 (U64.mul np page_wsize_u64)

/// The heap's tail, by cases.
let tail_some (g: Base.heap) (a: Base.hp_addr) (v: U64.t)
  : Lemma (requires Base.heap_size - pages_end >= 16 /\ U64.v a == pages_end /\ v == In.tail_hdr)
          (ensures In.init_heap g == SH.write_word (In.put_reserve g) a v)
  = ()

let tail_none (g: Base.heap)
  : Lemma (requires ~(Base.heap_size - pages_end >= 16))
          (ensures In.init_heap g == In.put_reserve g)
  = ()

let tail_hdr_u64 (tw: U64.t{U64.v tw == In.tail_w}) : r: U64.t{r == In.tail_hdr} =
  if U64.lt tw 0x100000UL && U64.gt tw 0UL then begin
    assert_norm (pow2 20 == 0x100000);
    blue_hdr_u64 tw
  end
  else begin
    assert_norm (pow2 20 == 0x100000);
    0UL
  end

let init_state_eq () : Lemma (empty_state == In.init_state) = ()

/// The reserve's header, when there is a page.
fn put_reserve (heap: heap_t)
  requires is_heap heap 'g
  ensures is_heap heap (In.put_reserve 'g)
{
  let np = n_pages_u64 ();
  if (U64.gt np 0UL) {
    page_base_bound 0;
    page_base_mono 0 1;
    page_base_mono 1 n_pages;
    let a = page_base_u64 0UL;
    let v = reserve_hdr_u64 np;
    reserve_some 'g a v;
    write_word heap a v;
    PL.heap_as heap (hide (In.put_reserve 'g))
  } else {
    reserve_none 'g;
    PL.heap_as heap (hide (In.put_reserve 'g))
  }
}

fn init (heap: heap_t) (t: pstate_t)
  requires is_heap heap 'g ** pages_raw t
  ensures exists* g' st'. is_heap heap g' ** pages_st t st' **
          pure (g' == In.init_heap 'g /\ st' == In.init_state)
{
  LI.bounds ();
  cls_bounds 0;
  put_reserve heap;
  reset_state t;
  init_state_eq ();
  pages_end_bound ();
  page_base_bound n_pages;
  let np = n_pages_u64 ();
  let pe = page_base_u64 np;
  if (U64.gte (U64.sub heap_size_u64 pe) 16UL) {
    In.tail_bound ();
    let tw = U64.div (U64.sub heap_size_u64 pe) 8UL;
    let v = tail_hdr_u64 tw;
    tail_some 'g pe v;
    write_word heap pe v
  } else {
    tail_none 'g
  }
}
