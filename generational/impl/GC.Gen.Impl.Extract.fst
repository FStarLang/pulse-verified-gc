module GC.Gen.Impl.Extract

(* The root of the C extraction (generational/Makefile, `make extract`).

   F*'s Custard backend takes one file when it computes dependencies on the
   fly (`--ext fly_deps`), and the extracted code has independent roots,
   one for each collector the runtime can select:
     - GC.Gen.Impl.Barrier: akhil's collector, which reaches the rest of it;
     - GC.Impl.FFMinorGen: our first-fit minor collection, which the bridge
       calls under VERGC_MINOR=ff (design doc §18.20);
     - GC.Impl.FFRt: the first-fit code as the runtime drives it under
       VERGC_FF=1 (design doc §18.31): its own wrappers and, through it,
       GC.Impl.FFGen's (allocg, writeg, yallocg, startg, sliceg, ...);
     - GC.Impl.Pages.TopRt: the pages code as the runtime drives it under
       VERGC_ALLOC=pages (design doc §18.22): its own wrappers and, through
       it, GC.Impl.Pages.TopMark's (init3, write3, start3, slice3, ...),
       whose minor collection is our verified page promotion.
   FFGen and Pages.TopMark are reached through FFRt and Pages.TopRt; they
   are named here too so that the list of roots is explicit.  This module
   only names them, so that one file reaches them all.  It defines nothing
   and extracts to nothing. *)

module Barrier = GC.Gen.Impl.Barrier
module FFGen = GC.Impl.FFGen
module FFRt = GC.Impl.FFRt
module FFMinorGen = GC.Impl.FFMinorGen
module PagesTopMark = GC.Impl.Pages.TopMark
module PagesTopRt = GC.Impl.Pages.TopRt
