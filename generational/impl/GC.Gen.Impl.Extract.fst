module GC.Gen.Impl.Extract

(* The root of the C extraction (generational/Makefile, `make extract`).

   F*'s Custard backend takes one file when it computes dependencies on the
   fly (`--ext fly_deps`), and the extracted code has two independent
   roots: GC.Gen.Impl.Barrier (akhil's collector, which reaches the rest of
   it) and GC.Impl.FFMinorGen (our first-fit minor collection, which the
   bridge calls under VERGC_MINOR=ff; design doc §18.20).  This module only
   names both, so that one file reaches them.  It defines nothing and
   extracts to nothing. *)

module Barrier = GC.Gen.Impl.Barrier
module FFMinorGen = GC.Impl.FFMinorGen
module PagesTopMark = GC.Impl.Pages.TopMark
