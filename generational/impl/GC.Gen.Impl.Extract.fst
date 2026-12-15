module GC.Gen.Impl.Extract

(* The root of the C extraction (generational/Makefile, `make extract`).

   F*'s Custard backend takes one file when it computes dependencies on the
   fly (`--ext fly_deps`), and the extracted code has two independent roots:
     - GC.Gen.Impl.Barrier: akhil's collector, which reaches the rest of it;
     - GC.Impl.FFRt: the first-fit code as the runtime will drive it under
       VERGC_FF=1 (design doc §18.21): its own wrappers and, through it,
       GC.Impl.FFGen's (allocg, writeg, yallocg, startg, sliceg, ...).
   This module only names them, so that one file reaches them all.  It
   defines nothing and extracts to nothing.  (pgc-pinc's module of the same
   name does this for the pages code.) *)

module Barrier = GC.Gen.Impl.Barrier
module FFGen = GC.Impl.FFGen
module FFRt = GC.Impl.FFRt
