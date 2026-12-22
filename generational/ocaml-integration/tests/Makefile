# Benchmarks for verified generational GC vs stock OCaml vs verified M&S
#
# Three-way comparison using the Computer Language Benchmarks Game programs.

OCAMLC            ?= ../ocaml-4.14-unchanged/_install/bin/ocamlc
OCAMLOPT          ?= ../ocaml-4.14-unchanged/_install/bin/ocamlopt
# Native smoke tests link the stock ocamlopt straight against the verified
# GC's own libasmrun.a (no compiler rebuild -- ocamlopt just needs -I
# pointed at a directory containing it). See NATIVE_INTEGRATION.md.
VERGC_NATIVE_RUNTIME_DIR ?= ../ocaml-4.14-verified-gen/runtime
VERIFIED_GEN_OCAMLRUN ?= ../ocaml-4.14-verified-gen/runtime/ocamlrun
UNCHANGED_OCAMLRUN    ?= ../ocaml-4.14-unchanged/runtime/ocamlrun

# Optional: M&S runtime for 3-way comparison
VERIFIED_MS_OCAMLRUN  ?= ../../../mark-and-sweep/ocaml-integration/ocaml-4.14-verified-gc/runtime/ocamlrun

DEFAULT_MAJOR_WORDS       ?= 33554432
BINARYTREES_MAJOR_WORDS   ?= 134217728
FASTA_MAJOR_WORDS         ?= 134217728
QUICKSORT_MAJOR_WORDS     ?= 8000000
FANNKUCHREDUX_MAJOR_WORDS ?= $(DEFAULT_MAJOR_WORDS)
COUNT_CHANGE_MAJOR_WORDS  ?= 20000000
NBODIES_MAJOR_WORDS       ?= $(DEFAULT_MAJOR_WORDS)
SPECTRALNORM_MAJOR_WORDS  ?= $(DEFAULT_MAJOR_WORDS)
MANDELBROT_MAJOR_WORDS    ?= $(DEFAULT_MAJOR_WORDS)

%.byte: %.ml
	$(OCAMLC) -o $@ $<

# Relink when the verified runtime changes: the GC is linked in statically.
%.native: %.ml $(VERGC_NATIVE_RUNTIME_DIR)/libasmrun.a
	$(OCAMLOPT) -I $(VERGC_NATIVE_RUNTIME_DIR) -o $@ $<

# tiny_globals is linked without the stdlib (and against an empty std_exit,
# since the stdlib's pulls in all of Stdlib) so that its DATA section fits in
# the minor heap and bytecode startup has to promote its globals.  `-I
# $(OCAMLC) -where` comes last and only supplies camlheader.
tiny_globals.byte: tiny_globals.ml tiny_globals/std_exit.ml
	$(OCAMLC) -nostdlib -nopervasives -c -o tiny_globals/std_exit.cmo tiny_globals/std_exit.ml
	$(OCAMLC) -nostdlib -nopervasives -I tiny_globals -I "$$($(OCAMLC) -where)" -o $@ tiny_globals.ml

bench_stats.cmo: bench_stats.ml
	$(OCAMLC) -c $<

%.stats.byte: %.ml bench_stats.cmo
	$(OCAMLC) -o $@ bench_stats.cmo $<

BENCHMARKS = binarytrees fasta quicksort fannkuchredux count_change nbodies spectralnorm mandelbrot

# Large-live-set programs for timing the major mark (`make bench-mark`); not
# part of the smoke tests.
MARK_BENCHMARKS = livemap livegraph
LIVEMAP_MAJOR_WORDS   ?= 25165824
LIVEGRAPH_MAJOR_WORDS ?= 16777216
BT16_MAJOR_WORDS      ?= 67108864
BT18_MAJOR_WORDS      ?= 536870912

# Correctness tests (not benchmarks): run under both runtimes and compared.
CORRECTNESS_TESTS = infix_closures no_scan make_vect_barrier nursery_no_scan_interior \
                    alloc_exact_promotion tiny_globals gc_explicit large_alloc_garbage \
                    gray_overflow explicit_major incremental_sweep obj_truncate \
                    write_barrier incremental_mark mark_scanned_writes weak_arrays ephemerons \
                    ephe_ref_table_limit deep_stack unsupported_features

# infix_closures needs a small major heap so that real major collections
# (mark & sweep) happen; it checks Gc.quick_stat to confirm they did.
INFIX_MAJOR_WORDS ?= 300000

# no_scan allocates 300 x 2KB no-scan blocks and then promotes 400 nursery
# blocks, so it needs more room than infix_closures while still forcing real
# major collections.
NO_SCAN_MAJOR_WORDS ?= 4000000

# make_vect_barrier promotes a large young live set ten times over.
MAKE_VECT_MAJOR_WORDS ?= 4000000

# nursery_no_scan_interior forges interior pointers into no-scan nursery
# payloads.  It was a known-gap reproducer until the nursery scan window
# became `GC.Gen.MinorHeap.minor_scan_wosize`; it is now a regression test.
KNOWN_GAP_TESTS =

# alloc_exact_promotion (issue #19) fills 60% of a 4M-word major heap, frees
# every other block and promotes into the fragments. It was a known-gap
# reproducer until allocation became size-exact (right-justified).
ALLOC_EXACT_MAJOR_WORDS ?= 4194304

# gc_explicit calls Gc.major / Gc.full_major / Gc.compact; it needs little room.
GC_EXPLICIT_MAJOR_WORDS ?= 4000000

# explicit_major: Gc.full_major & co. used to run stock's major collector over
# the verified heap. Small enough a heap that the churn forces collections.
EXPLICIT_MAJOR_WORDS ?= 4000000

# incremental_sweep: the program running mid-sweep (VERGC_MAJOR=incremental).
# A small heap, so that cycles are frequent and most of the run is mid-sweep.
INCREMENTAL_SWEEP_MAJOR_WORDS ?= 4000000

# incremental_mark: heavy mutation while marking (VERGC_MAJOR=incremental):
# fields of black and white objects overwritten, the only path to a subtree
# cut and the subtree stored elsewhere, young into old, a large array
# rewritten while a slice is half way through it, Lazy, Hashtbl.  A small
# heap so that cycles are frequent; the sections run INCREMENTAL_MARK_REPS
# times.
INCREMENTAL_MARK_MAJOR_WORDS ?= 1000000
INCREMENTAL_MARK_REPS ?= 3

# mark_scanned_writes: the program keeps writing into the first fields of a
# large array while a cycle marks it, a slice's worth of fields at a time
# (VERGC_MAJOR=incremental).  The barrier once restarted the array's scan on
# each such write, so marking never ended in slices; REQUIRE_MARKS_ENDED
# checks that every run's marking ends in slices with no cycle finished early
# while marking.
MARK_SCANNED_WRITES_MAJOR_WORDS ?= 1000000

# write_barrier: stores into old blocks in every pattern the verified write
# barrier (caml_modify / caml_initialize / caml_array_fill) distinguishes,
# with collections in between; differential against stock.
WRITE_BARRIER_MAJOR_WORDS ?= 4000000

# These run through run_differential.sh: stock's output is the reference and
# the verified output must be identical. With VERGC_MAJOR=incremental it runs
# the verified side under three pacings (the default, tiny slices with a small
# nursery, small slices with a tiny mark stack and back-to-back cycles), and
# checks (REQUIRE_MID_SWEEP, REQUIRE_MID_MARK) that incremental_sweep really
# ran mid-sweep and incremental_mark mid-mark.
DIFF = ./run_differential.sh
NURSERY_NO_SCAN_MAJOR_WORDS ?= 4000000

# large_alloc_garbage (issue #34) fills a 4M-word major heap with dead large
# arrays, leaving 100K words free, then promotes a 180K-word young live set.
LARGE_ALLOC_MAJOR_WORDS ?= 4000000
LARGE_ALLOC_LEAVE_FREE  ?= 100000

# obj_truncate: Obj.truncate is not supported by the verified GC and raises
# Invalid_argument (OBJ_TRUNCATE_RUNTIME=verified); stock truncates.

# gray_overflow holds heap_words / 5 live refs in one array, more than the
# heap_words / 8-entry mark stack, so the major mark overflows and must rescan.
# It runs a second time with a 3-entry mark stack (VERGC_MARK_STACK=3, read by
# the bridge at start-up): root darkening overflows it, and the mark slices
# rescan the heap in chunks over and over.
# tools/mutation-ov-never-set.sh checks that it fails when the rescan is
# skipped after an overflow.
GRAY_OVERFLOW_MAJOR_WORDS ?= 2000000

# weak_arrays: weak arrays (ephemerons without data), stop-the-world: young
# keys across minor collections (a Weak.Make hash-consing set, the shape of
# issue #43), dead keys emptied by full and minor collections, dead weak
# arrays unlinked.  Differential against stock; under VERGC_MAJOR=incremental
# Weak.create must be refused (run_weak.sh).  A small heap, so that full
# collections happen on their own too.
WEAK_MAJOR_WORDS ?= 2000000

# ephe_ref_table_limit: Weak.set of young keys into a weak array, more each
# round than caml_ephe_ref_table's threshold, with almost no allocation.  Every
# round must cross the threshold and get a minor collection: emptying the table
# has to put its limit back at the threshold, as 4.14's clear_table does.
WEAK = ./run_weak.sh

# ephemerons: ephemerons with data (Ephemeron.K1, K2, K1.Make), stop-the-world:
# data kept by live keys across minor and full collections, emptied with a
# dead key (young or major), two keys one young, data referring to its key,
# chains of ephemerons (the marking passes to a fixpoint).  Like weak_arrays:
# differential; refused under VERGC_MAJOR=incremental.
EPHE_MAJOR_WORDS ?= 2000000

# deep_stack (issue #41) keeps over 300K roots on the stack, more than the old
# fixed root buffer (2^18).  At 2M words the full collection's gray stack
# (heap_words / 8 = 250K) is also smaller than the root count, so the bridge
# must size it from the roots (gen_gc_stack_budget).
DEEP_STACK_MAJOR_WORDS ?= 2000000

# unsupported_features (issue #42): registering a finaliser stops with "Fatal
# error: ... not supported by the verified GC"; check_unsupported.sh checks the
# exit code and messages.  (Its weak and ephemeron modes are not run: weak
# arrays and ephemerons are supported stop-the-world, see weak_arrays and
# ephemerons.)
FINALISE_MSG = Gc.finalise is

BYTE_FILES = $(addsuffix .byte, $(BENCHMARKS)) $(addsuffix .byte, $(CORRECTNESS_TESTS)) \
             $(addsuffix .byte, $(KNOWN_GAP_TESTS)) $(addsuffix .byte, $(MARK_BENCHMARKS))
NATIVE_DIFF_TESTS = explicit_major incremental_sweep write_barrier incremental_mark mark_scanned_writes \
                    weak_arrays ephemerons ephe_ref_table_limit
NATIVE_FILES = $(addsuffix .native, $(BENCHMARKS)) gc_explicit.native large_alloc_garbage.native \
               gray_overflow.native obj_truncate.native deep_stack.native \
               unsupported_features.native $(addsuffix .native, $(NATIVE_DIFF_TESTS))
BENCH_TARGETS = $(addsuffix .bench, $(BENCHMARKS))
STATS_TARGETS = $(addsuffix .stats, $(BENCHMARKS))
MINHEAP_TARGETS = $(addsuffix .minheap, $(BENCHMARKS))
MINHEAP_CSVS = $(addprefix results/,$(addsuffix .minheap.csv,$(BENCHMARKS)))

all: $(BYTE_FILES)

# ---- Smoke tests (one run each, verified gen GC) ----

test: correctness $(BYTE_FILES)
	@echo "=== Smoke tests (verified generational GC) ==="
	@echo "--- binarytrees ---"
	MIN_EXPANSION_WORDSIZE=$(BINARYTREES_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) binarytrees.byte 10
	@echo "--- fasta ---"
	MIN_EXPANSION_WORDSIZE=$(FASTA_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) fasta.byte 1000
	@echo "--- quicksort ---"
	MIN_EXPANSION_WORDSIZE=$(QUICKSORT_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) quicksort.byte 10000
	@echo "--- fannkuchredux ---"
	MIN_EXPANSION_WORDSIZE=$(FANNKUCHREDUX_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) fannkuchredux.byte 7
	@echo "--- count_change ---"
	MIN_EXPANSION_WORDSIZE=$(COUNT_CHANGE_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) count_change.byte 50
	@echo "--- nbodies ---"
	MIN_EXPANSION_WORDSIZE=$(NBODIES_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) nbodies.byte 1000
	@echo "--- spectralnorm ---"
	MIN_EXPANSION_WORDSIZE=$(SPECTRALNORM_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) spectralnorm.byte 100
	@echo "--- mandelbrot ---"
	MIN_EXPANSION_WORDSIZE=$(MANDELBROT_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) mandelbrot.byte 100
	@echo "=== All smoke tests passed ==="

# ---- Correctness tests ----
#
# infix_closures.ml exercises interior (infix) pointers: mutually recursive
# OCaml closures share one heap block, and every function after the first is
# addressed by a pointer into the middle of that block.  The test confirms the
# heap really contains such pointers, that the parent-address formula in
# GC.Spec.Object.infix_addr_conds holds numerically, that a block reachable
# only through an interior pointer survives mark & sweep, and that the
# post-collection heap has exactly the shape it had before.
#
# Groups 8-10 do the same for the *nursery*: mutually recursive closures are
# allocated young, so an interior pointer to one points into the middle of a
# young block and Cheney copying must forward the enclosing block and re-apply
# the offset.  Both the major -> minor edge (remembered set) and the
# minor -> minor edge (Cheney scanning) are covered, and each is shown to have
# actually been promoted, so the nursery path is really the one exercised.
#
# Groups 11-12 move the interior pointer out of the heap and into a *root*: a
# local variable, scanned verbatim off the bytecode stack, is the only thing
# referring to the closure block.  A root cannot be replaced by its enclosing
# closure -- the mutator keeps calling through it -- so the offset has to
# survive the collection.  Group 12 keeps 24 such roots live simultaneously,
# one per frame of a recursion, with the collections forced at the bottom.
# Both collectors resolve roots (forward_if_minor_infix in the nursery,
# check_and_darken_bounded_spec in the major heap), and Phase H of
# docs/minor-infix-support-plan.md brought the specifications into line.
#
# Group 13 audits the heap the collector is *handed* rather than what it did
# with it: inside one collection-free window it establishes, on the live heap,
# that the closure blocks are in the nursery (positionally, between two young
# sentinels), that a root and a young field each hold an interior pointer into
# one, and that infix_addr_conds holds numerically -- exactly the shape
# GC.Gen.HeapInvariant.collection_heap_shape and
# GC.Gen.MinorCollectForwarding.Helpers.roots_valid_for_minor_collection now
# admit.  It then forces one minor collection and checks the result.
# spot/GC.SPOT.MinorInfixPre and spot/GC.SPOT.MinorInfixCall are the
# machine-checked counterparts: a concrete heap of exactly this shape, proved to
# satisfy gen_gc's precondition, and a Pulse call that runs the collector on it.
#
# It is run under the verified runtime and, as a differential check, under
# stock OCaml, where it must produce the same verdict.

correctness: $(addsuffix .byte, $(CORRECTNESS_TESTS))
	@echo "=== Correctness tests ==="
	@echo "--- infix_closures (verified generational GC) ---"
	MIN_EXPANSION_WORDSIZE=$(INFIX_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) infix_closures.byte
	@echo "--- infix_closures (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) infix_closures.byte
	@echo "--- no_scan (verified generational GC) ---"
	NO_SCAN_RUNTIME=verified MIN_EXPANSION_WORDSIZE=$(NO_SCAN_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) no_scan.byte
	@echo "--- no_scan (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) no_scan.byte
	@echo "--- make_vect_barrier (verified generational GC) ---"
	MIN_EXPANSION_WORDSIZE=$(MAKE_VECT_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) make_vect_barrier.byte
	@echo "--- make_vect_barrier (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) make_vect_barrier.byte
	@echo "--- nursery_no_scan_interior (verified generational GC) ---"
	MIN_EXPANSION_WORDSIZE=$(NURSERY_NO_SCAN_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) nursery_no_scan_interior.byte
	@echo "--- nursery_no_scan_interior (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) nursery_no_scan_interior.byte
	@echo "--- alloc_exact_promotion (verified generational GC) ---"
	MIN_EXPANSION_WORDSIZE=$(ALLOC_EXACT_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) alloc_exact_promotion.byte $(ALLOC_EXACT_MAJOR_WORDS)
	@echo "--- alloc_exact_promotion (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) alloc_exact_promotion.byte $(ALLOC_EXACT_MAJOR_WORDS)
	@echo "--- tiny_globals (verified generational GC) ---"
	TINY_GLOBALS_RUNTIME=verified $(VERIFIED_GEN_OCAMLRUN) tiny_globals.byte
	@echo "--- tiny_globals (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) tiny_globals.byte
	@echo "--- gc_explicit (verified generational GC) ---"
	GC_EXPLICIT_RUNTIME=verified MIN_EXPANSION_WORDSIZE=$(GC_EXPLICIT_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) gc_explicit.byte
	@echo "--- gc_explicit (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) gc_explicit.byte
	@echo "--- gc_explicit with OCAMLRUNPARAM=c (caml_shutdown at exit) ---"
	OCAMLRUNPARAM=c GC_EXPLICIT_RUNTIME=verified MIN_EXPANSION_WORDSIZE=$(GC_EXPLICIT_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) gc_explicit.byte
	@echo "--- large_alloc_garbage (verified generational GC) ---"
	MIN_EXPANSION_WORDSIZE=$(LARGE_ALLOC_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) large_alloc_garbage.byte $(LARGE_ALLOC_MAJOR_WORDS) $(LARGE_ALLOC_LEAVE_FREE)
	@echo "--- large_alloc_garbage (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) large_alloc_garbage.byte $(LARGE_ALLOC_MAJOR_WORDS) $(LARGE_ALLOC_LEAVE_FREE)
	@echo "--- gray_overflow (verified generational GC; gray stack overflows) ---"
	MIN_EXPANSION_WORDSIZE=$(GRAY_OVERFLOW_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) gray_overflow.byte $(GRAY_OVERFLOW_MAJOR_WORDS)
	@echo "--- gray_overflow (a 3-entry mark stack: the roots overflow it, every slice rescans) ---"
	VERGC_MARK_STACK=3 MIN_EXPANSION_WORDSIZE=$(GRAY_OVERFLOW_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) gray_overflow.byte $(GRAY_OVERFLOW_MAJOR_WORDS)
	@echo "--- gray_overflow (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) gray_overflow.byte $(GRAY_OVERFLOW_MAJOR_WORDS)
	@echo "--- obj_truncate (verified generational GC: Obj.truncate raises) ---"
	OBJ_TRUNCATE_RUNTIME=verified $(VERIFIED_GEN_OCAMLRUN) obj_truncate.byte
	@echo "--- obj_truncate (stock OCaml, differential check: it truncates) ---"
	$(UNCHANGED_OCAMLRUN) obj_truncate.byte
	$(DIFF) explicit_major '$(UNCHANGED_OCAMLRUN) explicit_major.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(EXPLICIT_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) explicit_major.byte'
	REQUIRE_MID_SWEEP=1 $(DIFF) incremental_sweep '$(UNCHANGED_OCAMLRUN) incremental_sweep.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(INCREMENTAL_SWEEP_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) incremental_sweep.byte'
	$(DIFF) write_barrier '$(UNCHANGED_OCAMLRUN) write_barrier.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(WRITE_BARRIER_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) write_barrier.byte'
	REQUIRE_MID_MARK=1 $(DIFF) incremental_mark '$(UNCHANGED_OCAMLRUN) incremental_mark.byte $(INCREMENTAL_MARK_REPS)' \
	  'MIN_EXPANSION_WORDSIZE=$(INCREMENTAL_MARK_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) incremental_mark.byte $(INCREMENTAL_MARK_REPS)'
	REQUIRE_MID_MARK=1 REQUIRE_MARKS_ENDED=1 $(DIFF) mark_scanned_writes '$(UNCHANGED_OCAMLRUN) mark_scanned_writes.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(MARK_SCANNED_WRITES_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) mark_scanned_writes.byte'
	$(WEAK) weak_arrays '$(UNCHANGED_OCAMLRUN) weak_arrays.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(WEAK_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) weak_arrays.byte'
	$(WEAK) ephemerons '$(UNCHANGED_OCAMLRUN) ephemerons.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(EPHE_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) ephemerons.byte'
	$(WEAK) ephe_ref_table_limit '$(UNCHANGED_OCAMLRUN) ephe_ref_table_limit.byte' \
	  '$(VERIFIED_GEN_OCAMLRUN) ephe_ref_table_limit.byte'
	@echo "--- deep_stack (verified generational GC; issue #41) ---"
	MIN_EXPANSION_WORDSIZE=$(DEEP_STACK_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) deep_stack.byte
	@echo "--- deep_stack (stock OCaml, differential check) ---"
	$(UNCHANGED_OCAMLRUN) deep_stack.byte
	@echo "--- unsupported_features (verified generational GC: must stop; issue #42) ---"
	./check_unsupported.sh "$(FINALISE_MSG)" $(VERIFIED_GEN_OCAMLRUN) unsupported_features.byte finalise
	./check_unsupported.sh "$(FINALISE_MSG)" $(VERIFIED_GEN_OCAMLRUN) unsupported_features.byte finalise_last
	@echo "--- unsupported_features (stock OCaml, differential check: runs through) ---"
	for m in finalise finalise_last; do \
	    $(UNCHANGED_OCAMLRUN) unsupported_features.byte $$m | grep -qx after || exit 1; \
	done
	@echo "=== Correctness tests passed ==="

# ---- Known-gap reproducers (expected to FAIL under the verified GC) ----
#
# Run these deliberately, e.g. `make known-gaps`.  Each one passes under
# stock OCaml and demonstrates a gap that is still open in the verified
# collector.  See docs/known-issues.md.
#
# Each gap prints one `KNOWN-GAP <test>: <status>` line, which CI collects
# into the job summary.
#
# A gap's test graduates to `correctness` once the fix lands, as
# nursery_no_scan_interior and alloc_exact_promotion (issue #19) did.
#
# There are currently none.

known-gaps: $(addsuffix .byte, $(KNOWN_GAP_TESTS))
	@echo "=== No known-gap reproducers outstanding ==="

# ---- Smoke tests, native (ocamlopt + verified gen GC's libasmrun.a) ----
# Same programs, same arguments and same heap sizes as the bytecode `test`
# target above -- kept in lockstep on purpose so the two are directly
# comparable, and so a native-only failure is informative. No compiler
# rebuild: stock ocamlopt links against the verified GC's libasmrun.a via -I.
#
# If this fails but `make test` passes, suspect the young_ptr <-> bump_ref
# translation before anything else (verified_gc/alloc_gen.c).

test-native: $(NATIVE_FILES) $(addsuffix .byte, $(NATIVE_DIFF_TESTS))
	@echo "=== Smoke tests, native (verified generational GC) ==="
	@echo "--- binarytrees ---"
	MIN_EXPANSION_WORDSIZE=$(BINARYTREES_MAJOR_WORDS) ./binarytrees.native 10
	@echo "--- fasta ---"
	MIN_EXPANSION_WORDSIZE=$(FASTA_MAJOR_WORDS) ./fasta.native 1000
	@echo "--- quicksort ---"
	MIN_EXPANSION_WORDSIZE=$(QUICKSORT_MAJOR_WORDS) ./quicksort.native 10000
	@echo "--- fannkuchredux ---"
	MIN_EXPANSION_WORDSIZE=$(FANNKUCHREDUX_MAJOR_WORDS) ./fannkuchredux.native 7
	@echo "--- count_change ---"
	MIN_EXPANSION_WORDSIZE=$(COUNT_CHANGE_MAJOR_WORDS) ./count_change.native 50
	@echo "--- nbodies ---"
	MIN_EXPANSION_WORDSIZE=$(NBODIES_MAJOR_WORDS) ./nbodies.native 1000
	@echo "--- spectralnorm ---"
	MIN_EXPANSION_WORDSIZE=$(SPECTRALNORM_MAJOR_WORDS) ./spectralnorm.native 100
	@echo "--- mandelbrot ---"
	MIN_EXPANSION_WORDSIZE=$(MANDELBROT_MAJOR_WORDS) ./mandelbrot.native 100
	@echo "--- gc_explicit (correctness; native keeps the nursery in young_ptr) ---"
	GC_EXPLICIT_RUNTIME=verified MIN_EXPANSION_WORDSIZE=$(GC_EXPLICIT_MAJOR_WORDS) ./gc_explicit.native
	@echo "--- large_alloc_garbage (issue #34) ---"
	MIN_EXPANSION_WORDSIZE=$(LARGE_ALLOC_MAJOR_WORDS) ./large_alloc_garbage.native $(LARGE_ALLOC_MAJOR_WORDS) $(LARGE_ALLOC_LEAVE_FREE)
	@echo "--- gray_overflow (gray stack overflows, so the rescan runs) ---"
	MIN_EXPANSION_WORDSIZE=$(GRAY_OVERFLOW_MAJOR_WORDS) ./gray_overflow.native $(GRAY_OVERFLOW_MAJOR_WORDS)
	VERGC_MARK_STACK=3 MIN_EXPANSION_WORDSIZE=$(GRAY_OVERFLOW_MAJOR_WORDS) ./gray_overflow.native $(GRAY_OVERFLOW_MAJOR_WORDS)
	@echo "--- obj_truncate (Obj.truncate raises) ---"
	OBJ_TRUNCATE_RUNTIME=verified ./obj_truncate.native
	$(DIFF) explicit_major.native '$(UNCHANGED_OCAMLRUN) explicit_major.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(EXPLICIT_MAJOR_WORDS) ./explicit_major.native'
	REQUIRE_MID_SWEEP=1 $(DIFF) incremental_sweep.native '$(UNCHANGED_OCAMLRUN) incremental_sweep.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(INCREMENTAL_SWEEP_MAJOR_WORDS) ./incremental_sweep.native'
	$(DIFF) write_barrier.native '$(UNCHANGED_OCAMLRUN) write_barrier.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(WRITE_BARRIER_MAJOR_WORDS) ./write_barrier.native'
	REQUIRE_MID_MARK=1 $(DIFF) incremental_mark.native '$(UNCHANGED_OCAMLRUN) incremental_mark.byte $(INCREMENTAL_MARK_REPS)' \
	  'MIN_EXPANSION_WORDSIZE=$(INCREMENTAL_MARK_MAJOR_WORDS) ./incremental_mark.native $(INCREMENTAL_MARK_REPS)'
	REQUIRE_MID_MARK=1 REQUIRE_MARKS_ENDED=1 $(DIFF) mark_scanned_writes.native '$(UNCHANGED_OCAMLRUN) mark_scanned_writes.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(MARK_SCANNED_WRITES_MAJOR_WORDS) ./mark_scanned_writes.native'
	$(WEAK) weak_arrays.native '$(UNCHANGED_OCAMLRUN) weak_arrays.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(WEAK_MAJOR_WORDS) ./weak_arrays.native'
	$(WEAK) ephemerons.native '$(UNCHANGED_OCAMLRUN) ephemerons.byte' \
	  'MIN_EXPANSION_WORDSIZE=$(EPHE_MAJOR_WORDS) ./ephemerons.native'
	$(WEAK) ephe_ref_table_limit.native '$(UNCHANGED_OCAMLRUN) ephe_ref_table_limit.byte' \
	  './ephe_ref_table_limit.native'
	@echo "--- deep_stack (issue #41: more roots than the old fixed buffer) ---"
	MIN_EXPANSION_WORDSIZE=$(DEEP_STACK_MAJOR_WORDS) ./deep_stack.native
	@echo "--- unsupported_features (issue #42: must stop) ---"
	./check_unsupported.sh "$(FINALISE_MSG)" ./unsupported_features.native finalise
	./check_unsupported.sh "$(FINALISE_MSG)" ./unsupported_features.native finalise_last
	@echo "=== All native smoke tests passed ==="

# ---- Benchmarks with hyperfine (3-way comparison) ----

benchmark: bench-all
	@echo "=== Benchmarks ==="

results:
	@mkdir -p results

binarytrees.bench: binarytrees.byte | results
	MIN_EXPANSION_WORDSIZE=$(BINARYTREES_MAJOR_WORDS) \
	hyperfine --export-csv results/$@.csv \
		--command-name 'verified-gen' '$(VERIFIED_GEN_OCAMLRUN) $< 16' \
		--command-name 'stock-ocaml'  '$(UNCHANGED_OCAMLRUN) $< 16'

binarytrees.stats: binarytrees.stats.byte | results
	rm -f results/$@.csv
	MIN_EXPANSION_WORDSIZE=$(BINARYTREES_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv binarytrees verified-gen $(VERIFIED_GEN_OCAMLRUN) $< 16
	MIN_EXPANSION_WORDSIZE=$(BINARYTREES_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv binarytrees stock-ocaml $(UNCHANGED_OCAMLRUN) $< 16

binarytrees.minheap: binarytrees.stats.byte | results
	rm -f results/$@.csv
	./bench_min_heap.sh results/$@.csv binarytrees $(BINARYTREES_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) $(UNCHANGED_OCAMLRUN) $< 16

fasta.bench: fasta.byte | results
	MIN_EXPANSION_WORDSIZE=$(FASTA_MAJOR_WORDS) \
	hyperfine --export-csv results/$@.csv \
		--command-name 'verified-gen' '$(VERIFIED_GEN_OCAMLRUN) $< 2500000' \
		--command-name 'stock-ocaml'  '$(UNCHANGED_OCAMLRUN) $< 2500000'

fasta.stats: fasta.stats.byte | results
	rm -f results/$@.csv
	MIN_EXPANSION_WORDSIZE=$(FASTA_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv fasta verified-gen $(VERIFIED_GEN_OCAMLRUN) $< 2500000
	MIN_EXPANSION_WORDSIZE=$(FASTA_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv fasta stock-ocaml $(UNCHANGED_OCAMLRUN) $< 2500000

fasta.minheap: fasta.stats.byte | results
	rm -f results/$@.csv
	./bench_min_heap.sh results/$@.csv fasta $(FASTA_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) $(UNCHANGED_OCAMLRUN) $< 2500000

quicksort.bench: quicksort.byte | results
	MIN_EXPANSION_WORDSIZE=$(QUICKSORT_MAJOR_WORDS) \
	hyperfine --export-csv results/$@.csv \
		--command-name 'verified-gen' '$(VERIFIED_GEN_OCAMLRUN) $< 5000000' \
		--command-name 'stock-ocaml'  '$(UNCHANGED_OCAMLRUN) $< 5000000'

quicksort.stats: quicksort.stats.byte | results
	rm -f results/$@.csv
	MIN_EXPANSION_WORDSIZE=$(QUICKSORT_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv quicksort verified-gen $(VERIFIED_GEN_OCAMLRUN) $< 5000000
	MIN_EXPANSION_WORDSIZE=$(QUICKSORT_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv quicksort stock-ocaml $(UNCHANGED_OCAMLRUN) $< 5000000

quicksort.minheap: quicksort.stats.byte | results
	rm -f results/$@.csv
	./bench_min_heap.sh results/$@.csv quicksort $(QUICKSORT_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) $(UNCHANGED_OCAMLRUN) $< 5000000

fannkuchredux.bench: fannkuchredux.byte | results
	MIN_EXPANSION_WORDSIZE=$(FANNKUCHREDUX_MAJOR_WORDS) \
	hyperfine --export-csv results/$@.csv \
		--command-name 'verified-gen' '$(VERIFIED_GEN_OCAMLRUN) $< 11' \
		--command-name 'stock-ocaml'  '$(UNCHANGED_OCAMLRUN) $< 11'

fannkuchredux.stats: fannkuchredux.stats.byte | results
	rm -f results/$@.csv
	MIN_EXPANSION_WORDSIZE=$(FANNKUCHREDUX_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv fannkuchredux verified-gen $(VERIFIED_GEN_OCAMLRUN) $< 11
	MIN_EXPANSION_WORDSIZE=$(FANNKUCHREDUX_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv fannkuchredux stock-ocaml $(UNCHANGED_OCAMLRUN) $< 11

fannkuchredux.minheap: fannkuchredux.stats.byte | results
	rm -f results/$@.csv
	./bench_min_heap.sh results/$@.csv fannkuchredux $(FANNKUCHREDUX_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) $(UNCHANGED_OCAMLRUN) $< 11

count_change.bench: count_change.byte | results
	MIN_EXPANSION_WORDSIZE=$(COUNT_CHANGE_MAJOR_WORDS) \
	hyperfine --export-csv results/$@.csv \
		--command-name 'verified-gen' '$(VERIFIED_GEN_OCAMLRUN) $< 150' \
		--command-name 'stock-ocaml'  '$(UNCHANGED_OCAMLRUN) $< 150'

count_change.stats: count_change.stats.byte | results
	rm -f results/$@.csv
	MIN_EXPANSION_WORDSIZE=$(COUNT_CHANGE_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv count_change verified-gen $(VERIFIED_GEN_OCAMLRUN) $< 150
	MIN_EXPANSION_WORDSIZE=$(COUNT_CHANGE_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv count_change stock-ocaml $(UNCHANGED_OCAMLRUN) $< 150

count_change.minheap: count_change.stats.byte | results
	rm -f results/$@.csv
	./bench_min_heap.sh results/$@.csv count_change $(COUNT_CHANGE_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) $(UNCHANGED_OCAMLRUN) $< 150

nbodies.bench: nbodies.byte | results
	MIN_EXPANSION_WORDSIZE=$(NBODIES_MAJOR_WORDS) \
	hyperfine --export-csv results/$@.csv \
		--command-name 'verified-gen' '$(VERIFIED_GEN_OCAMLRUN) $< 100000' \
		--command-name 'stock-ocaml'  '$(UNCHANGED_OCAMLRUN) $< 100000'

nbodies.stats: nbodies.stats.byte | results
	rm -f results/$@.csv
	MIN_EXPANSION_WORDSIZE=$(NBODIES_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv nbodies verified-gen $(VERIFIED_GEN_OCAMLRUN) $< 100000
	MIN_EXPANSION_WORDSIZE=$(NBODIES_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv nbodies stock-ocaml $(UNCHANGED_OCAMLRUN) $< 100000

nbodies.minheap: nbodies.stats.byte | results
	rm -f results/$@.csv
	./bench_min_heap.sh results/$@.csv nbodies $(NBODIES_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) $(UNCHANGED_OCAMLRUN) $< 100000

spectralnorm.bench: spectralnorm.byte | results
	MIN_EXPANSION_WORDSIZE=$(SPECTRALNORM_MAJOR_WORDS) \
	hyperfine --export-csv results/$@.csv \
		--command-name 'verified-gen' '$(VERIFIED_GEN_OCAMLRUN) $< 1000' \
		--command-name 'stock-ocaml'  '$(UNCHANGED_OCAMLRUN) $< 1000'

spectralnorm.stats: spectralnorm.stats.byte | results
	rm -f results/$@.csv
	MIN_EXPANSION_WORDSIZE=$(SPECTRALNORM_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv spectralnorm verified-gen $(VERIFIED_GEN_OCAMLRUN) $< 1000
	MIN_EXPANSION_WORDSIZE=$(SPECTRALNORM_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv spectralnorm stock-ocaml $(UNCHANGED_OCAMLRUN) $< 1000

spectralnorm.minheap: spectralnorm.stats.byte | results
	rm -f results/$@.csv
	./bench_min_heap.sh results/$@.csv spectralnorm $(SPECTRALNORM_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) $(UNCHANGED_OCAMLRUN) $< 1000

mandelbrot.bench: mandelbrot.byte | results
	MIN_EXPANSION_WORDSIZE=$(MANDELBROT_MAJOR_WORDS) \
	hyperfine --export-csv results/$@.csv \
		--command-name 'verified-gen' '$(VERIFIED_GEN_OCAMLRUN) $< 1000' \
		--command-name 'stock-ocaml'  '$(UNCHANGED_OCAMLRUN) $< 1000'

mandelbrot.stats: mandelbrot.stats.byte | results
	rm -f results/$@.csv
	MIN_EXPANSION_WORDSIZE=$(MANDELBROT_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv mandelbrot verified-gen $(VERIFIED_GEN_OCAMLRUN) $< 1000
	MIN_EXPANSION_WORDSIZE=$(MANDELBROT_MAJOR_WORDS) \
	./bench_stats.sh results/$@.csv mandelbrot stock-ocaml $(UNCHANGED_OCAMLRUN) $< 1000

mandelbrot.minheap: mandelbrot.stats.byte | results
	rm -f results/$@.csv
	./bench_min_heap.sh results/$@.csv mandelbrot $(MANDELBROT_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) $(UNCHANGED_OCAMLRUN) $< 1000

# Mark-heavy programs: binarytrees at depths 16 and 18, livemap, livegraph.
bench-mark: binarytrees.byte livemap.byte livegraph.byte | results
	hyperfine --export-csv results/$@.csv \
		--command-name 'binarytrees-16' 'MIN_EXPANSION_WORDSIZE=$(BT16_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) binarytrees.byte 16' \
		--command-name 'binarytrees-18' 'MIN_EXPANSION_WORDSIZE=$(BT18_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) binarytrees.byte 18' \
		--command-name 'livemap'        'MIN_EXPANSION_WORDSIZE=$(LIVEMAP_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) livemap.byte 1000000 1' \
		--command-name 'livegraph'      'MIN_EXPANSION_WORDSIZE=$(LIVEGRAPH_MAJOR_WORDS) $(VERIFIED_GEN_OCAMLRUN) livegraph.byte 1000000 4 4'

bench-all: $(BENCH_TARGETS)
	$(MAKE) bench-stats

bench-stats: $(STATS_TARGETS)

bench-min-heaps: $(MINHEAP_TARGETS)
	rm -f results/min_heaps.csv
	head -n 1 results/binarytrees.minheap.csv > results/min_heaps.csv
	tail -n +2 -q $(MINHEAP_CSVS) >> results/min_heaps.csv

.PHONY: bench-mark all test test-native correctness known-gaps benchmark bench-all bench-stats bench-min-heaps clean

clean:
	rm -f *.byte *.cmi *.cmo *.o gc_explicit.native gc_explicit.cmx \
	      tiny_globals/*.cmi tiny_globals/*.cmo
	rm -rf results
