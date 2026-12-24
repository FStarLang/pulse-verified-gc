# Makefile for Generational GC
#
# Builds on top of mark-and-sweep (major heap) and common modules.
# Verification: make verify
# Extraction:   make extract  (requires M&S and common already verified)
# Snapshot:     make snapshot (copies extracted C + krmllib headers)

FSTAR_HOME ?= $(CURDIR)/../fstar
FSTAR_EXE  ?= $(FSTAR_HOME)/bin/fstar.exe
KRML_HOME  ?= $(FSTAR_HOME)/karamel
KRML       ?= $(KRML_HOME)/krml

FSTAR_LIB  := $(shell $(FSTAR_EXE) --locate_lib 2>/dev/null)

C = ../common
M = ../mark-and-sweep

OUTPUT_DIR  = _output
EXTRACT_DIR = _extract
SNAPSHOT_DIR = snapshot

# Shared checked-file cache (see the root Makefile).  F* writes
# `M.fst.checked` into --cache_dir, which defaults to the current working
# directory, so every build in this repo points at one explicit directory.
CACHE_DIR ?= ../_cache

# --- F* flags ---------------------------------------------------------------

# Z3 version used for all SMT queries (bundled with the F* installation).
Z3_VERSION ?= 5.3.0

# Z3 4.15.3 regression workaround -- see the root Makefile for details.
# Applied per module (EAGER_QI_CHECKED), never globally: at the raised
# eager-instantiation threshold other modules hang instead.
EAGER_QI ?= --z3smtopt '(set-option :smt.qi.eager_threshold 100)'

# Z3 4.15.3 flakiness workaround -- see the top-level Makefile.
RETRY ?= --retry 3

# Hard per-query wall-clock bound; see the root Makefile for the rationale.
# Some Z3 4.15.3 searches never terminate and never charge the rlimit, so
# `--z3rlimit` alone cannot bound them.
Z3_TIMEOUT ?= --z3smtopt '(set-option :timeout 300000)'

FSTAR_FLAGS = \
  $(RETRY) \
  $(Z3_TIMEOUT) \
  --z3version $(Z3_VERSION) \
  --cache_checked_modules \
  --cache_dir $(CACHE_DIR) \
  --warn_error -321 \
  --report_assumes warn \
  --already_cached 'Prims FStar Pulse PulseCore -GC' \
  --include spec --include impl \
  --include $(C)/spec --include $(C)/lib --include $(C)/impl \
  --include $(M)/spec --include $(M)/impl

FSTAR = $(FSTAR_EXE) $(FSTAR_FLAGS)

# --- Sources ----------------------------------------------------------------

SPEC_SRC = $(wildcard spec/*.fst spec/*.fsti)
IMPL_SRC = $(wildcard impl/*.fst impl/*.fsti)

# Exclude SPOT test files from orphan checking (they are tests, not production code)
SPOT_SRC = spec/GC.Gen.SPOT.fst spec/GC.Gen.SPOT.Lemmas.fst impl/GC.Gen.SPOT.Pulse.fst impl/GC.Gen.SPOT.Simple.fst impl/GC.Gen.SPOT.Full.fst
ALL_SRC  = $(filter-out $(SPOT_SRC),$(SPEC_SRC) $(IMPL_SRC))

# All checked files land in one shared cache, so targets are derived from the
# module file name alone.
checked = $(addprefix $(CACHE_DIR)/,$(addsuffix .checked,$(notdir $(1))))

# GC.Gen.Impl is the collector's entry points.
# GC.Gen.SweepPhase (promotion mid-sweep; the program's own events are
# GC.Spec.SweepPhase.Mutator, reached through it),
# GC.Gen.SweepPhase.Minor (a minor collection mid-sweep) and
# GC.Gen.SweepPhase.Safety (safety over the sweep phase) and
# GC.Gen.SweepPhase.Completeness (a minor collection mid-sweep, for the sweep
# phase's completeness) are theorems about it; the first two are also reached
# through it, Safety and Completeness only as roots; GC.Gen.Run.Simulation
# (mutator equivalence, which reaches GC.Gen.Run.Invariant, the theorems of a
# run of the whole cycle), GC.Gen.Cheney.Soundness (what a minor collection
# forwards, for it), GC.Gen.Run.Hoisted (the hoisted run) and
# GC.Gen.Run.Observation (observational equivalence),
# GC.Gen.Run.FloatingGarbage (how long garbage survives) and
# GC.Gen.Run.Snapshot (a cycle frees exactly the garbage at its start) are
# roots too,
# as are GC.Gen.SweepPhase.Cycle, GC.Gen.MarkPhase.Cycle and GC.Gen.Cycle
# (runs of the sweep, of marking and of the cycle, which the page
# allocator's cycle proofs build on).
ROOT_SRC = impl/GC.Gen.Impl.fsti impl/GC.Gen.Impl.fst impl/GC.Gen.Impl.Extract.fst impl/GC.Gen.Impl.Barrier.fsti impl/GC.Gen.Impl.Barrier.fst spec/GC.Gen.SweepPhase.fst spec/GC.Gen.SweepPhase.Minor.fst spec/GC.Gen.SweepPhase.Safety.fst spec/GC.Gen.SweepPhase.Completeness.fst spec/GC.Gen.MarkPhase.Alloc.fst spec/GC.Gen.MarkPhase.Completeness.fst spec/GC.Gen.MarkPhase.Safety.fst spec/GC.Gen.Run.Simulation.fsti spec/GC.Gen.Run.Simulation.fst spec/GC.Gen.Run.Simulation.Enabled.fsti spec/GC.Gen.Run.Simulation.Enabled.fst spec/GC.Gen.Run.Simulation.Frame.fst spec/GC.Gen.Run.Simulation.Alloc.fst spec/GC.Gen.Run.Simulation.Steps.fst spec/GC.Gen.Run.Simulation.Collector.fsti spec/GC.Gen.Run.Simulation.Collector.fst spec/GC.Gen.Run.Simulation.Minor.fsti spec/GC.Gen.Run.Simulation.Minor.fst spec/GC.Gen.Cheney.Soundness.fsti spec/GC.Gen.Cheney.Soundness.fst spec/GC.Gen.Run.Hoisted.fsti spec/GC.Gen.Run.Hoisted.fst spec/GC.Gen.Run.Observation.fsti spec/GC.Gen.Run.Observation.fst spec/GC.Gen.Run.FloatingGarbage.fsti spec/GC.Gen.Run.FloatingGarbage.fst spec/GC.Gen.Run.Snapshot.fsti spec/GC.Gen.Run.Snapshot.fst spec/GC.Gen.SweepPhase.Cycle.fst spec/GC.Gen.MarkPhase.Cycle.fst spec/GC.Gen.Cycle.fst
ROOT_CHECKED = $(call checked,$(ROOT_SRC))
ALL_CHECKED  = $(call checked,$(ALL_SRC))

# --- Auto-generated dependency graph ----------------------------------------

.depend: Makefile $(ALL_SRC)
	$(FSTAR) --dep full $(ROOT_SRC) --output_deps_to $@.raw
	@awk -v cwd="$$(pwd)/" -v proj="$$(cd .. && pwd)/" ' \
	  { gsub(cwd, ""); gsub(proj, "../") } \
	  /^[^ \t].*:/ { flush(); split($$0, a, ":"); target = a[1]; \
	    keep = (target ~ /\.checked$$/); n = 0; next } \
	  keep { line = $$0; sub(/^[ \t]+/, "", line); sub(/[ \t]*\\?[ \t]*$$/, "", line); \
	    if (line ~ /\.checked$$/) deps[++n] = line } \
	  END { flush() } \
	  function flush() { if (!keep || target == "") return; \
	    print target ": \\"; \
	    for (i=1;i<=n;i++) print "\t" deps[i] (i < n ? " \\" : ""); \
	    print ""; delete deps; n=0 }' $@.raw > $@
	@printf '\nDEP_CHECKED := ' >> $@
	@awk '/^[^ \t].*\.checked:/ { target=$$1; sub(/:$$/, "", target); \
	    print target }' $@ \
	  | sort -u | tr '\n' ' ' >> $@
	@printf '\n' >> $@
	@rm -f $@.raw

# --- Default goal -----------------------------------------------------------

.PHONY: all verify check-orphans extract snapshot clean

all: verify

# Bind every cache target to its source file so `$<` is always the source.
define bind_source
$(CACHE_DIR)/$(notdir $(1)).checked: $(1)
endef
$(foreach s,$(SPEC_SRC) $(IMPL_SRC),$(eval $(call bind_source,$(s))))

-include .depend

# Restrict the dependency closure to this directory's own modules, then map
# each checked file back to the source it was built from.
VERIFY_CHECKED = $(filter $(ALL_CHECKED),$(DEP_CHECKED))
REACHABLE_SRC = $(foreach c,$(VERIFY_CHECKED), \
                  $(filter %/$(patsubst %.checked,%,$(notdir $(c))),$(ALL_SRC)))
ORPHAN_SRC = $(filter-out $(REACHABLE_SRC),$(ALL_SRC))

# --- Pattern rules (verification) -------------------------------------------
#
# One rule for every module; per-module SMT tuning goes through the
# target-specific variable EXTRA_FLAGS.  `private` stops GNU make from
# propagating it to the target's prerequisites.

# Modules that hang at Z3 4.15.3's default eager-instantiation threshold.
#
# Opt-in, not a default: at the raised threshold other modules diverge instead.
# See the top-level Makefile for the rationale.
EAGER_QI_CHECKED = \
  $(CACHE_DIR)/GC.Gen.Cheney.fst.checked \
  $(CACHE_DIR)/GC.Gen.Cheney.Dense.fst.checked \
  $(CACHE_DIR)/GC.Gen.CheneyPreservation.Forwarding.fst.checked \
  $(CACHE_DIR)/GC.Gen.CheneyPreservation.Frame.fst.checked \
  $(CACHE_DIR)/GC.Gen.CheneyPreservation.NonBlueOrigin.fsti.checked \
  $(CACHE_DIR)/GC.Gen.CombinedGraph.fst.checked \
  $(CACHE_DIR)/GC.Gen.MinorCollectForwarding.Edges.fst.checked \
  $(CACHE_DIR)/GC.Gen.MinorCollectForwarding.Reflection.fst.checked \
  $(CACHE_DIR)/GC.Gen.PromoteUpdate.BlueAlloc.fst.checked \
  $(CACHE_DIR)/GC.Gen.Promote.fst.checked \
  $(CACHE_DIR)/GC.Gen.TwoPassEquiv.fst.checked \
  $(CACHE_DIR)/GC.Gen.Impl.Cheney.fst.checked

$(EAGER_QI_CHECKED): private EXTRA_FLAGS = $(EAGER_QI)

# GC.Gen.Promote.fst needs a higher rlimit for abstract heap_size proofs
$(CACHE_DIR)/GC.Gen.Promote.fst.checked: private EXTRA_FLAGS = --z3rlimit_factor 3 $(EAGER_QI)

$(filter-out $(EAGER_QI_CHECKED),$(call checked,$(wildcard impl/*.fst impl/*.fsti))): \
  private EXTRA_FLAGS = --z3rlimit 160

$(filter $(EAGER_QI_CHECKED),$(call checked,$(wildcard impl/*.fst impl/*.fsti))): \
  private EXTRA_FLAGS = --z3rlimit 160 $(EAGER_QI)

$(CACHE_DIR)/%.checked:
	@mkdir -p $(CACHE_DIR)
	$(FSTAR) $(EXTRA_FLAGS) $<

$(OUTPUT_DIR):
	@mkdir -p $@

# Verify the GC.Gen.Impl root closure and fail if new orphan modules appear.
check-orphans:
	@if [ -n "$(strip $(ORPHAN_SRC))" ]; then \
	  echo "=== unreachable generational modules from $(ROOT_SRC) ==="; \
	  printf '  %s\n' $(ORPHAN_SRC); \
	  exit 1; \
	fi

verify: check-orphans $(VERIFY_CHECKED)
	@echo "=== GC.Gen.Impl root closure verified ==="

# === Extraction (Custard .krml → C) ==========================================
#
# Extracts generational impl + mark-and-sweep impl + common impl into a
# single C file via KaRaMeL bundling.
#
# F*'s Custard backend (`--codegen KrmlC`) extracts everything reachable from
# its entry points in one run, into a single file $(OUTPUT_DIR)/Custard.krml.
# `--custard_split` keeps one KaRaMeL module per F* module, so the bundles
# below still name F* modules.  The entry modules are the API modules of the
# C bundle; Custard roots the values their interfaces declare.
#
# The file named is GC.Gen.Impl.Barrier.fst: it depends on GC.Gen.Impl, which
# depends on every other entry module, so it loads them all (F* takes one
# file here).
#
# Prerequisites: M&S and common .checked files must already exist
# (run `make -C ../mark-and-sweep verify` first if needed).

# --- Modules to extract -----------------------------------------------------

CUSTARD_ENTRY_MODS = \
  GC.Gen.Impl GC.Gen.Impl.Barrier GC.Gen.Impl.MinorHeap GC.Gen.Impl.Cheney GC.Gen.Impl.UpdatePtrs \
  GC.Impl GC.Impl.Allocator GC.Impl.MarkBounded \
  GC.Impl.FFGen GC.Impl.FFRt \
  GC.Impl.FFMinorGen GC.Impl.Pages.TopMark GC.Impl.Pages.TopRt

# The first-fit code as the runtime drives it under VERGC_FF=1 (design
# doc §18.31): GC.Impl.FFRt (init_rt, alloc_rt, grow_rt, minor_rt, start_rt,
# sweep_rt, finish_rt, full_rt, phase_rt) and, through it, GC.Impl.FFGen
# (allocg, writeg, yallocg, sliceg, ...).  They keep their module prefix in
# C, and so do the modules below them whose names clash with akhil's:
# GC.Impl.FFMinor and GC.Impl.FFForward (`minor_collect`, `scan_loop`,
# `scan_one`, `forward_if_minor`, ...: as internal modules they would take
# the short names and akhil's would become `minor_collect0`, ...), and
# GC.Impl.Pages.TopMinor (so that its global `fsz`, the forwarding array's
# length, is the public GC_Impl_Pages_TopMinor_fsz, which krmlinit.c can
# reset from the runtime's nursery size; internal, it is a static folded
# from the spec's 2048-byte nursery).  The checked files come from the
# top-level verify, through GC.Gen.Impl.Extract.

# Our first-fit minor collection (design doc §18.20), which the bridge calls
# under VERGC_MINOR=ff.  It and the modules it calls (GC.Impl.FFMinor,
# GC.Impl.FFForward) keep their module prefix in C: their functions
# (`minor_collect`, `scan_loop`, `scan_one`, `forward_if_minor`, ...) share
# names with akhil's, which are extracted without a prefix.  The checked
# file comes from the top-level verify (it is in ../mark-and-sweep/impl).
FF_CHECKED = $(CACHE_DIR)/GC.Impl.FFMinorGen.fst.checked

# The pages code as the runtime drives it under VERGC_ALLOC=pages (design
# doc §18.22): GC.Impl.Pages.TopRt (init_rt, alloc_rt, grow_rt, minor_rt,
# sweep_rt, full_rt, phase_rt; init_rt is TopMark.init3 on a heap that is
# zero on entry, without zeroing it, and the runtime calls it at start-up in
# place of init3) and GC.Impl.Pages.TopMark (write3, start3, slice3, ...),
# whose minor collection is GC.Impl.Pages.Minor, our verified
# page promotion.  They keep their prefix for the same reason, and so do the
# modules below them whose names clash with akhil's (see the bundle below).
# Their checked files come from the top-level verify too, through
# GC.Gen.Impl.Extract.

# The modules extracted without their prefix.  GC.Spec.Heap is not one: it
# put no symbol in the C before the first-fit and pages code, and FFGen's
# `writeg` and the pages wrappers call its `hd_address`, which would clash
# with GC.Impl.Heap's (KaRaMeL would rename akhil's to hd_address0); with
# its prefix it is
# GC_Spec_Heap_hd_address, in the spec bundle.
ALL_KRML_MODS = \
  GC.Gen.Impl GC.Gen.Impl.Barrier GC.Gen.Impl.MarkSlice GC.Gen.Impl.MinorHeap GC.Gen.Impl.Cheney \
  GC.Gen.Impl.Promote GC.Gen.Impl.UpdatePtrs \
  GC.Gen.Base \
  GC.Impl GC.Impl.Fields \
  GC.Impl.MarkBounded \
  GC.Impl.FusedSweepCoalesce GC.Impl.Allocator \
  GC.Impl.ArrayWord GC.Impl.Heap GC.Impl.Object GC.Impl.Stack \
  GC.Spec.ZeroAddr GC.Spec.Base GC.Spec.Object \
  GC.Lib.Header GC.Lib.Address

CUSTARD_KRML = $(OUTPUT_DIR)/Custard.krml

# --- .krml extraction rule --------------------------------------------------

# GC.Impl.FFRt, GC.Impl.FFMinorGen and GC.Impl.Pages.TopRt are not
# dependencies of GC.Gen.Impl.Barrier, and with --ext fly_deps F* takes one
# file, so the root is GC.Gen.Impl.Extract, which names them all.
$(CUSTARD_KRML): verify $(FF_CHECKED) $(CACHE_DIR)/GC.Gen.Impl.Extract.fst.checked | $(OUTPUT_DIR)
	$(FSTAR) --odir $(OUTPUT_DIR) --codegen KrmlC --custard_split \
	  $(addprefix --custard_entry_module ,$(CUSTARD_ENTRY_MODS)) \
	  GC.Gen.Impl.Extract.fst

$(FF_CHECKED):
	$(MAKE) -C .. _cache/GC.Impl.FFMinorGen.fst.checked

# --- KaRaMeL bundling (.krml → C) ------------------------------------------
#
# Bundle layout:
#   GC_Gen_Impl.{c,h}  — all gen + M&S impl code (one translation unit),
#                        including the Pulse.Lib.Array functions it calls
#   Spec/constants      — heap_size_u64, minor_heap_size_u64, color enum (internal)
#
# API (public in header): GC.Gen.Impl, GC.Gen.Impl.Barrier, GC.Gen.Impl.MinorHeap, GC.Impl, GC.Impl.Allocator,
#                         GC.Impl.FFRt, GC.Impl.FFGen (prefixed: GC_Impl_FFRt_minor_rt,
#                         GC_Impl_FFGen_writeg, ...),
#                         GC.Impl.FFMinorGen (prefixed: GC_Impl_FFMinorGen_minor_collect),
#                         GC.Impl.FFMinor, GC.Impl.FFForward (public only so that they keep their
#                         prefix: as internal functions KaRaMeL would give them the short names
#                         and rename akhil's minor_collect, scan_loop, forward_if_minor instead),
#                         GC.Impl.Pages.TopRt, GC.Impl.Pages.TopMark (prefixed: GC_Impl_Pages_TopRt_minor_rt,
#                         GC_Impl_Pages_TopMark_write3, ...),
#                         GC.Impl.Pages.Minor, GC.Impl.Pages.Cheney, GC.Impl.Pages.Forward (public only
#                         to keep their prefix, as FFMinor's: else akhil's minor_collect, scan_loop,
#                         scan_one, forward_if_minor become minor_collect0, ...),
#                         GC.Impl.Pages.TopMinor (public so that its global `fsz`, the forwarding
#                         array's length, is GC_Impl_Pages_TopMinor_fsz, which krmlinit.c resets from
#                         the runtime's nursery size; internal, it is a static folded from the spec's
#                         2048-byte nursery)
# Internal (static):      Cheney, Promote, UpdatePtrs, Mark, Sweep, Fields, ...
# Hidden (no C output):   Spec modules, Prims, FStar, Pulse
#
# Custard does not mark definitions missing from a module's interface as
# private, so every function of an API module appears in GC_Gen_Impl.h.

KRML_FLAGS = \
  -tmpdir $(EXTRACT_DIR) \
  -skip-compilation -skip-linking \
  -bundle 'GC.Gen.Impl+GC.Gen.Impl.Barrier+GC.Gen.Impl.MinorHeap+GC.Gen.Impl.Cheney+GC.Gen.Impl.UpdatePtrs+GC.Impl+GC.Impl.Allocator+GC.Impl.MarkBounded+GC.Impl.FFGen+GC.Impl.FFRt+GC.Impl.FFMinorGen+GC.Impl.FFMinor+GC.Impl.FFForward+GC.Impl.Pages.TopRt+GC.Impl.Pages.TopMark+GC.Impl.Pages.Minor+GC.Impl.Pages.Cheney+GC.Impl.Pages.Forward+GC.Impl.Pages.TopMinor=GC.Gen.Impl.*,GC.Impl.*,Pulse.Lib.Array[rename=GC_Gen_Impl]' \
  -bundle 'GC.Spec.ZeroAddr=GC.Spec.ZeroAddr' \
  -bundle 'GC.Gen.Base,GC.Spec.*,GC.Lib.Header,GC.Lib.Address' \
  $(foreach m,$(ALL_KRML_MODS),-no-prefix $(m)) \
  -warn-error -2-9-15

$(EXTRACT_DIR):
	@mkdir -p $@

$(EXTRACT_DIR)/GC_Gen_Impl.c: $(CUSTARD_KRML) | $(EXTRACT_DIR)
	$(KRML) $(KRML_FLAGS) $(CUSTARD_KRML)

extract: $(EXTRACT_DIR)/GC_Gen_Impl.c
	@echo "=== Extraction complete: $(EXTRACT_DIR)/GC_Gen_Impl.{c,h} ==="

# --- Snapshot ---------------------------------------------------------------

snapshot: extract
	@echo "=== Creating snapshot ==="
	@mkdir -p $(SNAPSHOT_DIR)/krmllib/krml/internal $(SNAPSHOT_DIR)/internal
	@rm -f $(SNAPSHOT_DIR)/internal/*.h
	@cp $(EXTRACT_DIR)/GC_Gen_Impl.c $(SNAPSHOT_DIR)/
	@cp $(EXTRACT_DIR)/GC_Gen_Impl.h $(SNAPSHOT_DIR)/
	@cp $(EXTRACT_DIR)/GC_Gen_Base_GC_Spec_GC_Lib_Header_GC_Lib_Address.c $(SNAPSHOT_DIR)/ 2>/dev/null || true
	@cp $(EXTRACT_DIR)/GC_Spec_ZeroAddr.h $(SNAPSHOT_DIR)/ 2>/dev/null || true
	@cp $(EXTRACT_DIR)/internal/*.h $(SNAPSHOT_DIR)/internal/ 2>/dev/null || true
	@# Copy krmlinit.h but NOT krmlinit.c (we have a clean replacement in snapshot/)
	@cp $(EXTRACT_DIR)/krmlinit.h $(SNAPSHOT_DIR)/
	@cp $(KRML_HOME)/include/krmllib.h $(SNAPSHOT_DIR)/krmllib/ 2>/dev/null || true
	@cp -r $(KRML_HOME)/krmllib/dist/minimal/* $(SNAPSHOT_DIR)/krmllib/ 2>/dev/null || true
	@cp $(KRML_HOME)/include/krml/*.h $(SNAPSHOT_DIR)/krmllib/krml/ 2>/dev/null || true
	@cp $(KRML_HOME)/include/krml/internal/*.h $(SNAPSHOT_DIR)/krmllib/krml/internal/ 2>/dev/null || true
	@echo "=== Snapshot updated ==="

# --- Cleanup ----------------------------------------------------------------

clean:
	rm -f $(ALL_CHECKED)
	rm -f .depend .depend.raw
	rm -rf $(OUTPUT_DIR) $(EXTRACT_DIR)
