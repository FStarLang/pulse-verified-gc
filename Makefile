# Root Makefile for pulse-verified-gc
#
# Single unified build: one `fstar.exe --dep full` scan across ALL sources
# (common + mark-and-sweep + generational).  Enables `make -j8` for truly
# parallel, incremental verification.
#
# Usage:
#   make                Verify all modules
#   make common         Verify common/ only
#   make mark-and-sweep Verify mark-and-sweep/ + common/
#   make generational   Verify generational/ + mark-and-sweep/ + common/
#   make extract        Verify + extract the generational GC to C
#   make clean          Clean all build artifacts

FSTAR_HOME ?= $(CURDIR)/fstar
FSTAR_EXE  ?= $(FSTAR_HOME)/bin/fstar.exe
KRML_HOME  ?= $(FSTAR_HOME)/karamel
KRML       ?= $(KRML_HOME)/krml

FSTAR_LIB  := $(shell $(FSTAR_EXE) --locate_lib 2>/dev/null)

# Z3 version used for all SMT queries (bundled with the F* installation).
Z3_VERSION ?= 5.3.0

# Z3 4.15.3 regression workaround.
#
# Z3's default `smt.qi.eager_threshold` is 10.  On 4.15.3 a number of this
# repo's goals send the solver into a search that never terminates *and* never
# charges the rlimit, so `--z3rlimit` cannot bound it; the same queries are
# discharged in seconds by Z3 4.13.3.  Raising the eager-instantiation
# threshold restores 4.13.3-like behaviour for those modules
# (GC.Spec.Allocator.fst: >15min hang -> 81s).
#
# It cannot be applied globally: at the higher threshold *other* modules (e.g.
# GC.Spec.DFS, GC.Spec.Heap) hang instead.  Modules are therefore opted in
# individually, through EAGER_QI_CHECKED below.
EAGER_QI ?= --z3smtopt '(set-option :smt.qi.eager_threshold 100)'

OUTPUT_DIR = _output

# Shared checked-file cache.
#
# F* writes `M.fst.checked` into `--cache_dir`, which defaults to the *current
# working directory* (it no longer drops the file next to the source).  Pointing
# every build at one explicit directory keeps `--dep full` output, the pattern
# rules below, and the per-directory Makefiles all in agreement.
CACHE_DIR ?= _cache

# --- Include paths (all directories visible to all modules) -----------------

INCLUDES = \
  --include common/spec --include common/lib --include common/impl \
  --include mark-and-sweep/spec --include mark-and-sweep/impl \
  --include generational/spec --include generational/impl

# --- F* base flags ----------------------------------------------------------

# Z3 4.15.3 flakiness workaround.
#
# Under Z3 4.15.3 a number of otherwise trivial goals (nat-ness side
# conditions, `x % 8 == 0` alignment facts, `fuel - 1 >= 0`) intermittently
# send the solver down a search path that exhausts the rlimit, in contexts
# where a neighbouring, identical goal is discharged in milliseconds.  Retrying
# the query with a fresh solver clears them.  `--retry N` re-runs a *failing*
# query up to N times and succeeds on the first one that goes through, so it
# costs nothing on the (vast majority of) queries that succeed immediately.
RETRY ?= --retry 3

# Hard per-query wall-clock bound.
#
# Some Z3 4.15.3 searches never terminate *and never charge the rlimit*, so
# `--z3rlimit` cannot bound them and the module hangs indefinitely (measured:
# >90 minutes on GC.Spec.Allocator.Lemmas.Part2 and several generational spec
# modules).  A hard `smt.timeout` turns those hangs back into ordinary query
# failures, which `--retry` can then absorb and which point at a source line
# instead of leaving the build wedged.
#
# 300 s is far above any query in this repository that legitimately succeeds
# (the slowest measured is well under 60 s), so it only ever fires on a runaway
# search.
Z3_TIMEOUT ?= --z3smtopt '(set-option :timeout 300000)'

FSTAR_FLAGS = \
  $(RETRY) \
  $(Z3_TIMEOUT) \
  $(OTHERFLAGS) \
  --cache_checked_modules \
  --cache_dir $(CACHE_DIR) \
  --z3version $(Z3_VERSION) \
  --odir $(OUTPUT_DIR) \
  --warn_error -321 \
  --report_assumes warn \
  --already_cached 'Prims FStar Pulse PulseCore -GC' \
  $(INCLUDES)

FSTAR = $(FSTAR_EXE) $(FSTAR_FLAGS)

# --- Sources ----------------------------------------------------------------

# True entry points: only scan dependencies from these roots
# This identifies orphaned/unused files that are not reachable
ROOT_MODULES = \
  mark-and-sweep/spec/GC.Spec.Partition.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.Arith.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.Sum.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.Words.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.Nursery.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.Balance.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.Steady.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.Witness.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.WitnessTwo.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.WitnessFF.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.WitnessPages.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.Trigger.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.Bridge.fst \
  mark-and-sweep/spec/GC.Spec.Pacing.BridgeWitness.fst \
  mark-and-sweep/spec/GC.Spec.Allocator.Oom.fst \
  mark-and-sweep/impl/GC.Impl.MarkBoundedRootLemmas.fsti \
  mark-and-sweep/impl/GC.Impl.MarkBoundedRootLemmas.fst \
  mark-and-sweep/spec/GC.Spec.FusedSweep.Facts.fst \
  generational/spec/GC.Gen.SweepPhase.fst \
  generational/spec/GC.Gen.SweepPhase.Minor.fst \
  generational/spec/GC.Gen.SweepPhase.Safety.fst \
  generational/spec/GC.Gen.SweepPhase.Completeness.fst \
  mark-and-sweep/spec/GC.Spec.SweepPhase.Completeness.fst \
  mark-and-sweep/spec/GC.Spec.SweepPhase.Intrinsic.End.fst \
  mark-and-sweep/spec/GC.Spec.MarkPhase.fst \
  mark-and-sweep/spec/GC.Spec.MarkPhase.Mutator.fst \
  mark-and-sweep/spec/GC.Spec.MarkPhase.Alloc.fst \
  generational/spec/GC.Gen.MarkPhase.Minor.fst \
  generational/spec/GC.Gen.MarkPhase.Alloc.fst \
  mark-and-sweep/spec/GC.Spec.MarkPhase.Completeness.fst \
  generational/spec/GC.Gen.MarkPhase.Completeness.fst \
  generational/spec/GC.Gen.MarkPhase.Safety.fst \
  generational/spec/GC.Gen.MarkPhase.Walk.fst \
  generational/spec/GC.Gen.Run.Simulation.fsti \
  generational/spec/GC.Gen.Run.Simulation.fst \
  generational/spec/GC.Gen.Run.Simulation.Enabled.fsti \
  generational/spec/GC.Gen.Run.Simulation.Enabled.fst \
  generational/spec/GC.Gen.Run.Simulation.Frame.fst \
  generational/spec/GC.Gen.Run.Simulation.Alloc.fst \
  generational/spec/GC.Gen.Run.Simulation.Steps.fst \
  generational/spec/GC.Gen.Run.Simulation.Collector.fsti \
  generational/spec/GC.Gen.Run.Simulation.Collector.fst \
  generational/spec/GC.Gen.Run.Simulation.Minor.fsti \
  generational/spec/GC.Gen.Run.Simulation.Minor.fst \
  generational/spec/GC.Gen.Run.Hoisted.fsti \
  generational/spec/GC.Gen.Run.Hoisted.fst \
  generational/spec/GC.Gen.Run.Observation.fsti \
  generational/spec/GC.Gen.Run.Observation.fst \
  generational/spec/GC.Gen.Run.FloatingGarbage.fsti \
  generational/spec/GC.Gen.Run.FloatingGarbage.fst \
  generational/spec/GC.Gen.Run.Snapshot.fsti \
  generational/spec/GC.Gen.Run.Snapshot.fst \
  generational/spec/GC.Gen.Cheney.Soundness.fsti \
  generational/spec/GC.Gen.Cheney.Soundness.fst \
  mark-and-sweep/impl/GC.Impl.Correct.fst \
  mark-and-sweep/spec/GC.Spec.FreeLists.Push.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Init.fst \
  mark-and-sweep/spec/GC.Spec.Pages.PoolInit.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Theorems.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Alloc.fst \
  mark-and-sweep/spec/GC.Spec.Pages.SweepAll.fst \
  mark-and-sweep/spec/GC.Spec.Pages.SweepOrder.fst \
  mark-and-sweep/spec/GC.Spec.Pages.SweepVacuity.fst \
  mark-and-sweep/spec/GC.Spec.Pages.CarveWitness.fst \
  mark-and-sweep/spec/GC.Spec.Pages.ReadyWitness.fst \
  mark-and-sweep/spec/GC.Spec.AllocIface.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Allocator.fsti \
  mark-and-sweep/spec/GC.Spec.Pages.Allocator.fst \
  mark-and-sweep/spec/GC.Spec.Pages.GcCorrect.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Vacuity.fst \
  mark-and-sweep/spec/GC.Spec.Pages.MidSweepRun.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Cycle.Vacuity.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Cycle.Write.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Cycle.VacuityDark.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Cycle.Carried.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Cycle.CarriedVacuity.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Cycle.MinorVacuity.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Cycle.MinorVacuity2.fst \
  mark-and-sweep/spec/GC.Spec.Pages.MidSweepVacuity.fst \
  mark-and-sweep/spec/GC.Spec.Pages.IncrVacuity.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Cycle.IdleVacuity.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Promote.PulseVacuity.fst \
  mark-and-sweep/spec/GC.Spec.Top.Vacuity.fst \
  mark-and-sweep/spec/GC.Spec.Top.Broken.fst \
  mark-and-sweep/spec/GC.Spec.Top.PagesFree.fst \
  mark-and-sweep/spec/GC.Spec.Top.ByteRep.fst \
  mark-and-sweep/spec/GC.Spec.Top.PagesFrame.fst \
  mark-and-sweep/spec/GC.Spec.Top.PagesStepOk.fst \
  mark-and-sweep/spec/GC.Spec.Top.PagesFits.fst \
  mark-and-sweep/spec/GC.Spec.Top.PagesComps.fst \
  mark-and-sweep/spec/GC.Spec.Top.FFComps.fst \
  mark-and-sweep/spec/GC.Spec.Top.FFWInc.fst \
  mark-and-sweep/spec/GC.Spec.Top.FollowWitness.fst \
  mark-and-sweep/spec/GC.Spec.Top.Correct.fst \
  mark-and-sweep/spec/GC.Spec.Top.T2.fst \
  mark-and-sweep/spec/GC.Spec.Top.T1.fst \
  mark-and-sweep/spec/GC.Spec.Top.PWHyps.fst \
  mark-and-sweep/impl/GC.Impl.Pages.Top.fst \
  mark-and-sweep/impl/GC.Impl.Pages.TopMinor.fst \
  mark-and-sweep/impl/GC.Impl.FFTop.fst \
  mark-and-sweep/spec/GC.Spec.Top.FFNoGrow.fst \
  mark-and-sweep/spec/GC.Spec.Top.FFRepeat.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodeFFGen.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodeFFWrite.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodeFFMark.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodeFFMinor.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodeFFDup.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodeFFGlue.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodeFFOwn.fst \
  mark-and-sweep/spec/GC.Spec.Top.FFStop.fst \
  mark-and-sweep/spec/GC.Spec.Top.FFWCoalHeap.fst \
  mark-and-sweep/spec/GC.Spec.Top.FFWCoal.fst \
  mark-and-sweep/spec/GC.Spec.Top.T1Phys.fst \
  mark-and-sweep/impl/GC.Impl.FFForward.fst \
  mark-and-sweep/impl/GC.Impl.FFMinor.fst \
  mark-and-sweep/impl/GC.Impl.FFGen.fst \
  mark-and-sweep/impl/GC.Impl.FFMinorGen.fst \
  generational/impl/GC.Gen.Impl.Extract.fst \
  mark-and-sweep/spec/GC.Spec.Top.PromoteRepOk.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodePagesDup.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodePagesOwn.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodePagesMark.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodePagesWrite.fst \
  mark-and-sweep/impl/GC.Impl.Pages.TopMark.fst \
  mark-and-sweep/impl/GC.Impl.Pages.TopRt.fst \
  mark-and-sweep/impl/GC.Impl.Pages.TopRtExample.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodeEnd.fst \
  mark-and-sweep/impl/GC.Impl.CodeEnd.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodeExample.fst \
  mark-and-sweep/impl/GC.Impl.CodeExample.fst \
  mark-and-sweep/impl/GC.Impl.FFRt.fst \
  mark-and-sweep/spec/GC.Spec.Top.FFRtExample.fst \
  mark-and-sweep/impl/GC.Impl.FFRtExample.fst \
  generational/impl/GC.Gen.Impl.Extract.fst \
  mark-and-sweep/spec/GC.Spec.Top.CodePagesExample.fst \
  mark-and-sweep/spec/GC.Spec.WriteTableExample.fst \
  mark-and-sweep/impl/GC.Impl.CodePagesExample.fst \
  mark-and-sweep/spec/GC.Spec.Pages.Promote.FollowWitness.fst \
  mark-and-sweep/impl/GC.Impl.Pages.fst \
  generational/impl/GC.Gen.Impl.fsti \
  generational/impl/GC.Gen.Impl.fst \
  generational/impl/GC.Gen.Impl.Barrier.fsti \
  generational/impl/GC.Gen.Impl.Barrier.fst

# All sources (for pattern rules and clean targets)
COMMON_SRC = $(wildcard common/spec/*.fst common/spec/*.fsti \
                        common/lib/*.fst common/impl/*.fst common/impl/*.fsti)
MS_SRC     = $(wildcard mark-and-sweep/spec/*.fst mark-and-sweep/spec/*.fsti \
                        mark-and-sweep/impl/*.fst mark-and-sweep/impl/*.fsti)
GEN_SRC    = $(wildcard generational/spec/*.fst generational/spec/*.fsti \
                        generational/impl/*.fst generational/impl/*.fsti)
SPOT_SRC   = $(wildcard spot/*.fst spot/*.fsti)
ALL_SRC    = $(COMMON_SRC) $(MS_SRC) $(GEN_SRC) $(SPOT_SRC)

MS_IMPL_SRC  = $(wildcard mark-and-sweep/impl/*.fst mark-and-sweep/impl/*.fsti)
GEN_IMPL_SRC = $(wildcard generational/impl/*.fst generational/impl/*.fsti)

# --- Auto-generated dependency graph ----------------------------------------

.depend: Makefile $(ROOT_MODULES) $(ALL_SRC)
	@echo "Scanning dependencies from roots: $(ROOT_MODULES)"
	$(FSTAR) --dep full $(ROOT_MODULES) --output_deps_to $@.raw
	@awk -v cwd="$$(pwd)/" ' \
	  { gsub(cwd, "") } \
	  /^[^ \t].*:/ { if (n) flush(); \
	    keep = (/\.checked:/) ? 1 : 0; n = 0 } \
	  /^[A-Z_]+=/ { if (n) flush(); keep = 1; n = 0 } \
	  keep { line = $$0; sub(/^[ \t]+/, "", line); sub(/[ \t]*\\?[ \t]*$$/, "", line); \
	    if (line == "") next; \
	    if (line !~ /:/ && line !~ /^(_cache|common|mark-and-sweep|generational|spot)\// && line !~ /^[A-Z_]+=/) next; \
	    buf[n++] = $$0 } \
	  END { if (n) flush() } \
	  function flush() { if (!n) return; \
	    sub(/[ \t]*\\[ \t]*$$/, "", buf[n-1]); \
	    for (i=0;i<n;i++) print buf[i]; print ""; n=0 }' $@.raw > $@
	@rm -f $@.raw

# --- Default goal (before -include .depend) ---------------------------------

.PHONY: all verify common mark-and-sweep generational extract clean orphans

all: verify

# --- Find orphaned files (not reachable from roots) -------------------------

orphans: .depend
	@echo "=== Orphaned files (not reachable from ROOT_MODULES) ==="
	@echo "Root modules:"
	@for f in $(ROOT_MODULES); do echo "  $$f"; done
	@echo ""
	@echo "Checking for orphans..."
	@find common mark-and-sweep generational spot -name '*.fst' -o -name '*.fsti' | grep -v archive | sort > /tmp/all_files.txt
	@awk '/^_cache\/.*\.checked:/ { getline; gsub(/^[ \t]+|[ \t]*\\?[ \t]*$$/, ""); print }' .depend | sort -u > /tmp/reachable.txt
	@comm -23 /tmp/all_files.txt /tmp/reachable.txt > /tmp/orphans.txt
	@if [ -s /tmp/orphans.txt ]; then \
	  cat /tmp/orphans.txt | while read f; do echo "  $$f"; done; \
	  count=$$(cat /tmp/orphans.txt | wc -l); \
	  echo ""; \
	  echo "Total: $$count orphaned files"; \
	else \
	  echo "  (none - all files are reachable)"; \
	fi
	@rm -f /tmp/all_files.txt /tmp/reachable.txt /tmp/orphans.txt

-include .depend

# --- Verification targets ---------------------------------------------------

# Sources live in several directories but all `.checked` files land in one
# shared cache, so targets are derived from the module file name alone.
checked = $(addprefix $(CACHE_DIR)/,$(addsuffix .checked,$(notdir $(1))))

COMMON_CHECKED = $(call checked,$(COMMON_SRC))
MS_CHECKED     = $(call checked,$(MS_SRC))
GEN_CHECKED    = $(call checked,$(GEN_SRC))
SPOT_CHECKED   = $(call checked,$(SPOT_SRC))

MS_IMPL_CHECKED  = $(call checked,$(MS_IMPL_SRC))
GEN_IMPL_CHECKED = $(call checked,$(GEN_IMPL_SRC))

# Bind every cache target to its source file.  .depend only covers modules
# reachable from ROOT_MODULES; this makes orphan modules buildable too, and
# guarantees `$<` is always the source (.depend lists it first as well).
define bind_source
$(CACHE_DIR)/$(notdir $(1)).checked: $(1)
endef
$(foreach s,$(ALL_SRC),$(eval $(call bind_source,$(s))))

verify: $(ALL_CHECKED_FILES)
	@echo "=== all modules verified ==="

common: $(COMMON_CHECKED)
	@echo "=== common modules verified ==="

mark-and-sweep: $(COMMON_CHECKED) $(MS_CHECKED)
	@echo "=== mark-and-sweep modules verified ==="

generational: $(COMMON_CHECKED) $(MS_CHECKED) $(GEN_CHECKED) $(SPOT_CHECKED)
	@echo "=== generational modules verified ==="

# --- Verification rule ------------------------------------------------------
#
# One rule for every module; the prerequisites (and hence `$<`, the source
# file) come from .depend.  Per-module SMT tuning is applied through the
# target-specific variable EXTRA_FLAGS.
#
# `private` is essential: without it GNU make propagates a target-specific
# variable to every prerequisite, so one module's tuning would leak into its
# whole dependency cone.

$(CACHE_DIR)/%.checked:
	@mkdir -p $(CACHE_DIR)
	$(FSTAR) $(EXTRA_FLAGS) $<

# --- Per-module SMT tuning --------------------------------------------------
#
# rlimits live in the *source*, never here.
#
# This block used to carry five blanket `--z3rlimit` overrides (GC.Lib.Header
# 20, GC.Impl.Allocator 100, GC.Impl.MarkBounded 300, GC.Gen.Impl 200, and 160
# across generational/impl).  Every one of them was measured to be dead:
#
#   * GC.Impl.MarkBounded.fst and GC.Impl.Allocator.fst both open with a
#     file-level `#set-options "--z3rlimit ..."` (25 and 12 respectively), which
#     supersedes the command line for everything after it.  Both verify
#     unchanged with `--z3rlimit 1` passed here -- 411.9s vs 412.1s/414.3s, and
#     74.9s vs 75.1s -- so the 300 and the 100 were pure decoration.
#
#   * GC.Lib.Header, GC.Gen.Impl, GC.Gen.Impl.{MinorHeap,Promote,UpdatePtrs,
#     Cheney} have no file-level setting, but every goal in them fits in F*'s
#     default rlimit of 5; dropping the override changed no verification time
#     by more than noise (e.g. MinorHeap 802.6s -> 803.1s, Cheney 239.6s ->
#     230.3s).
#
# A blanket set here is invisible from the source and hides which step is
# actually hard: a local `#push-options "--z3rlimit 50"` inside a file-wide 300
# reads like a raise but is really a *cut*.  Anything that genuinely needs more
# than the default should say so at the definition that needs it, where a
# reader will see it.
#
# What remains below are not rlimits: they are the Z3 4.15.3 workarounds
# (eager-instantiation threshold, fresh-solver, query_stats), which have no
# in-source equivalent.

# mark-and-sweep/impl overrides
MS_MARKB_CHECKED  = $(CACHE_DIR)/GC.Impl.MarkBounded.fst.checked
# generational/spec overrides: --query_stats prevents Z3 context accumulation
GEN_QSTATS_CHECKED = $(CACHE_DIR)/GC.Gen.Promote.fst.checked \
                     $(CACHE_DIR)/GC.Gen.WriteBodyLemmas.fst.checked
# generational/impl root
GEN_ROOT_CHECKED  = $(CACHE_DIR)/GC.Gen.Impl.fst.checked

# Modules that hang at Z3 4.15.3's default eager-instantiation threshold.
#
# This is an opt-in, not a default: at the raised threshold *other* modules
# (GC.Spec.DFS, GC.Spec.Heap) diverge instead.  Every entry below was measured
# to hang -- in a way `--z3rlimit` cannot bound, because the search never
# charges the rlimit -- without it, and to complete quickly with it.  E.g.
# GC.Gen.CheneyPreservation.Forwarding: >90 min -> 3m13s.
EAGER_QI_CHECKED = \
  $(CACHE_DIR)/GC.Spec.Allocator.fst.checked \
  $(CACHE_DIR)/GC.Spec.Allocator.Lemmas.Part2.fst.checked \
  $(CACHE_DIR)/GC.Impl.Allocator.fst.checked \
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

$(EAGER_QI_CHECKED):   private EXTRA_FLAGS = $(EAGER_QI)
$(MS_MARKB_CHECKED):   private EXTRA_FLAGS = --z3refresh
$(GEN_QSTATS_CHECKED): private EXTRA_FLAGS = --query_stats $(EAGER_QI)
$(GEN_ROOT_CHECKED):   private EXTRA_FLAGS = --z3refresh

# mark-and-sweep/impl — z3refresh by default
$(filter-out $(MS_MARKB_CHECKED) $(EAGER_QI_CHECKED),$(MS_IMPL_CHECKED)): \
  private EXTRA_FLAGS = --z3refresh

# generational/impl takes no extra flags beyond the two rules above.

# --- Extraction --------------------------------------------------------------
#
# One collector is extracted: the generational one, into generational/snapshot.
# Its major collections run the mark-and-sweep code verbatim, so every C
# function the mark-and-sweep directory could emit is already in that snapshot;
# a second bundle would only be a second thing to keep in sync.

$(OUTPUT_DIR):
	@mkdir -p $@

.PHONY: extract

extract: generational
	+$(MAKE) -C generational extract FSTAR_HOME=$(FSTAR_HOME) KRML_HOME=$(KRML_HOME)

# --- Dependence graph / unused-definition report -----------------------------
#
# `fstar-depgraph` (tools/depgraph) reads the .checked files in $(CACHE_DIR)
# directly -- no re-verification -- and emits an offline HTML dependence viewer
# plus a report of definitions that are unreachable from the roots.
#
# Roots are the two things we actually want to keep: the **interface** of the
# single extraction bundle, and the **top-level correctness theorems**.  Anything not
# reachable from those is dead weight.  SPOT scenario modules are added as roots
# too (DEPGRAPH_SPOT_ROOTS) because they are part of the repo's build; drop them
# from the root set to see what only SPOT keeps alive.
#
# NOTE on OCAMLPATH: the tool links against the *in-tree* fstar.compiler findlib
# library and unmarshals .checked files, so the library must be the same F*
# build that produced them (cache version + OCaml ABI).  $(FSTAR_HOME) is a
# binary nightly whose .cmi files are compiled against a different OCaml 5.3.0
# build than a typical local opam switch, so linking against it usually fails
# with "inconsistent assumptions over interface Stdlib".  In that case build F*
# from source at the *same commit* as $(FSTAR_HOME) and point DEPGRAPH_OCAMLPATH
# at its out/lib:
#
#   git -C <fstar-checkout> worktree add /tmp/fstar-src $$($(FSTAR_EXE) --version | sed -n 's/^commit=//p')
#   make -C /tmp/fstar-src stage2 -j FSTAR_USE_KRML_EXE=1 KRML_EXE=$$(command -v krml)
#   make depgraph DEPGRAPH_OCAMLPATH=/tmp/fstar-src/stage2/out/lib
#
# `make depgraph-check` verifies the cache version matches before running.

DEPGRAPH_DIR       = tools/depgraph
DEPGRAPH_EXE       = $(DEPGRAPH_DIR)/_build/default/src/fstar_depgraph.exe
DEPGRAPH_OUT      ?= _depgraph
DEPGRAPH_OCAMLPATH ?= $(FSTAR_HOME)/lib

# The interface: the API surface of the one extraction bundle, i.e. exactly the
# modules named on the left of `-bundle ...=` in generational/Makefile.  Modules
# they call (GC.Impl.Heap, GC.Impl.Object, GC.Impl.Stack, GC.Impl.Fields,
# GC.Impl.FusedSweepCoalesce, ...) are reached transitively
# and must NOT be listed here -- listing a module as a root asserts that we want
# to keep it even if nothing calls it, which is how dead code survived before.
DEPGRAPH_IFACE_ROOTS = \
  GC.Impl GC.Impl.Allocator GC.Impl.MarkBounded \
  GC.Gen.Impl GC.Gen.Impl.Barrier GC.Gen.Impl.Cheney GC.Gen.Impl.MinorHeap GC.Gen.Impl.UpdatePtrs \
  GC.Gen.Impl.Promote

# The top-level theorems.  These are results, so nothing refers to them; they
# have to be named explicitly or the whole proof development looks dead.
DEPGRAPH_THEOREM_ROOTS = \
  GC.Spec.Correctness GC.Spec.MarkBoundedCorrectness GC.Gen.CheneyCorrectness \
  GC.Impl.MarkBoundedRootLemmas GC.Spec.FusedSweep.Facts \
  GC.Gen.SweepPhase GC.Gen.SweepPhase.Minor GC.Gen.SweepPhase.Safety GC.Spec.SweepPhase.Intrinsic.End \
  GC.Impl.Correct GC.Gen.Run.Simulation GC.Gen.Run.Simulation.Enabled GC.Gen.Run.Simulation.Frame GC.Gen.Run.Simulation.Collector GC.Gen.Run.Simulation.Minor GC.Gen.Run.Hoisted GC.Gen.Run.Observation GC.Gen.Run.FloatingGarbage GC.Gen.Run.Snapshot GC.Gen.Cheney.Soundness

DEPGRAPH_SPOT_ROOTS = $(sort $(basename $(notdir $(wildcard spot/GC.SPOT.*.fst))))

DEPGRAPH_ROOTS ?= $(DEPGRAPH_IFACE_ROOTS) $(DEPGRAPH_THEOREM_ROOTS) $(DEPGRAPH_SPOT_ROOTS)

.PHONY: depgraph depgraph-build depgraph-check depgraph-inventory \
        depgraph-prune depgraph-clean

depgraph-build:
	@command -v dune >/dev/null || { echo "ERROR: dune not found; depgraph needs OCaml + dune."; exit 1; }
	cd $(DEPGRAPH_DIR) && OCAMLPATH=$(abspath $(DEPGRAPH_OCAMLPATH)) dune build 2>&1 | \
	  sed -e 's/^/  /' ; \
	  test -x $(abspath $(DEPGRAPH_EXE))

depgraph-check:
	@want=$$($(FSTAR_EXE) --print_cache_version | grep -oE '[0-9]+$$'); \
	echo "$(FSTAR_HOME) produces cache version $$want"; \
	echo "checked files in $(CACHE_DIR): $$(ls $(CACHE_DIR)/*.checked 2>/dev/null | wc -l)"

depgraph: depgraph-build
	$(DEPGRAPH_EXE) \
	  $(foreach r,$(DEPGRAPH_ROOTS),--root $(r)) \
	  --include $(CACHE_DIR) \
	  --source common --source mark-and-sweep --source generational --source spot \
	  --out $(DEPGRAPH_OUT)
	@echo ""
	@echo "Viewer:  $(DEPGRAPH_OUT)/index.html   (open directly, no web server needed)"
	@echo "Report:  $(DEPGRAPH_OUT)/unused-report.txt"

# Regenerate docs/dead-code-inventory.md from the last `make depgraph` run.
DEPGRAPH_INVENTORY ?= docs/dead-code-inventory.md

depgraph-inventory:
	@test -f $(DEPGRAPH_OUT)/unused-report.txt || { echo "ERROR: run 'make depgraph' first."; exit 1; }
	python3 $(DEPGRAPH_DIR)/unused_inventory.py $(DEPGRAPH_OUT) $(DEPGRAPH_INVENTORY)

# Delete every definition the last `make depgraph` run reported unreachable.
# `DEPGRAPH_PRUNE_FLAGS=--dry-run` reports without touching anything.
depgraph-prune:
	@test -f $(DEPGRAPH_OUT)/unused-report.txt || { echo "ERROR: run 'make depgraph' first."; exit 1; }
	python3 $(DEPGRAPH_DIR)/prune.py $(DEPGRAPH_OUT) . $(DEPGRAPH_PRUNE_FLAGS)
	@echo ""
	@echo "Now re-verify:  make -k -j24 && make -C spot -j24 && make extract"

depgraph-clean:
	rm -rf $(DEPGRAPH_OUT) $(DEPGRAPH_DIR)/_build# --- Clean ------------------------------------------------------------------

clean:
	rm -f .depend .depend.raw
	rm -rf $(OUTPUT_DIR) $(CACHE_DIR)
	find common mark-and-sweep generational spot -name '*.checked' -delete 2>/dev/null || true
	rm -rf mark-and-sweep/_output
	rm -rf generational/_output generational/_extract
