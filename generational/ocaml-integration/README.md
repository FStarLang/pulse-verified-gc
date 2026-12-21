# Verified Generational GC — OCaml 4.14 Integration

Drop-in replacement for OCaml 4.14's garbage collector using a **verified
generational GC** (Cheney minor + mark-and-sweep major) extracted from F*/Pulse
to C via KaRaMeL.

## Architecture

```
OCaml 4.14 runtime (patched: memory.h, interp.c, minor_gc.c, ...)
    ↓ inline minor bump allocation; verified_allocate_minor() slow path
alloc_gen.c (bridge: root scanning, minor/major collection, heap init)
    ↓ minor_alloc(), allocate(), minor_collect(), start_cycle(), major_slice(), full_gc()
GC_Gen_Impl.c (KaRaMeL-extracted verified code)
```

### Three layers

1. **GC_Gen_Impl.c** — KaRaMeL-extracted verified code.  Contains both the
   generational (minor bump + Cheney BFS promotion) and mark-and-sweep (major)
   collectors.  Zero hand-written logic — all code extracted from verified
   F*/Pulse source.

2. **alloc_gen.c** — C bridge layer.  Provides the shared minor
   bump pointer used by the inline `Alloc_small` fast path,
   `verified_allocate_minor()` for the small-allocation slow path, and
   `verified_allocate()` for shared/major allocation.  Handles:
   - NULL-base trick for major heap (offsets = absolute addresses)
   - Root scanning via `caml_do_roots`
   - Minor→major address translation for roots
   - Inter-generational pointer handling via OCaml's `caml_ref_table`
   - Gray stack management for major GC

3. **runtime_gen.patch** — OCaml runtime modifications (~250 lines).  Patches
   `memory.h` (inline minor allocation plus slow-path `verified_allocate_minor`),
   `memory.c` (caml_alloc_shr; caml_modify and caml_initialize call the
   verified write barrier), `array.c` (caml_array_fill, likewise),
   `interp.c` (Setup_for_gc), `minor_gc.c` (disable native GC).

## Quick start

```bash
# 1. Set up (clone OCaml, apply patches, build runtimes)
make setup

# 2. Run smoke tests
make test

# 3. Run benchmarks (requires hyperfine)
make benchmark
```

## Trust boundary

| Component | Lines | Why trusted |
|-----------|-------|-------------|
| `alloc_gen.c` | ~1600 | Bridge: root scanning, address translation, heap init (including the persistent mark stack), the major mode, its trigger and pacing, the barrier's slot classification |
| NULL-base patches | ~20 | 6 patches to GC_Gen_Impl.c for absolute addressing |
| `runtime_gen.patch` | ~1000 | OCaml runtime modifications (allocation, collection entry points, the write barrier's calls) |
| `krmlinit.c` | ~25 | Derived constant initialization |
| `compat.c` | ~5 | Missing `FStar_UInt64_ne` shim |
| `caml_ref_table` completeness | — | Same trust as stock OCaml |

Everything else is KaRaMeL-extracted from verified F*/Pulse code with zero admits.

## Configuration

Set `MIN_EXPANSION_WORDSIZE` environment variable to control major heap size
(in words).  Default: 32M words (256MB).

Minor heap size is set at runtime with `MINOR_HEAP_WORDS`.  The default is
256K words (2MB), matching OCaml's default, with a floor large enough for
`Max_young_wosize`.  `Gc.set` cannot change it: a new `minor_heap_size` is
ignored, and `Gc.get` keeps reporting the size in use.

## Stock collector entry points

Once the verified collector owns the heap, the stock collector must never
run.  In the verified build each stock entry point calls `caml_fatal_error`
naming itself ("verified GC: stock *f* must not run under the verified
collector"), so a path that still reaches one fails at that call rather than
corrupting the heap and failing somewhere unrelated later: `caml_darken`,
automatic compaction (`caml_compact_heap_maybe`) and `caml_shrink_heap`, the stock free list (`caml_fl_allocate`,
`caml_fl_merge_block`, `caml_fl_add_blocks`), heap expansion
(`caml_add_to_heap`, `expand_heap`), `caml_gc_dispatch`, the stock minor
collector (`caml_oldify_one`, `caml_oldify_mopup`) and, after startup,
`caml_set_minor_heap_size`.

The runtime paths that used to reach them now use the verified collector:

| Path | Now |
|---|---|
| Bytecode startup ("ensure that the globals are in the major heap") | The verified minor collection, when the globals are young (`tests/tiny_globals.ml`) |
| `Gc.major`, `Gc.full_major`, `Gc.compact` | One whole verified collection (`verified_do_full_gc`: the nursery emptied, a full collection and, incremental, its whole sweep); the verified heap is non-moving, so nothing is compacted (`tests/gc_explicit.ml`, `tests/explicit_major.ml`) |
| `Gc.set` with a new allocation policy (stock `caml_finish_major_cycle`, `caml_compact_heap`) | The same whole verified collection; the policy is not honoured and nothing is compacted |
| `Gc.major_slice` (stock `caml_major_collection_slice`) | Incremental and mid-sweep, a verified sweep slice; otherwise nothing |
| `caml_shutdown` (`OCAMLRUNPARAM=c`) | Nothing: the stock major cycle and sweep are skipped |
| `Gc.set` with a new `minor_heap_size` | Ignored |
| Memprof's minor-heap refill | The verified minor collection |

Finalisers (`Gc.finalise`, custom-block finalisers), weak references and
ephemerons are not implemented by the verified collector yet.  Creating a
weak array or ephemeron, or registering a `Gc.finalise` finaliser, therefore
fails early with `caml_fatal_error` ("Weak arrays and ephemerons are not
supported by the verified GC", "Gc.finalise is not supported by the verified
GC"; issues #42 and #43, `tests/unsupported_features.ml`) instead of leaving
weak keys dangling or letting the finaliser table grow forever.  Custom-block
finalisers still silently do not run.  The testsuite tests that exercise
these features are listed in `ci/expected-failures.txt`.  `Obj.truncate` is
not supported: it raises
`Invalid_argument "Obj.truncate: not supported by the verified GC"` (OCaml 5
removed it; `tests/obj_truncate.ml`).  Skipping the stock major cycle and
sweep at exit is consistent with this.

`VERGC_MAJOR` picks how the major collector runs:

| Variable | Default | Meaning |
|---|---|---|
| `VERGC_MAJOR` | `stw` | `stw`: every major collection marks and sweeps at once (`full_gc`), where 4.14's incremental cycle would have ended (its pacing summed on a model of 4.14's heap size), or when the words promoted since the last one would exceed half the heap. `incremental`: 4.14's rhythm -- after each minor collection, at Idle `start_cycle` (cycles run back to back, as in 4.14), otherwise one `major_slice` that marks or sweeps, its budget paced as 4.14's `caml_major_collection_slice`. Any other value warns once and means `stw`. `VERGC_SWEEP` is an alias. |
| `VERGC_MARK_STACK` | `max(heap bytes / 64, 4096)` | Capacity of the persistent mark stack, in entries (testing: a small stack makes root darkening and marking overflow, so the mark slices rescan). |
| `VERGC_SLICE_MIN_WORDS` | 1 | incremental: the smallest slice that has work to do, in words; a slice with none is skipped, as in 4.14 (`VERGC_SWEEP_MIN_WORDS` is an alias) |
| `VERGC_SLICE_WORDS` | 0 | incremental, testing: a fixed budget for every automatic slice instead of the paced one (0: paced) |
| `VERGC_MAJOR_STATS` | unset | `1`: print the major collector's counters and pause times to stderr at exit (`VERGC_SWEEP_STATS` is an alias) |

The pacing, in both modes, also reads `space_overhead` (`o`), `window_size`
(`w`, incremental), `major_heap_increment` (`i`) and the initial heap size
(`h`), set by `Gc.set` or `OCAMLRUNPARAM` as usual: the last two drive the
model of the size 4.14's heap would have, on which the pacing is computed,
since our heap's own size is fixed (`MIN_EXPANSION_WORDSIZE`).  A cycle in progress is finished at
once only for a full collection, a failed major allocation (finish and
retry, then a full collection and retry), or a minor collection that might
not find room to promote into.  `Gc.full_major`, `Gc.major` and `Gc.compact`
run a whole verified cycle, and `Gc.major_slice` starts a cycle when idle or
runs a slice (see "Stock collector entry points" above). See
`verified_gc/OCAML_INTEGRATION.md`, "The Major Mode", for the pacing (when
cycles start and how much work each slice does), the differences from 4.14
that remain, and how the bridge meets the trusted obligations listed in
`GC.Gen.Impl`.

## Tests

`make test` runs two groups, in this order:

1. **Correctness tests** (`make -C tests correctness`) — assertion-driven
   programs that check specific properties of the collector and exit non-zero
   on failure. `explicit_major` (the `Gc` calls drive the verified collector),
   `incremental_sweep` (allocation, minor collections, mutation, large
   blocks, explicit collections, shrinking blocks and `Marshal`, and a stress mix,
   all mid-sweep), `incremental_mark` (heavy mutation while marking: paths
   cut and restored, black and white objects overwritten, young into old, a
   large array rewritten mid-scan, `Lazy`, `Hashtbl`), `mark_scanned_writes`
   (the first fields of a large array rewritten over and over while it is
   being marked; it also checks that marking still ends in slices, which it
   did not when the barrier restarted the scan of a partly scanned object)
   and `write_barrier` are compared with stock OCaml's output byte for byte
   by `tests/run_differential.sh`, under three pacings when
   `VERGC_MAJOR=incremental`.
2. **Smoke tests** — the eight Computer Language Benchmarks Game programs, run
   once each to confirm the collector survives realistic workloads.

### `tests/infix_closures.ml` — interior (infix) pointers

Mutually recursive OCaml functions compile to a *single* heap block. The first
function is that block (`Closure_tag = 247`); every later one is addressed by a
pointer into the **middle** of the block, just past an extra header tagged
`Infix_tag = 249` whose size field records the distance in words back to the
start. So an ordinary OCaml program stores, in an ordinary heap field, a
pointer that is not the address of any allocated block. The collector has to
recognise it and mark the *enclosing* block.

The test makes 2128 assertions in ten groups. Groups 1-7 are about the major
heap; groups 8-10 are about the nursery, where interior pointers are hardest,
because Cheney copying has to forward the *enclosing* block and then re-apply
the offset (`caml_oldify_one`'s `offset = Infix_offset_hd(hd); ...; *p +=
offset`).

| # | What it checks |
|---|---|
| 1 | Three mutually recursive functions really do share one block, with `Infix_tag` on the 2nd and 3rd |
| 2 | Every clause of `GC.Spec.Object.infix_addr_conds` holds numerically on the live heap: `wosize >= 2`, `parent == h - wosize*8`, both addresses word-aligned, parent is `Closure_tag`, and the infix header lies strictly inside the parent's body |
| 3 | A heap field genuinely stores an interior pointer |
| 4 | The interior pointer survives promotion into the major heap; the parent offset is invariant across the move |
| 5 | A block reachable from the roots **only** through an interior pointer survives mark & sweep, along with the array captured in its environment |
| 6 | 400 groups, half dropped, all survivors held only by interior pointers — real sweep pressure |
| 7 | The post-collection heap has the same shape: identical tags, sizes, addresses, `Obj.reachable_words` counts and physical identities |
| 8 | A **major -> minor** interior pointer, reaching a group that lives in the nursery and is anchored *only* by that pointer. The edge arrives through the remembered set (`caml_modify` records the raw interior word, which is why the forwarding map is keyed on it). After one minor collection the target has moved — so it really was young — the field is still `Infix_tag`, the offset is unchanged, and all three closures still compute |
| 9 | A **minor -> minor** interior pointer: referrer and group both young, so the edge is found by Cheney scanning and both are promoted in one pass. Here the parent is observable, so `interior - parent == wosize*8` is checked as an address difference before *and* after, and sharing between two referrers is preserved |
| 10 | 200 nursery groups anchored from a major-heap array by interior pointers only, with 200 more dropped: every one is shown to have been promoted, with its offset, reachable-word count and computed values intact |
| 11 | An interior pointer held in a **root** rather than a heap field: a local variable is the only reference to the block. Taken through promotion (offset, reachable-word count and every computed value preserved) and then through mark & sweep (address stable, since the major collector does not move) |
| 12 | 24 interior-pointer roots live **simultaneously**, one per frame of a recursion, with the collections forced at the innermost frame and every frame's value re-checked on the way back out |

Collections are forced the way a real program forces them, by allocating;
`Gc.quick_stat` confirms they happened. (`Gc.full_major`, `Gc.major` and
`Gc.compact` also run the verified collector, as one full collection; see
`tests/gc_explicit.ml` and `tests/explicit_major.ml`.) `MIN_EXPANSION_WORDSIZE` is set small so that major
collections occur quickly.

The same binary is also run under stock OCaml as a differential check; both
runtimes must reach the same verdict. Compaction is disabled at startup
(`max_overhead = 1000000`) so that the address-stability assertions are
meaningful under stock OCaml too — the verified major collector is non-moving.

**Scope.** The heaps this test builds are now inside the *generational*
collector's invariant, in both generations. Interior pointers in major fields
are admitted by `GC.Gen.HeapInvariant.major_heap_shape` (`well_formed_heap` is
stated on `resolve_object dst g`, not on the raw word), and interior pointers
into the nursery are admitted by `minor_heap_shape` / `collection_heap_shape`,
whose two restrictions forbidding them were removed once Cheney forwarding was
proved to preserve interiority. The corresponding audits are
`spot/GC.SPOT.InfixMajor` (a concrete major heap with an interior pointer that
satisfies the whole precondition, is collected by the real `full_gc`, and comes
back satisfying it again) and `spot/GC.SPOT.MinorInfix` (the nursery analogue).
See `docs/minor-infix-support-plan.md`.

Groups 8 through 12 concern interior pointers held directly in a *root*, which
the specification now covers in both generations.
`GC.Impl.MarkBoundedPrecondition.root_valid_for_darkening` asks a root to *name*
a non-blue object --- `SpecObject.resolve_object`, the identity on ordinary
pointers --- so the mark-and-sweep collector is specified for interior roots,
and `GC.Gen.Impl.roots_match_stack` correspondingly says the mark stack holds
the roots' *resolutions*.

`MinorCollectForwarding.Helpers.roots_valid_for_minor_collection` asks only that
a nursery root's *resolution* be in `minor_objects`, so an interior root
pointing into the nursery is inside the specification too.  Root rewriting keeps
the offset the mutator sees, so a rewritten interior nursery root is an interior
pointer into the major heap; `GC.Gen.MinorCollectForwarding.Helpers.resolve_roots`
maps the rewritten root array through `resolve_field` once, and the
post-collection reachability statement and `gen_gc_roots_post` are both phrased
over that resolved sequence.  `GC.Gen.Impl.gen_gc_named_root_in_stack` reads the
ordinary case back out: a root that resolves to itself is on the mark stack
literally.  See Phase H of `docs/minor-infix-support-plan.md`.

The same predicate's *major* branch is resolved as well: a non-nursery root need
only name (resolve to) a non-blue major object, through a well-formed interior
pointer if it is one.  That is the root a promoted `let rec f .. and g ..` leaves
on the stack at the next minor collection, and `scan_minor_root` passes it
through unchanged.  A debug build (`-DDEBUG`, e.g. `libcamlrund`) audits this
after every root scan (`debug_check_major_roots` in `verified_gc/alloc_gen.c`).

**The test is sensitive.** Rebuilding the runtime with the pre-fix
`check_and_darken_bounded` — the version that darkened the raw field value
instead of resolving `infix_tag` targets to `v - wosize*8` — makes group 5 fail
immediately (the infix header is overwritten with a colour, `Obj.tag` reads 0
instead of 249) and then segfaults.
