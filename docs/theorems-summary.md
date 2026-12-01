# Plug-and-play GC: theorems and invariants (talk summary)

Every item below gives its name and module, a semi-formal statement, one
sentence in plain English, and its hypotheses.  The statements follow the F*
definitions in `mark-and-sweep/spec/GC.Spec.Top.*` and
`mark-and-sweep/impl/GC.Impl.*`.  The names are the F* names, unchanged.

**Notation.**
- `∀ ∃ ⇒ ⇔ ∧ ∨ ¬` are the usual connectives.
- `x.f` is a record field.
- `L.memP v l` is list membership, written `v ∈ l`.
- Sets are predicates `nat → prop`, as in the F*.  The notation `union s a`
  is the F* `union`, the predicate `λo. s o ∨ a o`.
- `cnt p n` is the F* count of `o < n` with `p o` (`StwBuild.cnt`).
- Where a statement leaves out or summarises a part of the F*, it is marked
  **(simplified)**.
- A statement with no mark lists every conjunct of the definition.

**Lifting through the representation** (`GC.Spec.Top.Rep`).  Contracts are
stated on model heaps and lifted to a collector's own heap `h : t`:

```
lifted r pre h h' post  ≜  ∀m. r.repr m h ∧ pre m ⇒ ∃m'. r.repr m' h' ∧ post m m'
forall_repr r h f       ≜  ∀m. r.repr m h ⇒ f m
forall_repr2 r h h' f   ≜  ∀m m'. r.repr m h ∧ r.repr m' h' ⇒ f m m'
some_repr r h pre       ≜  ∃m. r.repr m h ∧ pre m
```

---

## 1. The model

### 1.1 Model heaps and the world — `GC.Spec.Top.Heap`

```
mheap  = { size : nat; hd : nat → option header; body : nat → value }
header = { wz : nat; tag : tag_t; col : colour }      colour = White | Grey | Black | Blue
value  = VInt int | VPtr ptr                          ptr    = Major nat | Young nat
world  = { maj : mheap; yng : mheap; roots : list value; rem : list slot }   slot = nat × nat
```

- `is_block h o ≜ o < h.size ∧ Some? (h.hd o)`.
- `field h o i ≜ h.body (o+1+i)`.
- `covers h o w ≜ is_block h o ∧ o ≤ w ≤ o + wz_of h o`.
- `well_formed h ≜ tiled h ∧ ∀o. is_block h o ⇒ tag_of h o ≠ infix_tag`.
  `tiled` means the blocks tile `[0, size)` without overlap.
- `resolve h a`:
  - `Some a` when `a` is a block;
  - `Some (a−k)` when `body a` reads as an infix header at offset `k`, with
    `2 ≤ k < wz_of h (a−k)` and `a−k` a closure;
  - `None` otherwise.
- `reachable w o`: a path from `outside_ref w`, through `major_edge`.
  `outside_ref` is a root, or a field of any young block.
- `yreachable w y`: a path from a young root, or from a field of a reachable
  major block, then through `young_edge`.
- `minor_live w y`: a path from a young root, or from a remembered slot
  `(o,i) ∈ w.rem`, then through `young_edge`.

All three reachability predicates are inductive path types (`reach`,
`yreach`, `mlive`) wrapped in `∃`.

### 1.2 Components and configurations — `GC.Spec.Top.Run`

```
comps  = { t; yt; r : rep t yt; k : sweep_kind; a : allocator t k; s : sweep t k a;
           m : mark t yt; n : minor t yt k a; b : barrier t; fits : capacity t k a.state }
config c = { w : cworld c.t c.yt;          (* cmaj, cyng, croots, crem: the collector's own heaps *)
             ph : phase;  ast : c.a.state;
             hs; snap : nat → prop; allocd : nat → prop;   (* ghost: heap, snapshot, allocated at cycle start *)
             stopped : bool;  ms : c.m.mstate }
phase  = Idle | Marking | Sweeping progress
```

- `views x w ≜ cviews c.r x.w w`.  Here `w` is a model world that
  represents the configuration: `repr`, `yrepr`, the same roots and the same
  remembered set.
- `vw x` (also written `wv x`) is one such world, and `mj x ≜ (vw x).maj`.
  By `faithful`, all such worlds agree (`repr_agree`).

### 1.3 Events — `GC.Spec.Top.Run.event`

```
EAlloc sz tag vs | EYoungAlloc sz tag vs | EWrite p i v | ERead p i | ERoots roots     (mutator events)
EMinor | EStart | ESlice (mvs : list move) | EHandover | ESweep | EEnd                  (collector events)
```

### 1.4 One step — `GC.Spec.Top.Run.step` **(simplified)**

`step c x e` runs the component of the event.

| Event | Effect |
|---|---|
| `EAlloc` | `c.a.alloc`.  On `Ok o`: the Fill through `c.b.binit`, then push `VPtr (Major o)` onto the roots and add `o` to `allocd`.  On `NoRoom`: `x` unchanged. |
| `EYoungAlloc` | `c.r.yalloc`; push the young root. |
| `EWrite` | Major: `c.b.bwrite (is_marking ph)`.  Young: `c.r.ywrite`. |
| `ERead` | Push the field that is read (`c.r.read` / `c.r.yread`) onto the roots. |
| `ERoots` | Replace the roots. |
| `EMinor` | `c.n.collect`.  On `OutOfRoom`: `stopped := true`.  On `Done h' st' roots' fwd`: the nursery is `yreset`, the remembered set is emptied, and the copies are added to `allocd`. |
| `EStart` | `cmaj := c.m.mstart w`, `ph := Marking`, `snap := reachable (vw x)`, `allocd := ∅`, `ms := mnone`. |
| `ESlice mvs` | `mmoves c.m cmaj ms mvs`. |
| `EHandover` | `c.s.start`; `ph := Sweeping p`. |
| `ESweep` | `c.s.step p`. |
| `EEnd` | `ph := Idle`. |

### 1.5 `enabled` — `GC.Spec.Top.Run`

```
enabled c x e ⇔ x.stopped = false ∧
  match e with
  | EYoungAlloc sz tag vs → Some? (c.r.yalloc x.w.cyng sz tag vs)
  | EStart     → Idle? x.ph
  | ESlice mvs → Marking? x.ph ∧ Cons? mvs ∧ moves_ok (mj x) (c.m.mscan x.ms) mvs
  | EHandover  → Marking? x.ph ∧ mark_done (mj x) ∧ None? (c.m.mscan x.ms)
  | ESweep     → Sweeping? x.ph ∧ c.s.done p = false
  | EEnd       → Sweeping? x.ph ∧ c.s.done p = true
  | _          → True
```

In plain English: an event may run only when its phase is right, the mark's
moves are legal on the model, and no minor collection has failed.

### 1.6 Runs and `run_ok` — `GC.Spec.Top.Run`

```
at c n ny es i  ≜ exec c (init_config c n ny) (take i es)
style_ok sty x e ≜ Sequential? sty ⇒ (is_mutator_event e ⇒ Idle? x.ph)

run_ok c sty n ny es ⇔
  c.r.size_ok n ∧ c.r.ysize_ok ny ∧
  ∀i < |es|. let x = at c n ny es i, e = ev es i in
             enabled c x e ∧ style_ok sty x e ∧ mutator_ok x e
```

A run is a list of events from the empty heap.  Every event in it is
enabled, fits the style (Sequential means no program event during a cycle),
and meets the program's obligations (§2.7).

---

## 2. The contracts

Every contract has the form `∀ inputs. pre ⇒ post`, lifted through
`r.repr`.  Each also has a pointwise form, `*_at`, which a run uses.

### 2.0 The representation and faithfulness — `GC.Spec.Top.Rep`

`rep t yt` is the representation of a collector's heaps:
- `repr : mheap → t → prop`, with `size_ok`, `storable`, `rsize`, `rhd`
  and `read`;
- the nursery counterparts `yrepr`, `ysize_ok`, `ymax`, `ysize`, `yhd`,
  `yread`;
- the program's nursery operations `yinit`, `yalloc`, `ywrite`, `yreset`.

`repr` is a relation, not a function, as in McCreight et al. (PLDI 2007).

**`faithful r ≜ rich r ∧ faithful_major r ∧ faithful_young r`**

```
rich r ⇔ (∃n ≥ 2. r.size_ok n) ∧ (∃n ≥ 2. r.ysize_ok n) ∧ r.ymax ≥ 1 ∧
         (∀n < 2^64. n odd ⇒ r.storable (VInt n)) ∧
         (∀n a. r.size_ok n ∧ a+1 < n ⇒ r.storable (VPtr (Major a))) ∧
         (∀n a. r.ysize_ok n ∧ a+1 < n ⇒ r.storable (VPtr (Young a)))

faithful_major r ⇔
  (∀m h. r.repr m h ⇒ r.size_ok m.size ∧ reads_model (r.rsize h) (r.rhd h) (r.read h) m) ∧
  (∀m. representable r m ⇒ ∃h. r.repr m h)

faithful_young r ⇔ (∀m y. r.yrepr m y ⇒ r.ysize_ok m.size ∧ reads_model … m)
                   ∧ ∀n. yinit_ok ∧ ∀… yalloc_ok ∧ ∀… ywrite_ok ∧ ∀y. yreset_ok r y   (simplified: arguments elided)
```

- `reads_model sz rhd read m` means the concrete heap's size, header reads
  and field reads are the model's.
- `representable r m` means `m` is well formed, has a valid size, has blocks
  with `wz ≥ 1`, has storable fields, and is canonical.
- `yalloc_ok`: a successful `yalloc` is the model's `young_alloc` on free
  words.  `yalloc` returns `None` only if `sz > r.ymax` or no free run
  exists.

In plain English: the representation hides nothing.  The code reads exactly
what the model says; every reasonable model heap is represented; it can
store every word OCaml puts in a field; and the nursery operations are the
model's.

**Consequence: `repr_agree`.**
`faithful_major r ∧ r.repr m1 h ∧ r.repr m2 h ⇒ agree m1 m2`, that is, the
same size, the same headers and the same field words.

### 2.1 Allocator — `GC.Spec.Top.Iface.allocator_ok`

```
allocator_ok r a ⇔ (∀n. init_at r a n) ∧ (∀st h h'. free_hd_at r a st h h') ∧ alloc_ok r a ∧
                   (∀ph h st h'. inv_frame_at r a ph h st h') ∧ (∀h st. inv_start_at a h st) ∧
                   (∀ph h st. free_white_at r a ph h st)
```

**`alloc_at`.**  Let `(h', st', res) = a.alloc ph h st sz tag`.  Then
`lifted r (alloc_pre a ph h st tag) h h' (alloc_post …)` holds, where
`alloc_pre ≜ a.inv ph h st ∧ well_formed m ∧ tag ≠ infix_tag` and:

```
res = NoRoom ⇒ h' = h ∧ st' = st ∧ a.room ph st h sz = false
res = Ok o   ⇒ a.room ph st h sz = true ∧ m'.size = m.size ∧
               m'.hd o = Some {wz = sz; tag; col = colour_at k ph o} ∧
               (∀w. covers m' o w ⇒ free_word a st h m w) ∧
               (∀x. in_use a st' h' m' x ⇔ in_use a st h m x ∨ x = o) ∧
               (∀x. in_use a st h m x ⇒ same_block m m' x) ∧ well_formed m' ∧
               (∀vs h''. |vs| = sz ∧ (scannable tag ⇒ ∀v ∈ vs. sound_value …) ∧
                         r.repr (fill m' o vs) h'' ⇒ a.inv ph h'' st')
```

The colour rule `colour_at k ph o` is:
- `Black` while marking;
- while sweeping, `Black` if `o` is not yet swept, else `White`;
- `White` when idle.

The other parts of `allocator_ok`:

| Part | Content |
|---|---|
| `init_at` | When `r.size_ok n`, the initial heap is represented, has no block in use, is well formed, and satisfies `inv Idle`. |
| `inv_frame_at` | Program writes and mark recolourings (`inv_frame_rel`) keep `a.inv` and every block's `free`. |
| `inv_start_at` | `a.inv Idle ⇒ a.inv Marking`. |
| `free_white_at` | A free block is never dark, and a `Blue` block is free. |
| `free_hd_at` | `free` depends only on the headers. |

**Capacity and non-triviality** (`Iface.capacity`, `Run.nontrivial`):

```
room_complete c ⇔ ∀sty n ny es i. run_ok c sty n ny es ∧ i ≤ |es| ⇒
                    let x = at c n ny es i in
                    ∀sz. c.fits x.ph x.ast x.w.cmaj sz ⇒ c.a.room x.ph x.ast x.w.cmaj sz = true
fits_init r a fits ⇔ ∃n sz. r.size_ok n ∧ fits Idle st h sz   where (h, st) = a.init n
nontrivial c ⇔ fits_init c.r c.a c.fits ∧ room_complete c
```

The capacity condition `fits` is fixed by the specification, per instance:

| Instance | Definition | Module |
|---|---|---|
| Toy | `toy_fits ph st h sz ≜ st.cur < h.size ∧ is_block h st.cur ∧ st.cur + wz_of h st.cur + 1 = h.size ∧ wz_of h st.cur + 1 ≥ sz + 1` (the free tail is large enough) | `Toy` |
| First-fit | `fffits ph s h sz ≜ ffa.inv ph h s ∧ fl_fit (gl h s) sz`, where `fl_fit g sz ≜ ∃x. fl_cell g x ∧ wosize_of_object x g ≥ sz` (a free-list block of at least `sz + 1` words) | `FFFits` |
| Pages | `pfits ph s h sz ≜ pinv ph h s ∧ sz + 1 < 2^54 ∧ ¬ no_fit (gl h s) s.ps (sz + 1)` | `PagesFits` |

For pages, `no_fit … w` holds when there is no room for `w` words:
- a small block (`w ≤ small_max`) has no room when no page is free and no
  page of its class has a free slot;
- a large block has no room when no listed blue block is large enough and
  there is no run of `pages_for w` free pages.

`no_fit` is defined in `GC.Spec.Pages.Theorems`.

Hypotheses: none; these are the contracts themselves.  An instance proves
them as lemmas: `fffits_room`, `pfits_room`, `toy_fits_room`, and the
matching `*_init` lemmas.

In plain English: allocation returns free words with the right header, puts
only that block into use, and fails only when `room` is false; `room` is
true whenever the instance's own capacity condition holds.

### 2.2 Minor collection — `GC.Spec.Top.Iface.minor_ok`

`minor_ok r n ≜ ∀ph st cw. forall_views r cw (minor_m r n ph st cw)`, where:

```
minor_pre a ph st h w ≜ a.inv ph h st ∧ well_formed w.maj ∧ young_ok w.yng ∧
                        rem_covers a ph st h w ∧ young_sound a ph st h w ∧ young_follow_ok w.yng

minor_m: minor_pre ⇒ match n.collect ph st cw with
  | OutOfRoom → oor_justified r a ph st cw w
  | Done hc' st' roots' fwd → ∃h'. r.repr h' hc' ∧ minor_post_done a ph st cw.cmaj w hc' st' roots' fwd h'
```

`minor_post_done` **(simplified: the conjuncts are listed by content)**:
- `h'.size = h.size`;
- `Some? (fwd o) ⇔ is_block y o ∧ minor_live w o`, and `fwd` is injective;
- each copy `c = fwd o`:
  - lies on words that were free;
  - has header `{wz_of y o; tag_of y o; colour_at k ph c}`;
  - has fields `fwd_field y o i y fwd`;
- `in_use` after the collection = `in_use` before, plus the copies;
- every block in use keeps its header;
- every `live_target` block has its young pointers forwarded;
- `roots' = L.map (fwdv y fwd) w.roots`;
- `a.inv ph hc' st'` and `well_formed h'` hold.

`oor_justified` holds when
`∃ys. noRepeats ys ∧ (∀o ∈ ys. is_block w.yng o ∧ minor_live w o) ∧ alloc_fold r a ph cw.cmaj st w.yng ys = None`.

In plain English: a minor collection copies exactly the young objects
reachable from the roots and the remembered set, each once, through the
allocator, and forwards every pointer.  It may report `OutOfRoom` only if
some promotion order of live young objects really runs the allocator out of
room.

### 2.3 Mark — `GC.Spec.Top.Iface.mark_ok`

```
mark_ok r mk ⇔ (∀cw. mark_start_at r mk cw) ∧ (∀h ms mv. mark_move_at r mk h ms mv)
```

Moves are `move = MBegin o | MGrey | MBlack o`, and the scan is
`scan = option (nat × nat)`.

```
move_ok h sc (MBegin o) ⇔ None? sc ∧ is_block h o ∧ col_of h o = Grey ∧ scannable (tag_of h o)
move_ok h sc MGrey      ⇔ sc = Some (o,i) ∧ is_block h o ∧ col_of h o = Grey ∧ scannable … ∧ i < wz_of h o
move_ok h sc (MBlack o) ⇔ is_block h o ∧ col_of h o = Grey ∧
                          (¬scannable (tag_of h o) ∨ the scan has passed all its fields, or it has none)   (simplified)

move_heap: MBegin → h;   MGrey → darken_field h o i;   MBlack o → set_col h o Black
move_scan: MBegin o → Some (o,0);   MGrey → Some (o,i+1);   MBlack o → None if scanning o, else unchanged
```

`darken_field h o i` greys the target of field `i` of `o` if that target is
white.

```
mark_move_m r mk h ms mv m ≜
  well_formed m ∧ move_ok m (mk.mscan ms) mv ⇒
    let (h', ms') = mk.mmove h ms mv in
    mk.mscan ms' = move_scan (mk.mscan ms) mv ∧ r.repr (move_heap m (mk.mscan ms) mv) h'

mark_start_m r mk cw w ≜
  mark_start_pre w ⇒ ∃m'. r.repr m' (mk.mstart cw) ∧
     colours_only w.maj m' ∧ darken_only w.maj m' ∧ (∀o. outside_ref w o ⇒ dark (col_of m' o)) ∧
     tricolour m' (reachable w) (λ_. False)
```

`mark_start_pre w ≜ well_formed w.maj ∧ no_dark w.maj ∧ ∀o. reachable w o ⇒ is_block w.maj o ∧ col_of w.maj o = White`.

In plain English: the start greys every root target and every target of a
young field, and each move the code makes is exactly the model's move on
every model heap it represents.

**The measure the contract carries** (`Iface`): lexicographic over three
components.  `white_live h lv o ≜ o < h.size ∧ lv o ∧ is_block h o ∧ col_of h o = White`,
and `grey_live` is the same with `Grey`.

```
fleft h (Some (o,i)) ≜ wz_of h o − i  (if is_block h o ∧ i ≤ wz_of h o, else 0)
fleft h None         ≜ h.size + 1

mark_dec h sc h' sc' lv ⇔ white_live h' ⊆ white_live h ∧
    ( some white_live object left the set
    ∨ (white_live h' = white_live h ∧ grey_live h' ⊆ grey_live h ∧
       ( some grey_live object left the set
       ∨ (grey_live h' = grey_live h ∧ fleft h' sc' < fleft h sc))))

mark_noinc h sc h' sc' lv ⇔ white_live h' ⊆ white_live h ∧
    ( some white_live object left the set
    ∨ (grey_live h' ⊆ grey_live h ∧ (some grey_live object left the set ∨ fleft h' sc' ≤ fleft h sc)))
```

Here `⊆` and `=` on sets stand for the F*'s pointwise `∀o. … ⇒ …` and
`∀o. … ⇔ …`.

### 2.4 Sweep — `GC.Spec.Top.Iface.sweep_ok`

```
sweep_ok r s ⇔ (∀h st. sweep_start_at r s h st) ∧ (∀p h st. sweep_step_at r s p h st) ∧ (∀p h st. sweep_done_at r s p h st)
```

| Part | Precondition | Guarantee |
|---|---|---|
| Start | `a.inv Marking ∧ well_formed ∧ no_grey ∧ dark_closed` | `a.inv (Sweeping p)`, frees nothing, every block in use is unswept |
| Step (`sweep_step_post`, **simplified**) | `a.inv (Sweeping p) ∧ well_formed ∧ no_grey ∧ s.done p = false` | see below |
| Done | `s.done p = true` | `a.inv Idle`, nothing in use unswept, no dark block |

The step's guarantee:
- `unswept p' ⊆ unswept p`, and the region swept is non-empty
  (`∃o < m.size. region k p p' o`);
- white blocks in use in the region become free, with all their words;
- black blocks in the region become white, with the same contents;
- blocks outside the region are unchanged;
- nothing comes into use, and nothing free leaves the free set;
- `res.freed_words = sum m.size (swept_words …)`;
- `a.inv (Sweeping p')` and `well_formed m'` hold.

`dark_closed m ⇔ ∀o i a x. dark o ∧ ptr_field m o i ∧ field m o i = VPtr (Major a) ∧ resolve m a = Some x ⇒ col_of m x ≠ White`.

In plain English: the sweep frees exactly the white blocks it passes,
whitens the black ones, and its unswept set shrinks strictly at every step.

### 2.5 Barrier — `GC.Spec.Top.Iface.barrier_ok`

```
barrier_ok r b ⇔ (∀marking h rem o i v. barrier_write_at …) ∧ (∀h rem o vs. barrier_init_at …)

write_pre o i v sv h ≜ is_block h o ∧ i < wz_of h o ∧ sv = true       (sv = r.storable v)
write_post marking rem rem' o i v h h' ⇔
  h'.size = h.size ∧ blocks, sizes and tags unchanged ∧
  (∀w. h'.body w = (if w = o+1+i then v else h.body w)) ∧
  darkened h h' (if marking then old_target h o i else None) ∧
  rem ⊆ rem' ∧ (young_slot h o i v ⇒ (o,i) ∈ rem')
```

The Fill `binit_m`: `r.repr (fill h o vs) hc'` holds, and the remembered
set grows by every young slot written.

In plain English: a store changes exactly one word.  While marking it
greys the overwritten target (a deletion barrier).  It remembers every
old-to-young pointer.

### 2.6 Components together — `GC.Spec.Top.Run.components_ok`

```
components_ok c ⇔ faithful c.r ∧ allocator_ok c.r c.a ∧ nontrivial c ∧ sweep_ok c.r c.s ∧
                  mark_ok c.r c.m ∧ minor_ok c.r c.n ∧ barrier_ok c.r c.b
```

`hyps_at c x e` is the same contracts taken only at the step `e` from `x`.
`run_hyps` holds when `hyps_at` holds at every step of a run.  Lemma
`hyps_of_ok`: `components_ok c ⇒ hyps_at c x e`.

### 2.7 Program obligations (trusted) — `GC.Spec.Top.Run.mutator_ok`

```
value_ok w (VInt _)          ≜ True
value_ok w (VPtr (Major a))  ≜ ∃o. resolve w.maj a = Some o ∧ reachable w o
value_ok w (VPtr (Young a))  ≜ ∃o. resolve w.yng a = Some o ∧ yreachable w o
fill_ok w tag vs ≜ scannable tag ⇒ ∀i < |vs|. value_ok w vs[i]

mutator_ok_w c w e:
  EAlloc / EYoungAlloc sz tag vs → tag ≠ infix_tag ∧ |vs| = sz ∧ fill_ok w tag vs ∧ storable_all c.r vs
  EWrite (Major o) i v → is_block w.maj o ∧ reachable w o ∧ i < wz_of w.maj o ∧ tag_of w.maj o ≠ closure_tag ∧
                         (scannable (tag_of w.maj o) ⇒ value_ok w v) ∧ c.r.storable v
  EWrite (Young o) i v → (the same, in the nursery, with yreachable)
  ERead (Major o) i    → ptr_field w.maj o i ∧ reachable w o        (Young: yreachable)
  ERoots rs            → (∀v ∈ rs. value_ok w v) ∧ storable_all c.r rs
mutator_ok x e ≜ has_view x ∧ mutator_ok_w c (vw x) e
```

In plain English: the program stores and roots only values it can reach,
writes no closure, and stores only words the heap can hold.

---

## 3. The run invariant — `GC.Spec.Top.RInv`

```
rinv x ≜ has_view x ∧ rinv_w x (vw x)
rinv_w x w ≜ r_heap x w ∧ r_reach x w ∧ r_res w ∧ r_young x w ∧ r_col x w ∧ r_live x w
```

Throughout, `live x o ≜ x.snap o ∨ x.allocd o`, and `iu x m o` is
`in_use c.a x.ast x.w.cmaj m o`.

| Part | Statement | In plain English |
|---|---|---|
| R1 `r_heap` | `well_formed w.maj ∧ young_ok w.yng ∧ c.a.inv x.ph x.w.cmaj x.ast` | The heaps are well formed and the allocator's invariant holds. |
| R3 `r_reach` | `∀o. reachable w o ⇒ iu x w.maj o ∧ (Idle? x.ph ∨ live x o)` | Every reachable object is in use, and during a cycle it is live. |
| R3 `r_res` | `(∀v ∈ w.roots. resolves w v) ∧ (∀o i. reachable w o ∧ ptr_field w.maj o i ⇒ resolves w (field w.maj o i)) ∧ (∀o i. ptr_field w.yng o i ⇒ resolves w (field w.yng o i))` | No dangling pointer in a root, a reachable block or any young block. |
| R4 `r_young` | `∀o i b. live_target … o ∧ ptr_field w.maj o i ∧ field w.maj o i = VPtr (Young b) ⇒ Some? (resolve w.yng b) ∧ (o,i) ∈ w.rem` | Every old-to-young pointer in a usable block resolves and is remembered. |
| R5 `r_col` | per phase, below | The colour discipline. |
| R2/R6 `r_live` | Idle: `True`.  Marking: `∀o. live x o ⇒ iu x w.maj o`.  Sweeping p: `∀o. (live x o ⇒ iu …) ∧ (iu … ∧ unswept p o = false ⇒ live x o)` | Live blocks stay in use; a block that survives the sweep is live. |

R5 `r_col`, by phase:

```
Idle       → (∀o. iu x w.maj o ⇒ ¬dark (col_of w.maj o)) ∧ scan_of x = None
Marking    → tri_iu x w.maj ∧ closed w.maj (union x.snap x.allocd) ∧ scan_ok x w.maj
Sweeping p → (∀o. iu x w.maj o ⇒ col_sweep x p w.maj o) ∧ scan_of x = None

tri_iu x m ⇔ (∀o. live x o ⇒ is_block m o) ∧ (∀o. iu x m o ∧ dark (col_of m o) ⇒ live x o) ∧
             (∀o. x.allocd o ⇒ col_of m o = Black) ∧
             (∀o. x.snap o ∧ col_of m o = White ⇒ live_reached m (scan_of x) (union x.snap x.allocd) o)
col_sweep x p m o ⇔ col_of m o ≠ Grey ∧ (col_of m o = Black ⇒ live x o) ∧
                    (live x o ∧ unswept p o ⇒ col_of m o = Black)
```

`live_reached m sc lv o` means there is an `lpath`: a path from a *live*
grey block through white blocks, along edges `uedge` the mark has not yet
scanned.  A field of the block being scanned that is already scanned does
not count.  `scan_ok` says the block being scanned is a live, grey,
scannable block, with the scan within its fields.

**Lemmas:**
- **`rinv_init`.**  Under `faithful c.r`, `size_ok n`, `ysize_ok ny`,
  `init_at c.r c.a n` and `yinit_ok c.r ny`:
  `rinv (init_config c n ny) ∧ ∀o. ¬in_use_c (init_config c n ny) o`.
- **`step_ok`** (`GC.Spec.Top.Point`).
  `faithful c.r ∧ rinv x ∧ hyps_at c x e ∧ enabled c x e ∧ mutator_ok x e ⇒ step_post x e (step c x e)`,
  where `step_post x e x' ≜ rinv x' ∧ concl_step x e x' ∧ rback x x' ∧ cyc x x'`.
  - `rback`: no block that was in use becomes newly reachable.
  - `cyc`: bookkeeping for the cycle clauses.
- **`point_of_rinv`.**  `rinv x ⇒ concl_point x`.

---

## 4. `gc_correct` — `GC.Spec.Top.Run` (statement), `GC.Spec.Top.Correct` (proof)

```
gc_correct c sty ⇔ components_ok c ⇒ ∀n ny es. run_ok c sty n ny es ⇒ conclusions c n ny es
gc_correct_local c sty ⇔ faithful c.r ⇒ ∀n ny es. run_ok c sty n ny es ∧ run_hyps c n ny es ⇒ conclusions c n ny es
```

**Theorems** (`GC.Spec.Top.Correct`):
- `gc_correct_ok c sty : gc_correct_local c sty ∧ gc_correct c sty`;
- `gc_correct_both c`, for both styles.

The theorems hold for **any** `c` and `sty`, with no hypotheses beyond the
statement's own.  `gc_correct_local_implies` shows that the local form is
the stronger one.

`conclusions c n ny es`:

| Clause | Name in F* | Statement |
|---|---|---|
| (0) | in `conclusions` | `∀o. in_use_c (at … 0) o = false` |
| (1b), (5) and the rest of each point | `concl_point` | for every `i ≤ \|es\|`, below |
| (1a), (2), read, (3d), (5), (6) | `concl_step` | for every `i < \|es\|`, below |
| (3a), (3b), (4) | `concl_cycle` | for every `is_cycle es s j` |
| (3c) | `concl_two_cycles` | for consecutive cycles `s1..j1`, `s2..j2` |

**`concl_point x`** (every point):

```
has_view x ∧ (∀o. reachable (wv x) o ⇒ kept x o) ∧                       (1b)
(∀v. held x v ∧ VPtr? v ⇒ resolves_ok x v) ∧                              no dangling pointer
well_formed (mj x) ∧ young_ok (wv x).yng ∧ c.a.inv x.ph x.w.cmaj x.ast ∧
partition x                                                                (5)
```

- `kept x o ≜ in_use_c x o ∧ (Idle? x.ph ∨ live x o)`.
- `pending x o ≜ in_use_c x o ∧ ¬Idle? ∧ ¬live x o ∧ unswept_now x o`.
- `partition x`: every word `< size` is in exactly one of three classes: a
  kept block, a pending block, or free.
- `held x v`: `v` is a root, a pointer field of a reachable major block, or
  a pointer field of a `yreachable` young block.

**`concl_step x e x'`** (every step):
- **(1a)** `∀o. kept x o ⇒ in_use_c x' o ∧ contents_step x e x' o`.  A kept
  object keeps its size and tag, and its fields are unchanged, except for
  the written field (`EWrite`) or forwarding (`EMinor`).
- **(2)** `alloc_step`:
  - `Ok? r ⇔ c.a.room x.ph x.ast x.w.cmaj sz`;
  - on `NoRoom`, `x' = x`;
  - on `Ok o`, `o` was not in use and now is kept, with the header
    `{sz; tag; colour_at}`, the fields `vs`, and no other change of use.
- **Read**: `ERead` pushes the model's field.
- **(3d)** `EMinor` with `Done … fwd`: `Some? (fwd o) ⇒ minor_live (wv x) o`.
- **(5)** A word moves from in use to free only at `ESweep`, and from free
  to in use only at `EAlloc` or `EMinor`.
- **(6)** While marking, `ESlice ⇒ mark_dec …` and any other event
  `⇒ mark_noinc …`.  While sweeping, `ESweep` strictly shrinks `unswept`
  (a non-empty region), and any other event leaves the progress unchanged.

**`concl_cycle c n ny es s j`**, with `x0 = at s`, `xs = at (s+1)`,
`xe = at j` and `xf = at (j+1)`:

```
(3a) ∀o. in_use_c x0 o ∧ ¬xs.snap o ⇒ ∀w. covers (mj x0) o w ⇒
        free_word_c xf w ∨ ∃y. xe.allocd y ∧ in_use_c xf y ∧ covers (mj xf) y w
(3b) ∀o. in_use_c xf o ⇔ xe.snap o ∨ xe.allocd o
(4)  ∀o. freed_in c n ny es s j o ⇔ stw_freed x0 o      where stw_freed x o ≜ in_use_c x o ∧ ¬reachable (wv x) o
```

**`concl_two_cycles`** (3c):

```
∀t o. s1 ≤ t ≤ j1 ∧ in_use_c (at t) o ∧ ¬reachable (wv (at t)) o ⇒ ∃t'. t < t' ≤ j2+1 ∧ ¬in_use_c (at t') o
```

This applies when cycle 2 is the next cycle, with no `EStart` between `j1`
and `s2`.

In plain English: for any components that meet their contracts, and any
program that meets its obligations:
- reachable objects are never freed and never change behind the program's
  back;
- allocation behaves as specified;
- each cycle frees exactly what a stop-the-world collection at its start
  would free;
- garbage is gone by the end of the next cycle;
- the mark and the sweep make progress.

---

## 5. T1 and T2

### 5.1 The reference semantics — `GC.Spec.Top.Transp`

The reference semantics runs the program on an unbounded store that never
frees, never moves and never fails.  Objects are named by allocation order.

```
rval   = RWord value | RPtr (obj : nat) (off : nat)
robj   = { rtag; rsz; rf : nat → rval }        rstore = { objs : nat → option robj; next; rroots }
revent = RAlloc young tag vs | RWrite obj i v | RRead obj i | RRoots rs
rat prog m ≜ rexec rinit (take m prog)
renaming = nat → option ptr
```

**Correspondence.**

```
vcorr ι w scan v (RWord u)  ⇔ v = u ∧ (scan ⇒ VInt? u)
vcorr ι w scan v (RPtr k d) ⇔ scan ∧ ( v = VPtr (Major a) ∧ ∃o. ι k = Some (Major o) ∧ a = o+d ∧ resolve w.maj a = Some o
                                     ∨ v = VPtr (Young a) ∧ ∃o. ι k = Some (Young o) ∧ a = o+d ∧ resolve w.yng a = Some o )

scorr ι x r ⇔ |w.roots| = |r.rroots| ∧ ∀i. vcorr ι w true w.roots[i] r.rroots[i] ∧
              (∀p. visible w p ⇒ ∃k. ι k = Some p ∧ Some? (r.objs k) ∧ ocorr ι w p (r.objs k)) ∧
              (∀k k' p. ι k = Some p ∧ ι k' = Some p ∧ visible w p ⇒ k = k') ∧
              (∀k. rreachable r k ⇒ ∃p. ι k = Some p ∧ visible w p)
```

- `w = wv x`.
- `visible w (Major o) = reachable w o` and `visible w (Young o) = yreachable w o`.
- `ocorr` holds when the tag, the size and every field correspond.

**`transparent c n ny es prog ι`** (exact, except the last clause's `head_or`):

```
|prog| = mc es |es| ∧
(∀i ≤ |es|. scorr (ι i) (at c n ny es i) (rat prog (mc es i))) ∧
(∀i < |es|. is_mutator_event (ev es i) ⇒
    rok (rat prog (mc es i)) (rev_at prog (mc es i)) ∧
    ev_corr (ι i) (wv (at … i)) (rat prog (mc es i)) (ev es i) (rev_at prog (mc es i))) ∧
(∀i < |es|. ERead? (ev es i) ⇒
    vcorr (ι (i+1)) (wv (at … (i+1))) true (head of roots) (head of reference roots))   (simplified: head_or)
```

`mc es i` is the number of program events among the first `i` events.

In plain English: at every point, the run's heap is the reference store up
to renaming; every program event is the next reference event renamed; and
every read returns the reference value.

### 5.2 T1 — `GC.Spec.Top.Transp.t1`, proved in `GC.Spec.Top.T1.t1_ok`

```
t1 c sty ⇔ components_ok c ⇒
  ∀n ny es. run_ok c sty n ny es ∧ no_fail c n ny es ⇒
    ∃prog ι. transparent c n ny es prog ι ∧
             (names_reachable prog ⇒ ∀s j. is_cycle es s j ⇒ stw_replay c sty n ny es s prog)
```

- `no_fail` means no `EAlloc` of the run returns `NoRoom`.
- `names_reachable prog` means every event names only reference objects
  reachable from the reference roots.  This is what OCaml's type safety
  gives (G53).
- `t1_local` is part 1 with the contracts only at the steps taken, under
  `faithful c.r` and `run_hyps`.
- `t1_both c` proves `t1_local` and `t1` for both styles.

**The stop-the-world replay** (part 2):

```
stw_replay c sty n ny es s prog ⇔ ∃a b q m ι2.
  let es2 = take s es ++ stw_tail a b ++ q in
  replay_events q ∧ run_ok c sty n ny es2 ∧ no_fail c n ny es2 ∧ mc es s ≤ m ≤ |prog| ∧
  transparent c n ny es2 (take m prog) ι2 ∧
  (m = |prog| ∨ stuck (at c n ny es2 |es2|) (ι2 |es2|) (rev_at prog m) es2)
```

- `stw_tail a b ≜ EStart :: map ESlice a ++ EHandover :: (ESweep)^b ++ [EEnd]`.
- `replay_events q` holds when `q` is a concatenation of chunks: a program
  event, `EMinor`, or a whole `stw_tail a b`.

**The stop rule: `stuck`.**  The replay may stop only just before an
allocation that no collection can make room for:

```
stuck x ι (RAlloc false tag rvs), |rvs| ≥ 1 ⇔
     (S1) x.stopped = false ∧ es2 ends with EMinor :: stw_tail a b ∧ c.a.alloc … (|rvs|) tag = NoRoom
   ∨ (S3) x.stopped = true ∧ es2 ends with stw_tail a b ++ [EMinor]
stuck x ι (RAlloc true tag rvs), |rvs| ≥ 1 ⇔
     (S2) x.stopped = false ∧ es2 ends with [EMinor] ∧ ∀vs. vcorr_list … vs rvs ⇒ None? (c.r.yalloc … vs)
   ∨ (S3) as above
stuck _ _ _ ⇔ False                                                     (only allocations can be stuck)
```

In plain English: the collector is invisible.  Every run that does not run
out of memory executes a program of the reference semantics.  If the
program names only what it reaches, then for each cycle, collecting
stop-the-world at the cycle's start and replaying the same program gives
the same behaviour up to renaming.  The replay stops early only at an
allocation that even a full collection cannot satisfy.

Hypotheses: `components_ok c`.  For part 2, also `names_reachable prog`.

### 5.3 Physical equality, values and machine words — `GC.Spec.Top.T1Phys`

```
phys_eq ι x ⇔ ∀v1 v2 rv1 rv2. held x v1 ∧ held x v2 ∧
                vcorr ι (wv x) true v1 rv1 ∧ vcorr ι (wv x) true v2 rv2 ⇒ (v1 = v2 ⇔ rv1 = rv2)
phys_words enc ι x ⇔ (the same, with enc v1 = enc v2 in place of v1 = v2)
enc_ok c enc ⇔ ∀v1 v2. c.r.storable v1 ∧ c.r.storable v2 ∧ enc v1 = enc v2 ⇒ v1 = v2
held_named ι x ⇔ ∀v. held x v ⇒ ∃rv. vcorr ι (wv x) true v rv

t1_phys c sty ⇔ components_ok c ⇒
  ∀n ny es. run_ok c sty n ny es ∧ no_fail c n ny es ⇒
    ∃prog ι. transparent c n ny es prog ι ∧
      ∀i ≤ |es|. held_named (ι i) (at … i) ∧ phys_eq (ι i) (at … i) ∧
                 (∀enc : value → U64.t. enc_ok c enc ⇒ phys_words enc (ι i) (at … i))
```

**Theorems:**
- `t1_phys_ok c sty : t1_phys c sty`, for any `c` and `sty`.
- `byte_enc_ok c : c.r.storable == W.storable_w ⇒ enc_ok c W.concv`.
  `concv` is the byte heap's word encoding: `VInt n ↦ n`,
  `Major a ↦ base + 8a + 8`, `Young a ↦ 8a + 8`.
- `ff_words () : enc_ok FFComps.fc W.concv`.
- `pages_words () : enc_ok PagesComps.pc W.concv`.

In plain English: two values the program holds are equal (as values, and
as 64-bit machine words for the real instances) exactly when they are the
same reference value.  The collector neither merges two objects nor splits
one.  akhil's `GC.Gen.Run.Observation.physical_equality` is the analogous
result for his run model; it is not used.

Hypotheses: `components_ok c`, `run_ok`, `no_fail`.  The word form also
needs `enc_ok c enc`.  The result covers roots and scannable pointer
fields only, and the run (not the replay).

### 5.4 T2 — `GC.Spec.Top.Stw` (statement), `GC.Spec.Top.T2.t2_ok` (proof)

```
stw_run es s es' ⇔ s ≤ |es| ∧ ∃a b. es' = take s es ++ stw_tail a b

stw_equiv c n ny es s j es' ⇔ let j' = last es' in
  is_cycle es' s j' ∧
  (∀i ≤ s. at c n ny es' i = at c n ny es i) ∧
  (∀o. freed_in c n ny es s j o ⇔ freed_in c n ny es' s j' o) ∧
  (∀o. in_use_c (at es' (j'+1)) o ⇔ reachable (wv (at es s)) o) ∧
  (∀o. in_use_c (at es (j+1)) o ⇔ in_use_c (at es' (j'+1)) o ∨ (at es j).allocd o)

t2 c sty ⇔ components_ok c ⇒ ∀n ny es s j. run_ok c sty n ny es ∧ is_cycle es s j ⇒
             ∃es'. stw_run es s es' ∧ run_ok c sty n ny es' ∧ stw_equiv c n ny es s j es'
t2_local c sty ⇔ faithful c.r ⇒ ∀n ny es es' s j.
             run_ok ∧ run_hyps (es) ∧ is_cycle es s j ∧ stw_run es s es' ∧ run_ok ∧ run_hyps (es') ⇒ stw_equiv …   (simplified: arguments elided)
```

**Theorems:** `t2_ok c sty`, `t2_local_ok c sty`, and `t2_both c`.

In plain English: every cycle frees exactly what a stop-the-world collection
started at the same point frees.  The stop-the-world run exists, is a legal
run, and keeps exactly what was reachable at the start.  The incremental
run keeps that plus what was allocated during the cycle.

Hypotheses: `components_ok c` for `t2`, or `faithful` plus the contracts at
both runs' steps for `t2_local`.

---

## 6. The progress measure for the mark — `GC.Spec.Top.MarkMoves`, `GC.Spec.Top.StwBuild`

**The marking invariant on the model**, `minv m sc s a`:

```
minv m sc s a ⇔ well_formed m ∧ (∀o. union s a o ⇒ is_block m o) ∧
                (∀o. is_block m o ∧ dark (col_of m o) ⇒ union s a o) ∧ (∀o. a o ⇒ col_of m o = Black) ∧
                (∀o. s o ∧ col_of m o = White ⇒ live_reached m sc (union s a) o) ∧
                closed m (union s a) ∧ mscan_ok m sc (union s a)
```

**Every legal move keeps it and decreases the measure** (`move_inv`):

```
minv m sc s a ∧ move_ok m sc mv ⇒
  let m' = move_heap m sc mv, sc' = move_scan sc mv in
  minv m' sc' s a ∧ colours_only m m' ∧ darken_only m m' ∧ mark_dec m sc m' sc' (union s a)
```

`moves_inv` states the same for a list of moves; `mark_dec` then holds for a
non-empty list.

**The measure as a number** (`StwBuild.mm`):

```
mm h sc lv ≜ (cnt (white_live h lv) h.size · (h.size+1) + cnt (grey_live h lv) h.size) · (h.size+2) + fleft h sc
mm_dec:  mark_dec h sc h' sc' lv ∧ h'.size = h.size ∧ well_formed h' ⇒ mm h' sc' lv < mm h sc lv
```

The mixed-radix encoding is valid because `cnt … ≤ size` (`cnt_bound`) and
`fleft ≤ size + 1` (`fleft_bound`).

**The mark always has a legal move** (`pick`, `pick_move`).  If the scan is
`Some (o,i)` on a grey scannable block, or `None` with some grey block, then
`move_ok h sc (pick h sc)`.

**A whole cycle can always be run** (`mark_build`, `stw_build`):

```
mark_build: components_ok c ∧ rinv x ∧ Marking? x.ph ∧ x.stopped = false ∧ (∀o. live x o ⇔ lv o) ∧
            mm (mj x) (scan_of x) lv ≤ m  ⇒  ∃a b. tail_ok c sty x (mid a b)
stw_build:  components_ok c ∧ rinv x ∧ Idle? x.ph ∧ x.stopped = false ⇒ ∃a b. tail_ok c sty x (stw_tail a b)
```

`tail_ok` holds when every event of the tail is enabled, fits the style,
meets `mutator_ok`, and has its `hyps_at`.  The sweep's measure is
`sm x = cnt (uns c.k p) (mj x).size`, the unswept addresses below `size`.

In plain English: the mark's measure is the white live objects, then the
grey live objects, then the fields left to scan, ordered lexicographically.
Every slice strictly decreases it, and no other event increases it (clause
(6) of `gc_correct`).  So from any idle state a whole stop-the-world cycle
runs to `EEnd`.  T2 uses this to build its run.

---

## 7. The code link

### 7.1 The code's state represents a run — `crep` and its kin

Each Pulse collector has a separation-logic predicate saying that its
concrete state represents the configuration after a ghost list of events
`es`, and that `es` is a run:

```
crep heap t pr cr sty es ≜                                   (GC.Impl.Pages.Top)
  ∃x c. is_heap heap (CP.hof x) ∗ pages_st t (CP.sof x).ps ∗ pr ↦ CP.phase_code x.ph ∗ cr ↦ c ∗
        pure (x = CP.xc es ∧ CP.good sty es ∧ c = CP.cursor_of x.ph)

CP.xc es   ≜ CodeRun.cur pc msize ywords es  ( = at pc msize ywords es |es| )
CP.good sty es ≜ n_pages > 0 ∧ run_ok pc sty msize ywords es ∧ lo_ok (xc es)
CF.good sty es ≜ run_ok fc sty msize ywords es ∧ lo_ok (xc es) ∧ (xc es).stopped = false
```

**The other representations:**

| Predicate | Module | Collector |
|---|---|---|
| `crepf` | `GC.Impl.FFTop` | first-fit, no nursery |
| `crepg` | `GC.Impl.FFGen` | first-fit generational: heap, phase, mark state, remembered-set table, with `CF.good` |
| `crep2` | `GC.Impl.Pages.TopMinor` | pages with a nursery |
| `crep3` | `GC.Impl.Pages.TopMark` | pages with nursery, mark and barrier |

For the runs that ended at a failed promotion: `stoppedg`, `stopped2`,
`stopped3`.

### 7.2 One wrapper's contract — `GC.Impl.Pages.Top.alloc_top`

```
requires crep heap t pr cr sty es ∗ fs ↦ ws ∗
         pure (|ws| = wz ∧ |vs| = wz ∧ (∀i < wz. ws[i] = W.concv vs[i]) ∧
               CR.allowed CP.pc sty (CP.xc es) (EAlloc wz tag vs))
returns  o : U64.t
ensures  crep heap t pr cr sty (es ++ [EAlloc wz tag vs]) ∗ fs ↦ ws ∗
         pure (o = 0 ⇒ CP.xc (es ++ [EAlloc wz tag vs]) = CP.xc es) ∗
         pure (o = the address returned by the model's alloc_tag at (CP.xc es))
```

Here `CR.allowed c sty x e ≜ enabled c x e ∧ style_ok sty x e ∧ mutator_ok x e`.

In plain English: given the code's state for run `es`, an allowed
allocation event, and the Fill's words encoding the values `vs`, the code
returns the model's address and its state now represents the run one event
longer.  Every wrapper has this shape, so any sequence of wrapper calls
leaves the code in a state that represents a run.

### 7.3 The end theorems at the code — `GC.Spec.Top.CodeEnd`, `GC.Impl.CodeEnd`

```
end_ok c sty n ny es ⇔ run_ok c sty n ny es ∧ conclusions c n ny es ∧
  (no_fail c n ny es ⇒ ∃prog ι. transparent c n ny es prog ι ∧
       (names_reachable prog ⇒ ∀s j. is_cycle es s j ⇒ stw_replay c sty n ny es s prog)) ∧
  (∀s j. is_cycle es s j ⇒ ∃es'. stw_run es s es' ∧ run_ok c sty n ny es' ∧ stw_equiv c n ny es s j es')
```

| Theorem | Statement |
|---|---|
| `end_of_run` | `components_ok c ∧ run_ok c sty n ny es ⇒ end_ok c sty n ny es` |
| `pages_end` | `CP.good sty es ⇒ end_ok CP.pc sty W.msize W.ywords es` |
| `ff_end` | `CF.good sty es ⇒ end_ok CF.fc sty W.msize W.ywords es` |

The ghost functions in `GC.Impl.CodeEnd` (`pages_end`, `pages_minor_end`,
`pages_stopped_end`, and the first-fit ones) take `crep … es` and return it
together with `pure (CE.end_ok … es)`.

In plain English: whatever the code has done, its state is a run of a
verified collector, so `gc_correct`, T1 and T2 hold of what it did.

### 7.4 The trusted list

These items are not proved.  Each one is either an explicit precondition of
a wrapper or outside the proof.  Sources: design doc §18.5 and §18.13; the
first-fit nursery item was removed in §18.14.

1. **The program's obligations** at each event (`CodeRun.allowed`: enabled,
   in style, `mutator_ok`).  These are `gc_correct`'s own hypotheses on the
   program, not a gap in the code.
2. **The Fill's words.**  The array passed to an allocation holds `W.concv`
   of the values the event names.
3. **The C bridge's roots.**
   - The young roots passed to a minor collection, hand-over or start are
     the configuration's, in the model's order (`yroots`).
   - `startg`'s major-roots array holds exactly the major roots' words
     (`mr_ok`).
   - Root gathering, write-back and the reset of the remembered-set table
     are done in C.
4. **The start state.**  First-fit `initg` takes akhil's record with the
   mark state off at Idle.  For pages, `init3` zeroes the heap itself, so
   nothing is trusted there.
5. **Termination.**  Pulse proves partial correctness; the wrappers' loops
   are not proved to terminate.
6. **Platform and build.**
   - `GC.Impl.ArrayWord` (little-endian loads and stores in C).
   - `GC.Spec.ZeroAddr` (extern `zero_addr`, `heap_size_u64` and their
     axioms).
   - `platform_fits_u64`.
   - The runtime override of `minor_heap_size` (`krmlinit_globals`).
   - KaRaMeL, and the hand patches in `generational/PATCHES.md`.
7. **Outside the proof.**
   - Policy (pacing and triggers): the theorems hold for every order of
     events.
   - The C allocation fast path.
   - Finalisers, weak references and ephemerons: they fail early, and
     nothing is claimed about them.

No `admit` or `assume` appears in the modules listed here.  The only
interfaces admitted without an implementation are the platform interfaces
in item 6 and the Pulse and F* libraries.
