# The component contracts of `gc_correct`, annotated

Branch `sheera/gc-plug`, commit `03ab1c16`. All paths are under
`mark-and-sweep/spec/`.

The code is copied exactly. Each `// …` comment at the end of a line was
added for this note and is not in the source. Blank lines and the source's
own `///` doc comments are left out of the code blocks. Wherever a comment
says what a helper means without that helper being shown here, it is
flagged in the list of what was not opened, at the end of this note.

## The conjunction

`GC.Spec.Top.Run.fst:465-468`

```fstar
let components_ok (c: comps) : prop =
  faithful c.r /\                                   // the representation is faithful
  allocator_ok c.r c.a /\ nontrivial c /\ sweep_ok c.r c.s /\ mark_ok c.r c.m /\ minor_ok c.r c.n /\  // A, non-vacuity, S, M, N
  barrier_ok c.r c.b                                // B
```

## Shared helpers (`GC.Spec.Top.Rep.fst`)

The `*_at` predicates turn a contract about model heaps into one about the
collector's concrete heaps through one of these.

`Rep.fst:77-91`

```fstar
let lifted (#t #yt: Type0) (r: rep t yt) (pre: mheap -> prop) (h h': t) (post: mheap -> mheap -> prop)
  : prop =
  forall (m: mheap). r.repr m h /\ pre m ==> (exists (m': mheap). r.repr m' h' /\ post m m')  // every model of h meeting pre has a model of h' meeting post

let forall_repr (#t #yt: Type0) (r: rep t yt) (h: t) (f: mheap -> prop) : prop =
  forall (m: mheap). r.repr m h ==> f m             // f holds of every model of h

let forall_repr2 (#t #yt: Type0) (r: rep t yt) (h h': t) (f: mheap -> mheap -> prop) : prop =
  forall (m m': mheap). r.repr m h /\ r.repr m' h' ==> f m m'  // f holds of every pair of models of h, h'

let some_repr (#t #yt: Type0) (r: rep t yt) (h: t) (pre: mheap -> prop) : prop =
  exists (m: mheap). r.repr m h /\ pre m            // some model of h meets pre
```

`forall_views` is the same idea for whole worlds (`GC.Spec.Top.Iface.fst:341-342`):

```fstar
let forall_views (#t #yt: Type0) (r: rep t yt) (cw: cworld t yt) (f: world -> prop) : prop =
  forall (w: world). cviews r cw w ==> f w          // f holds of every model world of cw
```

---

## 1. `faithful`

`Rep.fst:160-161`

```fstar
let faithful (#t #yt: Type0) (r: rep t yt) : prop =
  rich r /\ faithful_major r /\ faithful_young r    // rich enough, faithful on the major heap and on the nursery
```

### `rich`, `Rep.fst:98-104`

```fstar
let rich (#t #yt: Type0) (r: rep t yt) : prop =
  (exists (n: nat). n >= 2 /\ r.size_ok n) /\       // some major size of at least 2 words
  (exists (n: nat). n >= 2 /\ r.ysize_ok n) /\      // some nursery size of at least 2 words
  r.ymax >= 1 /\                                    // young objects of at least 1 field allowed
  (forall (n: nat). n < pow2 64 /\ n % 2 == 1 ==> r.storable (VInt n)) /\  // every odd 64-bit word is storable
  (forall (n a: nat). r.size_ok n /\ a + 1 < n ==> r.storable (VPtr (Major a))) /\  // every in-range major pointer is storable
  (forall (n a: nat). r.ysize_ok n /\ a + 1 < n ==> r.storable (VPtr (Young a)))    // every in-range young pointer is storable
```

### `faithful_major`, `Rep.fst:128-131`

```fstar
let faithful_major (#t #yt: Type0) (r: rep t yt) : prop =
  (forall (m: mheap) (h: t). r.repr m h ==>
     r.size_ok m.size /\ reads_model (r.rsize h) (r.rhd h) (r.read h) m) /\  // a model of h has a legal size, and h's reads are the model's
  (forall (m: mheap). representable r m ==> (exists (h: t). r.repr m h))    // every representable model heap has a concrete heap
```

Its helpers:

`reads_model`, `Rep.fst:123-126`

```fstar
let reads_model (sz: nat) (rhd: nat -> GTot (option header)) (read: nat -> nat -> GTot value) (m: mheap) : prop =
  m.size == sz /\                                   // same size
  (forall (o: nat). o < m.size ==> rhd o == m.hd o) /\  // same headers
  (forall (o i: nat). is_block m o /\ i < wz_of m o ==> read o i == field m o i)  // same fields
```

`representable`, `Rep.fst:116-120`

```fstar
let representable (#t #yt: Type0) (r: rep t yt) (m: mheap) : prop =
  well_formed m /\ r.size_ok m.size /\              // well formed, of a legal size
  (forall (o: nat). is_block m o ==> wz_of m o >= 1) /\  // every block has a field
  (forall (w: nat). field_word m w ==> r.storable (m.body w)) /\  // every field word storable
  canonical m                                       // zeros outside fields, no header past the end
```

`canonical`, `Rep.fst:109-111`

```fstar
let canonical (m: mheap) : prop =
  (forall (o: nat). o >= m.size ==> m.hd o == None) /\  // no header past the end
  (forall (w: nat). ~(field_word m w) ==> m.body w == VInt 0)  // every non-field word is 0
```

### `faithful_young`, `Rep.fst:152-158`

```fstar
let faithful_young (#t #yt: Type0) (r: rep t yt) : prop =
  (forall (m: mheap) (y: yt). r.yrepr m y ==>
     r.ysize_ok m.size /\ reads_model (r.ysize y) (r.yhd y) (r.yread y) m) /\  // nursery reads are the model's
  (forall (n: nat). yinit_ok r n) /\                // the empty nursery is right
  (forall (y: yt) (sz: size_t) (tag: tag_t) (vs: list value). yalloc_ok r y sz tag vs) /\  // young allocation is the model's
  (forall (y: yt) (o i: nat) (v: value). ywrite_ok r y o i v) /\  // young writes are the model's
  (forall (y: yt). yreset_ok r y)                   // the reset after a minor GC empties the nursery
```

`storable_all`, `Rep.fst:133-134`

```fstar
let storable_all (#t #yt: Type0) (r: rep t yt) (vs: list value) : prop =
  forall (v: value). L.memP v vs ==> r.storable v   // every value in the list is storable
```

`yinit_ok`, `Rep.fst:136-137`

```fstar
let yinit_ok (#t #yt: Type0) (r: rep t yt) (n: nat) : prop =
  r.ysize_ok n ==> r.yrepr (empty_heap n) (r.yinit n)  // at a legal size, the initial nursery represents the empty heap
```

`yalloc_ok`, `Rep.fst:139-143`

```fstar
let yalloc_ok (#t #yt: Type0) (r: rep t yt) (y: yt) (sz: size_t) (tag: tag_t) (vs: list value) : prop =
  forall (m: mheap). r.yrepr m y /\ tag <> infix_tag /\ L.length vs == sz /\ storable_all r vs ==>  // for a legal request
  (match r.yalloc y sz tag vs with
   | Some (o, y') -> young_free m o sz /\ r.yrepr (young_alloc m o sz tag vs) y'  // success: o was free, result is the model's allocation
   | None -> sz > r.ymax \/ ~(exists (o: nat). young_free m o sz))  // failure only if too big or no room
```

`ywrite_ok`, `Rep.fst:145-147`

```fstar
let ywrite_ok (#t #yt: Type0) (r: rep t yt) (y: yt) (o i: nat) (v: value) : prop =
  forall (m: mheap). r.yrepr m y /\ is_block m o /\ i < wz_of m o /\ r.storable v ==>  // a legal young write
  r.yrepr (set_field m o i v) (r.ywrite y o i v)    // is the model's set_field
```

`yreset_ok`, `Rep.fst:149-150`

```fstar
let yreset_ok (#t #yt: Type0) (r: rep t yt) (y: yt) : prop =
  forall (m: mheap). r.yrepr m y ==> r.yrepr (empty_heap m.size) (r.yreset y)  // reset gives the empty nursery of the same size
```

---

## 2. `allocator_ok`

`GC.Spec.Top.Iface.fst:204-210`

```fstar
let allocator_ok (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) : prop =
  (forall n. init_at r a n) /\                      // the initial heap is right
  (forall st h h'. free_hd_at r a st h h') /\       // free/in-use is read from headers only
  alloc_ok r a /\                                   // every allocation meets its contract
  (forall ph h st h'. inv_frame_at r a ph h st h') /\  // program writes and recolouring keep inv
  (forall h st. inv_start_at a h st) /\             // inv Idle gives inv Marking
  (forall ph h st. free_white_at r a ph h st)       // free blocks are never dark; blue means free
```

### `init_at`, `Iface.fst:142-149`

```fstar
let init_post (#t: Type0) (#k: sweep_kind) (a: allocator t k) (n: nat) (h: t) (st: a.state) (m: mheap)
  : prop =
  m.size == n /\ well_formed m /\ a.inv Idle h st /\ (forall (o: nat). in_use a st h m o == false)  // size n, well formed, inv Idle, nothing in use

let init_at (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) (n: nat) : prop =
  r.size_ok n ==>                                   // at a legal size
  (let (h, st) = a.init n in some_repr r h (init_post a n h st))  // the initial heap has a model meeting init_post
```

### `free_hd_at`, `Iface.fst:196-202`

```fstar
let free_hd_m (#t: Type0) (#k: sweep_kind) (a: allocator t k) (st: a.state) (h h': t) (m m': mheap) : prop =
  m'.size == m.size /\ (forall (x: nat). m'.hd x == m.hd x) ==>  // same size and same headers
  (forall (o: nat). a.free st h' o == a.free st h o)  // give the same free/in-use answer

let free_hd_at (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) (st: a.state) (h h': t)
  : prop =
  forall_repr2 r h h' (free_hd_m a st h h')         // for every pair of models
```

### `alloc_ok` and `alloc_at`, `Iface.fst:101-140`

```fstar
let sound_value (#t: Type0) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress) (st: a.state)
    (h: t) (m: mheap) (v: value) : prop =
  match v with
  | VPtr (Major b) -> exists (x: nat). resolve m b == Some x /\ live_target a ph st h m x  // a major pointer resolves to a usable block
  | _ -> True                                       // anything else is fine

let alloc_pre (#t: Type0) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress) (h: t) (st: a.state)
    (tag: tag_t) (m: mheap) : prop =
  a.inv ph h st /\ well_formed m /\ tag <> infix_tag  // inv holds, heap well formed, not an infix tag

let alloc_post (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress)
    (h: t) (st: a.state) (sz: size_t) (tag: tag_t) (h': t) (st': a.state) (res: result) (m m': mheap)
  : prop =
  match res with
  | NoRoom -> h' == h /\ st' == st /\ a.room ph st h sz == false  // failure changes nothing and only when no room
  | Ok o ->
    a.room ph st h sz == true /\                    // success only when room
    m'.size == m.size /\                            // size unchanged
    is_block m' o /\ m'.hd o == Some ({ wz = sz; tag = tag; col = colour_at k ph o }) /\  // new block: size, tag, phase colour
    (forall (w: nat). covers m' o w ==> free_word a st h m w) /\  // its words were free
    (forall (x: nat). in_use a st' h' m' x <==> (in_use a st h m x \/ x == o)) /\  // only o comes into use
    (forall (x: nat). in_use a st h m x ==> same_block m m' x) /\  // other in-use blocks unchanged
    well_formed m' /\                               // still well formed
    (forall (vs: list value) (h'': t).
       L.length vs == sz /\ (scannable tag ==> (forall (v: value). L.memP v vs ==> sound_value a ph st h m v)) /\
       r.repr (fill m' o vs) h'' ==> a.inv ph h'' st')  // after a Fill with sound values, inv holds again

let alloc_at (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress)
    (h: t) (st: a.state) (sz: size_t) (tag: tag_t) : prop =
  let (h', st', res) = a.alloc ph h st sz tag in
  lifted r (alloc_pre a ph h st tag) h h' (alloc_post r a ph h st sz tag h' st' res)  // alloc_pre gives alloc_post on the concrete heaps

let alloc_ok (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) : prop =
  forall ph h st sz tag. alloc_at r a ph h st sz tag  // in every phase, heap, state and request
```

### `inv_frame_at`, `Iface.fst:156-176`

```fstar
let inv_frame_rel (#t: Type0) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress) (st: a.state)
    (h: t) (m m': mheap) : prop =
  m'.size == m.size /\                              // size unchanged
  (forall (o: nat). is_block m' o == is_block m o) /\  // same blocks
  (forall (o: nat). wz_of m' o == wz_of m o /\ tag_of m' o == tag_of m o) /\  // same sizes and tags
  (forall (o: nat). col_of m' o =!= col_of m o ==> in_use a st h m o /\ Marking? ph /\ dark (col_of m' o)) /\  // colours change only to dark, on in-use blocks, while marking
  (forall (w: nat). m'.body w =!= m.body w ==>      // a changed word is
     (exists (o: nat). live_target a ph st h m o /\ o < w /\ w <= o + wz_of m o /\  // a field of a usable block
        tag_of m o <> closure_tag /\                // not a closure
        (scannable (tag_of m o) ==> sound_value a ph st h m' (m'.body w))))  // and holds a sound value if scannable

let inv_frame_m (#t: Type0) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress) (h: t) (st: a.state)
    (h': t) (m m': mheap) : prop =
  a.inv ph h st /\ inv_frame_rel a ph st h m m' ==>  // inv before, and only such changes
  a.inv ph h' st /\ (forall (o: nat). a.free st h' o == a.free st h o)  // give inv after, and the same free answers

let inv_frame_at (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress)
    (h: t) (st: a.state) (h': t) : prop =
  forall_repr2 r h h' (inv_frame_m a ph h st h')    // for every pair of models
```

### `inv_start_at`, `Iface.fst:179-180`

```fstar
let inv_start_at (#t: Type0) (#k: sweep_kind) (a: allocator t k) (h: t) (st: a.state) : prop =
  a.inv Idle h st ==> a.inv Marking h st            // starting a cycle keeps inv
```

### `free_white_at`, `Iface.fst:184-192`

```fstar
let free_white_m (#t: Type0) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress) (h: t) (st: a.state)
    (m: mheap) : prop =
  a.inv ph h st ==>                                 // when inv holds
  (forall (o: nat). is_block m o ==>
     (a.free st h o == true ==> not (dark (col_of m o))) /\ (col_of m o == Blue ==> a.free st h o == true))  // free is not grey or black; blue is free

let free_white_at (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress)
    (h: t) (st: a.state) : prop =
  forall_repr r h (free_white_m a ph h st)          // for every model
```

---

## 3. `nontrivial`

`Run.fst:457-463`

```fstar
let room_complete (c: comps) : prop =
  forall (sty: style) (n ny: nat) (es: list event) (i: nat).
    run_ok c sty n ny es /\ i <= L.length es ==>    // at every point of every allowed run
    (let x = at c n ny es i in
     forall (sz: size_t). c.fits x.ph x.ast x.w.cmaj sz ==> c.a.room x.ph x.ast x.w.cmaj sz == true)  // capacity holds implies room holds

let nontrivial (c: comps) : prop = fits_init c.r c.a c.fits /\ room_complete c  // capacity is satisfiable, and complete for room
```

### `fits_init`, `Iface.fst:223-225`

```fstar
let fits_init (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) (fits: capacity t k a.state)
  : prop =
  exists (n: nat) (sz: size_t). r.size_ok n /\ (let (h, st) = a.init n in fits Idle st h sz)  // some legal initial heap fits some request
```

The type of `fits` is `capacity`, `Iface.fst:219-220`:

```fstar
let capacity (t: Type0) (k: sweep_kind) (state: Type0) =
  phase k.progress -> state -> t -> size_t -> prop  // a per-allocator "enough free space" condition
```

---

## 4. `sweep_ok`

`Iface.fst:320-323`

```fstar
let sweep_ok (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (#a: allocator t k) (s: sweep t k a) : prop =
  (forall h st. sweep_start_at r s h st) /\         // the hand-over is right
  (forall p h st. sweep_step_at r s p h st) /\      // every sweep step is right
  (forall p h st. sweep_done_at r s p h st)         // a finished sweep is right
```

Helpers, `Iface.fst:239-257`:

```fstar
let no_grey (h: mheap) : prop = forall (o: nat). is_block h o ==> col_of h o <> Grey  // no grey block

let region (k: sweep_kind) (p p': k.progress) (o: nat) : bool =
  k.unswept p o && not (k.unswept p' o)             // swept by this step

let swept_white (#t: Type0) (#k: sweep_kind) (a: allocator t k) (st: a.state) (h: t) (m: mheap)
    (p p': k.progress) (o: nat) : GTot bool =
  in_use a st h m o && region k p p' o && col_of m o = White  // in use, in the region, white: what the step frees

let dark_closed (m: mheap) : prop =
  forall (o i a x: nat). is_block m o /\ dark (col_of m o) /\ ptr_field m o i /\ field m o i == VPtr (Major a) /\
    resolve m a == Some x ==> col_of m x =!= White  // no dark block points to a white one
```

### `sweep_start_at`, `Iface.fst:259-269`

```fstar
let sweep_start_m (#t: Type0) (#k: sweep_kind) (#a: allocator t k) (s: sweep t k a) (h: t) (st: a.state)
    (m: mheap) : prop =
  a.inv Marking h st /\ well_formed m /\ no_grey m /\ dark_closed m ==>  // mark done and safe
  (let (p, st') = s.start h st in
   a.inv (Sweeping p) h st' /\                      // inv for the sweep
   (forall (o: nat). a.free st' h o == a.free st h o) /\       (* frees nothing *)
   (forall (o: nat). in_use a st h m o ==> k.unswept p o == true))  // every in-use block yet to sweep

let sweep_start_at (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (#a: allocator t k) (s: sweep t k a)
    (h: t) (st: a.state) : prop =
  forall_repr r h (sweep_start_m s h st)            // for every model
```

### `sweep_step_at`, `Iface.fst:272-307`

```fstar
let swept_words (#t: Type0) (#k: sweep_kind) (a: allocator t k) (st: a.state) (h: t) (m: mheap)
    (p p': k.progress) (o: nat) : GTot nat =
  if swept_white a st h m p p' o then wz_of m o + 1 else 0  // words freed at block o

let sweep_step_pre (#t: Type0) (#k: sweep_kind) (#a: allocator t k) (s: sweep t k a) (p: k.progress)
    (h: t) (st: a.state) (m: mheap) : prop =
  a.inv (Sweeping p) h st /\ well_formed m /\ no_grey m /\ s.done p == false  // sweeping, well formed, no grey, not done

let sweep_step_post (#t: Type0) (#k: sweep_kind) (a: allocator t k) (p: k.progress) (h: t) (st: a.state)
    (p': k.progress) (h': t) (st': a.state) (res: step_result) (m m': mheap) : prop =
  (* unswept only shrinks, and strictly: the measure decreases *)
  (forall (o: nat). k.unswept p' o ==> k.unswept p o) /\  // unswept only shrinks
  (exists (o: nat). o < m.size /\ region k p p' o) /\  // and strictly
  m'.size == m.size /\                              // size unchanged
  (* white becomes free *)
  (forall (o: nat). swept_white a st h m p p' o ==>
     in_use a st' h' m' o == false /\ (forall (w: nat). covers m o w ==> free_word a st' h' m' w)) /\  // white in region: freed, words free
  (* black becomes white, contents unchanged *)
  (forall (o: nat). in_use a st h m o /\ region k p p' o /\ col_of m o == Black ==>
     in_use a st' h' m' o /\ col_of m' o == White /\ same_contents m m' o) /\  // black in region: stays, turns white, same contents
  (* outside the region unchanged *)
  (forall (o: nat). in_use a st h m o /\ not (region k p p' o) ==>
     in_use a st' h' m' o /\ same_block m m' o) /\  // outside the region: untouched
  (* nothing comes into use, nothing free leaves it *)
  (forall (o: nat). in_use a st' h' m' o ==> in_use a st h m o) /\  // nothing new in use
  (forall (w: nat). free_word a st h m w ==> free_word a st' h' m' w) /\  // free stays free
  (* freed_words moves exactly those words from pending to free *)
  (forall (w: nat). free_word a st' h' m' w ==>
     free_word a st h m w \/ (exists (o: nat). covers m o w /\ swept_white a st h m p p' o)) /\  // newly free words are from swept white blocks
  res.freed_words == sum m.size (swept_words a st h m p p') /\  // reported count is exact
  a.inv (Sweeping p') h' st' /\ well_formed m'      // inv and well-formedness again

let sweep_step_at (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (#a: allocator t k) (s: sweep t k a)
    (p: k.progress) (h: t) (st: a.state) : prop =
  let (p', h', st', res) = s.step p h st in
  lifted r (sweep_step_pre s p h st) h h' (sweep_step_post a p h st p' h' st' res)  // pre gives post on the concrete heaps
```

### `sweep_done_at`, `Iface.fst:309-318`

```fstar
let sweep_done_m (#t: Type0) (#k: sweep_kind) (#a: allocator t k) (s: sweep t k a) (p: k.progress) (h: t)
    (st: a.state) (m: mheap) : prop =
  a.inv (Sweeping p) h st /\ well_formed m /\ s.done p == true ==>  // sweep reports done
  a.inv Idle h st /\                                // inv Idle
  (forall (o: nat). in_use a st h m o ==> k.unswept p o == false) /\     (* pending empty *)
  (forall (o: nat). is_block m o ==> not (dark (col_of m o)))  // nothing grey or black

let sweep_done_at (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (#a: allocator t k) (s: sweep t k a)
    (p: k.progress) (h: t) (st: a.state) : prop =
  forall_repr r h (sweep_done_m s p h st)           // for every model
```

---

## 5. `mark_ok`

`Iface.fst:555-556`

```fstar
let mark_ok (#t #yt: Type0) (r: rep t yt) (mk: mark t yt) : prop =
  (forall w. mark_start_at r mk w) /\ (forall h ms mv. mark_move_at r mk h ms mv)  // the start and every move are right
```

### `mark_start_at`, `Iface.fst:452-468`

```fstar
let no_dark (h: mheap) : prop = forall (o: nat). is_block h o ==> not (dark (col_of h o))  // nothing grey or black

let mark_start_pre (w: world) : prop =
  well_formed w.maj /\ no_dark w.maj /\             // well formed, nothing dark
  (forall (o: nat). reachable w o ==> is_block w.maj o /\ col_of w.maj o == White)  // reachable blocks exist and are white

let mark_start_post (w: world) (m': mheap) : prop =
  colours_only w.maj m' /\ darken_only w.maj m' /\  // only colours change, only to dark
  (forall (o: nat). outside_ref w o ==> dark (col_of m' o)) /\  // every root target is dark
  tricolour m' (reachable w) (fun _ -> False)       // tricolour holds for snapshot = reachable

let mark_start_m (#t #yt: Type0) (r: rep t yt) (mk: mark t yt) (cw: cworld t yt) (w: world) : prop =
  mark_start_pre w ==> (exists (m': mheap). r.repr m' (mk.mstart cw) /\ mark_start_post w m')  // pre gives a model of the result meeting post

let mark_start_at (#t #yt: Type0) (r: rep t yt) (mk: mark t yt) (cw: cworld t yt) : prop =
  forall_views r cw (mark_start_m r mk cw)          // for every model world
```

`darken_only`, `Iface.fst:449-450`

```fstar
let darken_only (h h': mheap) : prop =
  forall (o: nat). col_of h' o =!= col_of h o ==> is_block h o /\ dark (col_of h' o)  // a colour change is to grey or black, on a block
```

### `mark_move_at`, `Iface.fst:531-538`

```fstar
let mark_move_m (#t #yt: Type0) (r: rep t yt) (mk: mark t yt) (h: t) (ms: mk.mstate) (mv: move) (m: mheap)
  : prop =
  well_formed m /\ move_ok m (mk.mscan ms) mv ==>   // a move the model allows
  (let (h', ms') = mk.mmove h ms mv in
   mk.mscan ms' == move_scan (mk.mscan ms) mv /\ r.repr (move_heap m (mk.mscan ms) mv) h')  // gives the model's scan and the model's heap

let mark_move_at (#t #yt: Type0) (r: rep t yt) (mk: mark t yt) (h: t) (ms: mk.mstate) (mv: move) : prop =
  forall_repr r h (mark_move_m r mk h ms mv)        // for every model
```

The model's moves (`move_ok`, `move_heap`, `move_scan`) are at `Iface.fst:498-520`. They are not copied here.

### `moves_at`, `Iface.fst:541-545`

`mark_ok` does not mention it. `hyps_at` (`ESlice`) uses it, and
`Run.moves_at_ok` (`Run.fst:483-487`) derives it from `components_ok`.

```fstar
let rec moves_at (#t #yt: Type0) (r: rep t yt) (mk: mark t yt) (h: t) (ms: mk.mstate) (mvs: list move)
  : Tot prop (decreases mvs) =
  match mvs with
  | [] -> True                                      // no moves, nothing required
  | mv :: tl -> mark_move_at r mk h ms mv /\ (let (h1, ms1) = mk.mmove h ms mv in moves_at r mk h1 ms1 tl)  // this move right, then the rest from its result
```

---

## 6. `minor_ok`

`Iface.fst:694-695`

```fstar
let minor_ok (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (#a: allocator t k) (n: minor t yt k a) : prop =
  forall ph st w. minor_at r n ph st w              // every minor collection meets its contract
```

### `minor_at`, `Iface.fst:572-692`

```fstar
let fwdv (y: mheap) (fwd: nat -> option nat) (v: value) : value =
  match v with
  | VPtr (Young a) ->
    (match resolve y a with
     | Some o -> (match fwd o with Some c -> VPtr (Major (c + (a - o))) | None -> v)  // a promoted young pointer goes to its copy, same offset
     | None -> v)
  | _ -> v                                          // anything else unchanged

let fwd_field (src: mheap) (o i: nat) (y: mheap) (fwd: nat -> option nat) : value =
  if scannable (tag_of src o) then fwdv y fwd (field src o i) else field src o i  // forward scannable fields; no-scan bytes kept

let rem_covers (#t: Type0) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress) (st: a.state) (h: t)
    (w: world) : prop =
  forall (o i b: nat). live_target a ph st h w.maj o /\ ptr_field w.maj o i /\ field w.maj o i == VPtr (Young b) ==>
    L.memP (o, i) w.rem                             // every old-to-young pointer in a usable block is remembered

let some_heap (#t #yt: Type0) (r: rep t yt) (m: mheap) : GTot (option t) =
  if FStar.IndefiniteDescription.strong_excluded_middle (exists (h: t). r.repr m h)
  then Some (FStar.IndefiniteDescription.indefinite_description_ghost t (fun h -> r.repr m h))  // a concrete heap m represents
  else None

let some_model (#t #yt: Type0) (r: rep t yt) (h: t) : GTot (option mheap) =
  if FStar.IndefiniteDescription.strong_excluded_middle (exists (m: mheap). r.repr m h)
  then Some (FStar.IndefiniteDescription.indefinite_description_ghost mheap (fun m -> r.repr m h))  // a model of h
  else None

let rec alloc_fold (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress)
    (h: t) (st: a.state) (y: mheap) (ys: list nat) : GTot (option (t & a.state)) (decreases ys) =
  match ys with
  | [] -> Some (h, st)                              // all promoted
  | o :: tl ->
    if wz_of y o >= 1 && tag_of y o <> infix_tag then
      (let (h', st', res) = a.alloc ph h st (wz_of y o) (tag_of y o) in  // allocate a copy of o
       match res with
       | NoRoom -> None                             // the allocator refused
       | Ok c ->
         (match some_model r h' with
          | None -> None
          | Some m' ->
            (match some_heap r (fill m' c (fields_of y o)) with  // fill the copy with o's fields
             | None -> None
             | Some h'' -> alloc_fold r a ph h'' st' y tl)))  // and continue
    else None                                       // a block that cannot be copied

let oor_justified (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress)
    (st: a.state) (cw: cworld t yt) (w: world) : prop =
  exists (ys: list nat). L.noRepeats ys /\          // some order of distinct
    (forall (o: nat). L.memP o ys ==> is_block w.yng o /\ minor_live w o) /\  // live young blocks
    alloc_fold r a ph cw.cmaj st w.yng ys == None   // makes the allocator refuse

let young_sound (#t: Type0) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress) (st: a.state)
    (h: t) (w: world) : prop =
  forall (y i b: nat). ptr_field w.yng y i /\ field w.yng y i == VPtr (Major b) ==>
    sound_value a ph st h w.maj (VPtr (Major b))    // nursery's major pointers point to usable blocks

let follow_at (y: mheap) (a: nat) : prop =
  (exists (o: nat). covers y o a /\ o < a) /\ Some? (infix_hdr (y.body a)) ==> Some? (resolve y a)  // a field word that looks like an infix header resolves

let young_follow_ok (y: mheap) : prop =
  forall (o i a: nat). ptr_field y o i /\ field y o i == VPtr (Young a) ==> follow_at y a  // every young-to-young pointer is safe to follow

let minor_pre (#t: Type0) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress) (st: a.state)
    (h: t) (w: world) : prop =
  a.inv ph h st /\ well_formed w.maj /\ young_ok w.yng /\ rem_covers a ph st h w /\ young_sound a ph st h w /\  // inv, heaps ok, remembered set complete, nursery sound
  young_follow_ok w.yng                             // young pointers safe to follow

let minor_post_done (#t: Type0) (#k: sweep_kind) (a: allocator t k) (ph: phase k.progress) (st: a.state)
    (hc: t) (w: world) (hc': t) (st': a.state) (roots': list value) (fwd: nat -> option nat) (h': mheap)
  : prop =
  let h = w.maj in
  let y = w.yng in
  h'.size == h.size /\                              // size unchanged
  (* exactly the young objects reachable from roots and remembered slots, each once *)
  (forall (o: nat). Some? (fwd o) <==> (is_block y o /\ minor_live w o)) /\  // promoted iff live young block
  (forall (o1 o2 c: nat). fwd o1 == Some c /\ fwd o2 == Some c ==> o1 == o2) /\  // one copy per object
  (* the copies: on free words, in use, colour by colour_at, fields forwarded *)
  (forall (o c: nat). fwd o == Some c ==>
     (forall (w': nat). covers h' c w' ==> free_word a st hc h w') /\  // copy placed on free words
     h'.hd c == Some ({ wz = wz_of y o; tag = tag_of y o; col = colour_at k ph c }) /\  // same size and tag, phase colour
     (forall (i: nat). i < wz_of y o ==> field h' c i == fwd_field y o i y fwd)) /\  // fields forwarded
  (forall (x: nat). in_use a st' hc' h' x <==> (in_use a st hc h x \/ (exists (o: nat). fwd o == Some x))) /\  // in use = old in use plus copies
  (* other in-use objects keep their header; those the program may use have
     their young pointers rewritten (G37: the sweep frees the others) *)
  (forall (x: nat). in_use a st hc h x ==>
     h'.hd x == h.hd x /\                           // old blocks keep their header
     (live_target a ph st hc h x ==> (forall (i: nat). i < wz_of h x ==> field h' x i == fwd_field h x i y fwd))) /\  // usable old blocks get forwarded fields
  roots' == L.map (fwdv y fwd) w.roots /\           // roots forwarded
  a.inv ph hc' st' /\ well_formed h'                // inv and well-formedness again

let minor_m (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (#a: allocator t k) (n: minor t yt k a)
    (ph: phase k.progress) (st: a.state) (cw: cworld t yt) (w: world) : prop =
  minor_pre a ph st cw.cmaj w ==>                   // under minor_pre
  (match n.collect ph st cw with
   | OutOfRoom -> oor_justified r a ph st cw w      // out of room only when justified
   | Done hc' st' roots' fwd ->
     exists (h': mheap). r.repr h' hc' /\ minor_post_done a ph st cw.cmaj w hc' st' roots' fwd h')  // done: the result has a model meeting post

let minor_at (#t #yt: Type0) (r: rep t yt) (#k: sweep_kind) (#a: allocator t k) (n: minor t yt k a)
    (ph: phase k.progress) (st: a.state) (cw: cworld t yt) : prop =
  forall_views r cw (minor_m r n ph st cw)          // for every model world
```

---

## 7. `barrier_ok`

`Iface.fst:753-755`

```fstar
let barrier_ok (#t #yt: Type0) (r: rep t yt) (b: barrier t) : prop =
  (forall marking h rem o i v. barrier_write_at r b marking h rem o i v) /\  // every major write, marking or not
  (forall h rem o vs. barrier_init_at r b h rem o vs)  // every Fill of a new major block
```

### `barrier_write_at`, `Iface.fst:709-738`

```fstar
let darkened (h h': mheap) (t: option nat) : prop =
  forall (x: nat). col_of h' x == (if Some x = t && col_of h x = White then Grey else col_of h x)  // only t may change, white to grey

let old_target (h: mheap) (o i: nat) : option nat =
  if ptr_field h o i then
    (match field h o i with VPtr (Major a) -> resolve h a | _ -> None)  // the block the old field value points to
  else None

let young_slot (h: mheap) (o i: nat) (v: value) : bool =
  is_block h o && scannable (tag_of h o) && VPtr? v && Young? (VPtr?._0 v)  // storing a young pointer into a scannable major block

let write_pre (o i: nat) (v: value) (sv: bool) (h: mheap) : prop =
  is_block h o /\ i < wz_of h o /\ sv == true       // a real field, a storable value

let write_post (marking: bool) (rem rem': list slot) (o i: nat) (v: value) (h h': mheap) : prop =
  h'.size == h.size /\                              // size unchanged
  (forall (x: nat). is_block h' x == is_block h x /\ wz_of h' x == wz_of h x /\ tag_of h' x == tag_of h x) /\  // blocks, sizes, tags unchanged
  (* every other word unchanged (G49, design doc §16.2) *)
  (forall (w: nat). h'.body w == (if w = o + 1 + i then v else h.body w)) /\  // only the written word changes, to v
  (* while marking the overwritten value is darkened; otherwise no colour changes *)
  darkened h h' (if marking then old_target h o i else None) /\  // marking: old target greyed if white; else no colour change
  (* every old-to-young pointer written is remembered *)
  (forall (sl: slot). L.memP sl rem ==> L.memP sl rem') /\  // remembered set only grows
  (young_slot h o i v ==> L.memP (o, i) rem')       // an old-to-young store is remembered

let barrier_write_at (#t #yt: Type0) (r: rep t yt) (b: barrier t) (marking: bool) (hc: t) (rem: list slot)
    (o i: nat) (v: value) : prop =
  let (hc', rem') = b.bwrite marking hc rem o i v in
  lifted r (write_pre o i v (r.storable v)) hc hc' (write_post marking rem rem' o i v)  // pre gives post on the concrete heaps
```

### `barrier_init_at`, `Iface.fst:741-751`

```fstar
let binit_m (#t #yt: Type0) (r: rep t yt) (b: barrier t) (hc: t) (rem: list slot) (o: nat) (vs: list value)
    (h: mheap) : prop =
  is_block h o /\ L.length vs == wz_of h o /\ storable_all r vs ==>  // a real block, the right number of storable values
  (let (hc', rem') = b.binit hc rem o vs in
   r.repr (fill h o vs) hc' /\                      // the result is the model's Fill
   (forall (sl: slot). L.memP sl rem ==> L.memP sl rem') /\  // remembered set only grows
   (forall (i: nat). i < L.length vs /\ young_slot h o i (L.index vs i) ==> L.memP (o, i) rem'))  // every young pointer filled in is remembered

let barrier_init_at (#t #yt: Type0) (r: rep t yt) (b: barrier t) (hc: t) (rem: list slot) (o: nat)
    (vs: list value) : prop =
  forall_repr r hc (binit_m r b hc rem o vs)        // for every model
```

---

## 8. Where the young-heap hypotheses come from

All four are defined in `GC.Spec.Top.Rep.fst` and are conjuncts of
`faithful_young` (`Rep.fst:152-158`). That makes them part of `faithful`
(`Rep.fst:160-161`), the first conjunct of `components_ok`.

| Hypothesis | Definition | Conjunct of `faithful_young` | Used in |
|---|---|---|---|
| `yinit_ok` | `Rep.fst:136-137` | `(forall (n: nat). yinit_ok r n)`, `Rep.fst:155` | `run_hyps` (`Run.fst:277`), `rinv_init` |
| `yalloc_ok` | `Rep.fst:139-143` | `(forall … yalloc_ok r y sz tag vs)`, `Rep.fst:156` | `hyps_at` `EYoungAlloc` (`Run.fst:259`) |
| `ywrite_ok` | `Rep.fst:145-147` | `(forall … ywrite_ok r y o i v)`, `Rep.fst:157` | `hyps_at` `EWrite (Young …)` (`Run.fst:263`) |
| `yreset_ok` | `Rep.fst:149-150` | `(forall (y: yt). yreset_ok r y)`, `Rep.fst:158` | `hyps_at` `EMinor` (`Run.fst:265`) |

## Not opened

These helpers are named above but their definitions were not read for this
note:

- `in_use`, `free_word`, `live_target` and `colour_at` are in `Iface.fst`
  (lines 78, 82, 92 and 58). They were read earlier in the same session.
- `same_block` and `same_contents` were not read. Their meanings in the
  comments are taken from their names and the source comments next to them.
- These were not read; their meanings in the comments come from the source
  comments next to them or from their names:
  - `young_free`, `young_alloc`, `set_field` and `empty_heap`;
  - `well_formed`, `young_ok`, `field_word`, `covers` and `fill`;
  - `fields_of`, `infix_hdr`, `colours_only`, `outside_ref` and `sum`.
- `tricolour` is at `Iface.fst:391-395` and `minor_live` at
  `GC.Spec.Top.Heap.fst:183-191`. Neither is copied here.
