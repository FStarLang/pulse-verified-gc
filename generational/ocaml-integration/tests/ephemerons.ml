(* ephemerons.ml -- ephemerons with data (OCaml 4.14's Ephemeron) under the
 * verified GC, stop-the-world (VERGC_MAJOR=stw, the default).
 *
 * An ephemeron is a major block of Abstract_tag: field 0 links it into
 * caml_ephe_list_head, field 1 is the data, the keys follow.  The collector
 * never scans it; instead
 *   - when nothing is grey, it darkens the data of every live ephemeron none
 *     of whose keys names an unmarked block, and marks on, until a pass
 *     darkens nothing (GC.Gen.Impl.Ephe ephe_mark_slice);
 *   - when marking ends, it empties every key naming an unmarked block, and
 *     the data of an ephemeron one of whose keys it emptied
 *     (clean_ephemerons);
 *   - after every minor collection, the young keys and data get their
 *     promoted copies, and the data of an ephemeron whose young key was not
 *     promoted is emptied (fix_young_keys, release_young_data).
 *
 * Differential against stock: every line printed is a fact both collectors
 * must agree on.
 *
 *   E1  data reachable only from an ephemeron whose key is alive: kept, with
 *       its contents, across minor and full collections (young key and data,
 *       then promoted, then major).
 *   E2  a key dies: the data is emptied with it -- a young key by the minor
 *       collection, a major one by the full collection.
 *   E3  a two-key ephemeron (K2), one key young: the data lives while both
 *       keys do, and goes when the young one dies.
 *   E4  the data refers to the key (the key reachable only through its own
 *       data): both are emptied by a full collection (looked at only after
 *       one: under the verified GC a young key reachable only from its own
 *       young data survives the minor collection, OCAML_INTEGRATION.md).
 *   E5  chains: the data of one ephemeron is the key of the next; only the
 *       first key is alive, so the whole chain is kept (the passes run to a
 *       fixpoint); once it dies, the whole chain goes.
 *   E6  a weak hash table with data (Ephemeron.K1.Make): half the keys kept
 *       alive; after a full collection exactly those bindings are found,
 *       with their values.
 *   E7  an n-key ephemeron (Kn, five keys, two of them young): the data lives
 *       while every key does and goes when any one dies, whichever it is;
 *       Ephemeron.Kn.Make finds exactly the bindings whose keys are all kept.
 *)

[@@@alert "-old_ephemeron_api"]

let section name = Printf.printf "== %s\n%!" name

let opt_sum = function
  | None -> "none"
  | Some a -> string_of_int (Array.fold_left ( + ) 0 a)

let opt_key = function None -> "none" | Some (r : int ref) -> string_of_int !r

(* ---- E1 ---- *)

let e1 () =
  section "E1 data kept by a live key";
  let keys = Array.init 64 (fun i -> ref i) in
  let ephs =
    Array.map
      (fun k ->
        let e = Ephemeron.K1.create () in
        Ephemeron.K1.set_key e k;
        Ephemeron.K1.set_data e (Array.make 16 !k);
        e)
      keys
  in
  let report when_ =
    let ok = ref 0 in
    Array.iteri
      (fun i e ->
        match Ephemeron.K1.get_data e with
        | Some a when Array.length a = 16 && Array.for_all (fun x -> x = i) a -> incr ok
        | _ -> ())
      ephs;
    Printf.printf "%s: %d/64 data intact\n%!" when_ !ok
  in
  Gc.minor ();
  report "after minor";
  Gc.full_major ();
  report "after full";
  (* new young data into the now major ephemerons *)
  Array.iteri (fun i e -> Ephemeron.K1.set_data e (Array.make 16 i)) ephs;
  Gc.minor ();
  report "young data, after minor";
  Gc.full_major ();
  Gc.full_major ();
  report "after two full";
  ignore (Sys.opaque_identity keys)

(* ---- E2 ---- *)

let e2 () =
  section "E2 the data goes with its key";
  (* young key, young data, the key unreachable *)
  let e = Ephemeron.K1.create () in
  Ephemeron.K1.set_key e (ref 1);
  Ephemeron.K1.set_data e (Array.make 8 1);
  Gc.minor ();
  Printf.printf "young key dead, after minor: key %s data %s\n%!"
    (opt_key (Ephemeron.K1.get_key e)) (opt_sum (Ephemeron.K1.get_data e));
  (* a major key that dies: held only through `holder` *)
  let holder = [| ref 2 |] in
  let e' = Ephemeron.K1.create () in
  Ephemeron.K1.set_key e' holder.(0);
  Ephemeron.K1.set_data e' (Array.make 8 2);
  Gc.full_major ();
  Printf.printf "key alive, after full: key %s data %s\n%!"
    (opt_key (Ephemeron.K1.get_key e')) (opt_sum (Ephemeron.K1.get_data e'));
  holder.(0) <- ref 0;
  Gc.full_major ();
  Printf.printf "key dead, after full: key %s data %s\n%!"
    (opt_key (Ephemeron.K1.get_key e')) (opt_sum (Ephemeron.K1.get_data e'))

(* ---- E3 ---- *)

let e3 () =
  section "E3 two keys, one young";
  let old_key = ref 10 in
  Gc.full_major ();
  (* old_key is major now *)
  let keep = ref [] in
  let mk young_alive =
    let e = Ephemeron.K2.create () in
    let y = ref 20 in
    if young_alive then keep := y :: !keep;
    Ephemeron.K2.set_key1 e old_key;
    Ephemeron.K2.set_key2 e y;
    Ephemeron.K2.set_data e (Array.make 4 5);
    e
  in
  let alive = mk true and dead = mk false in
  Gc.minor ();
  Printf.printf "after minor: both alive data %s; young dead data %s key2 %s\n%!"
    (opt_sum (Ephemeron.K2.get_data alive)) (opt_sum (Ephemeron.K2.get_data dead))
    (opt_key (Ephemeron.K2.get_key2 dead));
  Gc.full_major ();
  Printf.printf "after full: both alive data %s key1 %s; young dead data %s\n%!"
    (opt_sum (Ephemeron.K2.get_data alive)) (opt_key (Ephemeron.K2.get_key1 alive))
    (opt_sum (Ephemeron.K2.get_data dead));
  keep := [];
  Gc.full_major ();
  Printf.printf "second key dead, after full: data %s key1 %s\n%!"
    (opt_sum (Ephemeron.K2.get_data alive)) (opt_key (Ephemeron.K2.get_key1 alive));
  ignore (Sys.opaque_identity old_key)

(* ---- E4 ---- *)

let e4 () =
  section "E4 the data refers to the key";
  let mk () =
    let k = ref 7 in
    let e = Ephemeron.K1.create () in
    Ephemeron.K1.set_key e k;
    Ephemeron.K1.set_data e (k, Array.make 4 7);
    e
  in
  let es = Array.init 16 (fun _ -> mk ()) in
  Gc.full_major ();
  Gc.full_major ();
  let set = ref 0 and data = ref 0 in
  Array.iter
    (fun e ->
      if Ephemeron.K1.get_key e <> None then incr set;
      if Ephemeron.K1.get_data e <> None then incr data)
    es;
  Printf.printf "after full: %d keys set, %d data set\n%!" !set !data;
  (* the same, the key kept alive: everything stays *)
  let k = ref 8 in
  let e = Ephemeron.K1.create () in
  Ephemeron.K1.set_key e k;
  Ephemeron.K1.set_data e (k, Array.make 4 8);
  Gc.full_major ();
  (match Ephemeron.K1.get_data e with
   | Some (k', a) -> Printf.printf "key alive: data kept, same key %b, sum %d\n%!" (k' == k)
                       (Array.fold_left ( + ) 0 a)
   | None -> print_endline "key alive: data none");
  ignore (Sys.opaque_identity k)

(* ---- E5 ---- *)

(* The chain from the key in holder.(0): the data of e_i is the key of
 * e_{i+1}; nothing else holds the keys after the first. *)
let chain holder n =
  let cur = ref holder.(0) in
  Array.init n (fun i ->
      let e = Ephemeron.K1.create () in
      let next = ref (i + 1) in
      Ephemeron.K1.set_key e !cur;
      Ephemeron.K1.set_data e next;
      cur := next;
      e)

let e5 () =
  section "E5 chains of ephemerons";
  let n = 200 in
  let holder = [| ref 0 |] in
  let es = chain holder n in
  let count () =
    let c = ref 0 in
    Array.iteri
      (fun i e ->
        match Ephemeron.K1.get_data e with
        | Some r when !r = i + 1 -> incr c
        | _ -> ())
      es;
    !c
  in
  Gc.minor ();
  Gc.full_major ();
  Printf.printf "first key alive: %d/%d links kept\n%!" (count ()) n;
  holder.(0) <- ref (-1);
  Gc.full_major ();
  Printf.printf "first key dead: %d/%d links kept\n%!" (count ()) n

(* ---- E6 ---- *)

module T = Ephemeron.K1.Make (struct
  type t = int ref
  let equal a b = !a = !b
  let hash a = Hashtbl.hash !a
end)

let e6 () =
  section "E6 weak hash table with data";
  let t = T.create 64 in
  let kept = ref [] in
  for i = 0 to 999 do
    let k = ref i in
    if i mod 2 = 0 then kept := k :: !kept;
    T.replace t k (string_of_int i)
  done;
  Gc.full_major ();
  let found = ref 0 and right = ref 0 in
  List.iter
    (fun k ->
      match T.find_opt t k with
      | Some v -> incr found; if v = string_of_int !k then incr right
      | None -> ())
    !kept;
  Printf.printf "kept keys: %d found, %d with their value\n%!" !found !right;
  let missing = ref 0 in
  for i = 0 to 999 do
    if i mod 2 = 1 && T.mem t (ref i) then incr missing
  done;
  Printf.printf "dead keys found: %d\n%!" !missing;
  T.clean t;
  Printf.printf "after clean: %d bindings\n%!" (T.length t);
  ignore (Sys.opaque_identity kept)

(* ---- E7 ---- *)

module KnTbl = Ephemeron.Kn.Make (struct
  type t = int ref
  let equal a b = !a = !b
  let hash a = Hashtbl.hash !a
end)

let kn_keep : int ref list ref = ref []

(* Keys 0-2 are major (old_keys), 3-4 young; [die] names the key, if any,
   that is not kept alive: a young one (3) or an old one replaced by a fresh
   major key (2). *)
let[@inline never] kn_make old_keys n die =
  let e = Ephemeron.Kn.create n in
  for i = 0 to n - 1 do
    let k =
      if i < 3 && die <> Some i then old_keys.(i)
      else ref (100 * i)
    in
    if die <> Some i && i >= 3 then kn_keep := k :: !kn_keep;
    Ephemeron.Kn.set_key e i k
  done;
  Ephemeron.Kn.set_data e (Array.make 4 7);
  e

let e7 () =
  section "E7 n keys (Kn)";
  let n = 5 in
  let old_keys = Array.init 3 (fun i -> ref (100 + i)) in
  Gc.full_major ();
  (* old_keys are major now *)
  let alive = kn_make old_keys n None in
  let dead_young = kn_make old_keys n (Some 3) in
  let dead_old = kn_make old_keys n (Some 2) in
  Gc.minor ();
  Printf.printf "after minor: all alive data %s; a young key dead data %s\n%!"
    (opt_sum (Ephemeron.Kn.get_data alive)) (opt_sum (Ephemeron.Kn.get_data dead_young));
  Gc.full_major ();
  Printf.printf "after full: all alive data %s; an old key dead data %s key0 %s\n%!"
    (opt_sum (Ephemeron.Kn.get_data alive)) (opt_sum (Ephemeron.Kn.get_data dead_old))
    (opt_key (Ephemeron.Kn.get_key dead_old 0));
  let t = KnTbl.create 16 in
  let kept = ref [] in
  for i = 0 to 19 do
    let ks = Array.init 3 (fun j -> ref (1000 * i + j)) in
    if i mod 2 = 0 then kept := ks :: !kept;
    KnTbl.add t ks (i * i)
  done;
  Gc.full_major ();
  let found = ref 0 and right = ref 0 in
  List.iter (fun ks ->
      match KnTbl.find_opt t (Array.map (fun k -> ref !k) ks) with
      | Some v -> incr found; if v = (!(ks.(0)) / 1000) * (!(ks.(0)) / 1000) then incr right
      | None -> ())
    !kept;
  Printf.printf "Kn.Make: kept keys found %d of %d, values right %d\n%!"
    !found (List.length !kept) !right;
  ignore (Sys.opaque_identity (old_keys, !kept, !kn_keep))

let () =
  e1 ();
  e2 ();
  e3 ();
  e4 ();
  e5 ();
  e6 ();
  e7 ();
  print_endline "done"
