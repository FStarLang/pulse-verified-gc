(* weak_arrays.ml -- weak arrays (OCaml 4.14's ephemerons without data) under
 * the verified GC, stop-the-world (VERGC_MAJOR=stw, the default).
 *
 * A weak array is a major block of Abstract_tag whose fields the collector
 * never scans; the verified collector instead
 *   - after every minor collection, gives each key slot that held a nursery
 *     value (Caml_state->ephe_ref_table) the promoted copy of its target, or
 *     empties it if the target was not promoted (GC.Gen.Impl.Ephe
 *     fix_young_keys), and
 *   - when marking ends, empties every key naming an unmarked block and
 *     unlinks the unmarked weak arrays from caml_ephe_list_head
 *     (clean_ephemerons).
 *
 * Differential against stock: every line printed is a fact both collectors
 * must agree on (values reachable only from weak arrays are gone after
 * Gc.full_major; values reachable otherwise are still there, intact).
 *
 *   F1  a weak hash set (Weak.Make) whose keys are young when added and
 *       survive many minor collections, kept alive by a strong list -- the
 *       shape of the hash-consing table of issue #43 (zdd): before the young
 *       keys were rewritten, a key kept its stale nursery address and the
 *       next lookup read a dead nursery block.
 *   F2  a major key reachable only from a weak array is emptied by a full
 *       collection; one reachable otherwise is kept.
 *   F3  a young key reachable only from a weak array is emptied by the minor
 *       collection that does not promote it (4.14 does the same).
 *   F4  many weak arrays become garbage and are unlinked; the survivors stay
 *       usable (Weak.blit, Weak.fill, Weak.get_copy, Weak.check).
 *   F5  a key that is an interior (infix) pointer into a young closure
 *       block: `g` of `let rec f .. and g ..`, kept alive through `f` only.
 *       The minor collection promotes the block (through f); the key must
 *       become the promoted block plus g's offset, not be emptied (nothing
 *       forwards g's own address, only its closure's).
 *   F6  no explicit collections: weak arrays live while the program
 *       allocates enough for minor and major collections to happen on their
 *       own; keys held strongly elsewhere stay intact throughout.
 *   F7  keys that are not heap blocks: immediates, and a string literal
 *       (static data in native code, outside both heaps); never emptied.
 *   F8  Weak.get_copy of an infix key: the copy is callable and computes
 *       what the original does.
 *)

let section name = Printf.printf "== %s\n%!" name

(* ---- F1: hash-consing with young keys ---- *)

type node = { id : int; lo : node option; hi : node option; payload : int array }

module H = Weak.Make (struct
  type t = node
  let equal a b = a.id = b.id
  let hash a = Hashtbl.hash a.id
end)

let f1 () =
  section "F1 weak hash set, young keys across minor collections";
  let tbl = H.create 16 in
  let keep = ref [] in
  let mk id lo hi = { id; lo; hi; payload = Array.make 4 id } in
  for round = 0 to 199 do
    for k = 0 to 99 do
      let id = round * 100 + k in
      (* a node points only at kept nodes, so the others are reachable
         from the set alone *)
      let lo = match !keep with x :: _ -> Some x | [] -> None in
      let n = H.merge tbl (mk id lo None) in
      if k mod 2 = 0 then keep := n :: !keep
    done;
    (* garbage to push the nursery along, so minor collections happen while
       the set holds young keys *)
    for _ = 0 to 199 do ignore (Sys.opaque_identity (Array.make 20 round)) done;
    if round mod 10 = 0 then Gc.minor ()
  done;
  (* every kept node is still in the set, physically, with its fields *)
  let ok = ref 0 and bad = ref 0 in
  List.iter (fun n ->
      match H.find_opt tbl n with
      | Some m when m == n && m.payload.(3) = n.id -> incr ok
      | _ -> incr bad)
    !keep;
  Printf.printf "kept found %d, missing or wrong %d\n%!" !ok !bad;
  Gc.full_major ();
  let ok = ref 0 and bad = ref 0 in
  List.iter (fun n ->
      match H.find_opt tbl n with
      | Some m when m == n && m.payload.(0) = n.id -> incr ok
      | _ -> incr bad)
    !keep;
  Printf.printf "after full_major: kept found %d, missing or wrong %d\n%!" !ok !bad;
  (* the unkept half is gone: the set holds exactly the kept nodes *)
  Printf.printf "set count = kept: %b\n%!" (H.count tbl = List.length !keep)

(* ---- F2: major keys at a full collection ---- *)

let[@inline never] fill_major w n =
  let live = Array.make n [||] in
  for i = 0 to n - 1 do
    let v = Array.make 8 i in
    Weak.set w i (Some v);
    if i mod 3 = 0 then live.(i) <- v
  done;
  Gc.minor ();  (* promote them: the keys are major now *)
  live

let f2 () =
  section "F2 major keys at a full collection";
  let n = 3000 in
  let w = Weak.create n in
  let live = fill_major w n in
  Gc.full_major ();
  let set = ref 0 and right = ref 0 in
  for i = 0 to n - 1 do
    match Weak.get w i with
    | Some v -> incr set; if i mod 3 = 0 && v == live.(i) && v.(7) = i then incr right
    | None -> ()
  done;
  Printf.printf "set %d (expected %d), live and intact %d\n%!" !set ((n + 2) / 3) !right;
  ignore (Sys.opaque_identity live)

(* ---- F3: young keys at a minor collection ---- *)

let[@inline never] fill_young w n =
  let live = Array.make n [||] in
  for i = 0 to n - 1 do
    let v = Array.make 2 i in
    Weak.set w i (Some v);
    if i mod 2 = 0 then live.(i) <- v
  done;
  live

let f3 () =
  section "F3 young keys at a minor collection";
  let n = 200 in
  let w = Weak.create n in
  let live = fill_young w n in
  Gc.minor ();
  let set = ref 0 and right = ref 0 in
  for i = 0 to n - 1 do
    match Weak.get w i with
    | Some v -> incr set; if i mod 2 = 0 && v == live.(i) && v.(1) = i then incr right
    | None -> ()
  done;
  Printf.printf "set %d (expected %d), live and intact %d\n%!" !set (n / 2) !right;
  ignore (Sys.opaque_identity live)

(* ---- F4: dead weak arrays, and the other operations ---- *)

let f4 () =
  section "F4 dead weak arrays are unlinked; blit, fill, get_copy, check";
  let keep = Array.init 50 (fun i -> let w = Weak.create 4 in Weak.set w 0 (Some (ref i)); w) in
  let anchors = Array.init 50 (fun i -> ref (1000 + i)) in
  for round = 1 to 20 do
    for _ = 1 to 500 do
      let w = Weak.create 3 in
      Weak.set w 1 (Some (ref round));
      ignore (Sys.opaque_identity w)
    done;
    Array.iteri (fun i w -> Weak.set w 1 (Some anchors.(i))) keep;
    if round mod 5 = 0 then Gc.full_major () else Gc.minor ()
  done;
  let alive1 = ref 0 in
  Array.iteri (fun i w ->
      match Weak.get w 1 with Some r when r == anchors.(i) -> incr alive1 | _ -> ())
    keep;
  Printf.printf "anchored keys alive %d\n%!" !alive1;
  let dst = Weak.create 60 in
  Weak.blit keep.(3) 0 dst 10 4;
  Weak.fill dst 20 5 (Some anchors.(7));
  let filled = ref 0 in
  for i = 20 to 24 do if Weak.check dst i then incr filled done;
  Printf.printf "blit slot 11 is anchor 3: %b, filled %d\n%!"
    (match Weak.get dst 11 with Some r -> r == anchors.(3) | None -> false) !filled;
  (match Weak.get_copy dst 20 with
   | Some r -> Printf.printf "get_copy %d, a copy: %b\n%!" !r (r != anchors.(7))
   | None -> print_endline "get_copy: none");
  Gc.full_major ();
  Printf.printf "after full_major, slot 20 still anchor 7: %b\n%!"
    (match Weak.get dst 20 with Some r -> r == anchors.(7) | None -> false);
  ignore (Sys.opaque_identity anchors)

(* ---- F5: an infix key into a young closure ---- *)

let[@inline never] make_pair k =
  let rec f n = if n = 0 then k else g (n - 1) + 1
  and g n = if n = 0 then 2 * k else f (n - 1) + 1 in
  (f, g)

let f5 () =
  section "F5 infix key into a young closure, kept through its sibling";
  let n = 20 in
  let w = Weak.create n in
  let fs = Array.make n (fun (_: int) -> 0) in
  for i = 0 to n - 1 do
    let (f, g) = make_pair i in
    fs.(i) <- f;                       (* strong: f only *)
    Weak.set w i (Some g)              (* weak: g, an infix pointer *)
  done;
  Gc.minor ();
  let ok = ref 0 in
  for i = 0 to n - 1 do
    match Weak.get w i with
    | Some g -> if g 0 = 2 * i && g 3 = fs.(i) 2 + 1 then incr ok
    | None -> ()
  done;
  Printf.printf "after minor: %d of %d infix keys kept and callable\n%!" !ok n;
  Gc.full_major ();
  let ok = ref 0 in
  for i = 0 to n - 1 do
    match Weak.get w i with
    | Some g -> if g 0 = 2 * i then incr ok
    | None -> ()
  done;
  Printf.printf "after full_major: %d of %d\n%!" !ok n;
  ignore (Sys.opaque_identity fs)

(* ---- F6: collections on their own ---- *)

let f6 () =
  section "F6 collections triggered by allocation, not by Gc calls";
  let n = 2000 in
  let w = Weak.create n in
  let held = Array.init n (fun i -> if i mod 2 = 0 then Some (ref i) else None) in
  for i = 0 to n - 1 do
    match held.(i) with
    | Some r -> Weak.set w i (Some r)
    | None -> Weak.set w i (Some (ref i))   (* reachable only from w *)
  done;
  let before = Gc.quick_stat () in
  let sink = ref [] in
  let bad = ref 0 in
  for round = 1 to 200 do
    (* enough allocation for minor collections every round and major
       cycles over the run, with a little kept so promotion happens *)
    for j = 1 to 5000 do
      let b = Array.make 8 j in
      if j mod 500 = 0 then sink := b :: !sink
    done;
    if List.length !sink > 1000 then sink := [];
    for i = 0 to n - 1 do
      match held.(i), Weak.get w i with
      | Some r, Some r' -> if r != r' || !r' <> i then incr bad
      | Some _, None -> incr bad
      | None, Some r' -> if !r' <> i then incr bad
      | None, None -> ()
    done;
    ignore round
  done;
  let after = Gc.quick_stat () in
  Printf.printf "held keys intact: %b
" (!bad = 0);
  Printf.printf "collections happened: %b
%!"
    (after.Gc.minor_collections > before.Gc.minor_collections
     && after.Gc.major_collections > before.Gc.major_collections);
  ignore (Sys.opaque_identity held)

(* ---- F7: keys that are not heap blocks ---- *)

let f7 () =
  section "F7 immediate and static keys";
  let wi : int Weak.t = Weak.create 3 in
  Weak.set wi 0 (Some 42);
  Weak.set wi 1 (Some 0);
  Weak.set wi 2 (Some (-1));
  let ws : string Weak.t = Weak.create 1 in
  Weak.set ws 0 (Some "a string literal");
  Gc.minor (); Gc.full_major (); Gc.full_major ();
  let show = function Some v -> string_of_int v | None -> "none" in
  Printf.printf "immediates: %s %s %s\n" (show (Weak.get wi 0)) (show (Weak.get wi 1))
    (show (Weak.get wi 2));
  Printf.printf "literal: %s\n%!"
    (match Weak.get ws 0 with Some s -> s | None -> "none")

(* ---- F8: Weak.get_copy of an infix key ---- *)

let f8 () =
  section "F8 get_copy of an infix key";
  let n = 10 in
  let w = Weak.create n in
  let fs = Array.make n (fun (_: int) -> 0) in
  for i = 0 to n - 1 do
    let (f, g) = make_pair i in
    fs.(i) <- f;
    Weak.set w i (Some g)
  done;
  let check () =
    let ok = ref 0 in
    for i = 0 to n - 1 do
      match Weak.get_copy w i with
      | Some g' -> if g' 0 = 2 * i && g' 3 = fs.(i) 2 + 1 then incr ok
      | None -> ()
    done;
    !ok
  in
  let young = check () in
  Gc.minor ();
  let promoted = check () in
  Gc.full_major ();
  Printf.printf "copies callable: young %d, promoted %d, after full_major %d (of %d)\n%!"
    young promoted (check ()) n;
  ignore (Sys.opaque_identity fs)

let () =
  f1 (); f2 (); f3 (); f4 (); f5 (); f6 (); f7 (); f8 ();
  print_endline "weak_arrays: done"
