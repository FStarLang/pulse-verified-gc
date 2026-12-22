(* The remembered set (caml_ref_table) must keep forcing minor collections.

   A store of a young value into a major block records the slot in
   caml_ref_table.  When the table reaches its threshold, 4.14 raises the
   table's limit to its end and requests a minor collection; the collection
   empties the table and puts the limit back at the threshold (minor_gc.c,
   clear_table).  If the limit is not put back, the next time the table fills
   it is grown instead, and no minor collection is requested: a program that
   stores young values into old blocks without allocating much grows the
   table without bound.

   Each round below allocates one young block and stores it into more slots
   of a major array than the threshold allows, so it should cross the
   threshold and get a minor collection every round.  Output is identical
   under stock and verified runtimes. *)

let () =
  let threshold = (Gc.get ()).Gc.minor_heap_size / 8 in
  let k = threshold + threshold / 2 in
  (* Larger than Max_young_wosize: allocated directly in the major heap. *)
  let a : Obj.t array = Array.make (k + 1) (Obj.repr 0) in
  let rounds = 100 in
  let before = (Gc.quick_stat ()).Gc.minor_collections in
  for r = 1 to rounds do
    let y = ref r in
    for i = 0 to k - 1 do a.(i) <- Obj.repr y done;
    for i = 0 to k - 1 do a.(i) <- Obj.repr 0 done
  done;
  let minors = (Gc.quick_stat ()).Gc.minor_collections - before in
  if minors >= rounds / 2 then print_endline "ref_table_limit: ok"
  else begin
    Printf.printf "ref_table_limit: FAIL: %d minor collections in %d rounds\n" minors rounds;
    exit 1
  end
