(* The remembered set of weak keys (caml_ephe_ref_table) must keep forcing
   minor collections.

   Weak.set of a young key into a (major) weak array records the slot in
   caml_ephe_ref_table.  When the table reaches its threshold, 4.14 raises
   the table's limit to its end and requests a minor collection; the
   collection empties the table and puts the limit back at the threshold
   (minor_gc.c, clear_table).  If the limit is not put back, the next time the
   table fills it is grown instead and no minor collection is requested.

   Each round below allocates one young block and sets it as the key of more
   slots of a weak array than the threshold allows, with no other
   allocation (the option is allocated once per round), so it should cross
   the threshold and get a minor collection every round.  Output is identical
   under stock and verified runtimes. *)

let () =
  let threshold = (Gc.get ()).Gc.minor_heap_size / 8 in
  let k = threshold + threshold / 2 in
  let w = Weak.create k in
  let rounds = 100 in
  let before = (Gc.quick_stat ()).Gc.minor_collections in
  for r = 1 to rounds do
    let s = Some (ref r) in
    for i = 0 to k - 1 do Weak.set w i s done;
    for i = 0 to k - 1 do Weak.set w i None done
  done;
  let minors = (Gc.quick_stat ()).Gc.minor_collections - before in
  if minors >= rounds / 2 then print_endline "ephe_ref_table_limit: ok"
  else begin
    Printf.printf "ephe_ref_table_limit: FAIL: %d minor collections in %d rounds\n" minors rounds;
    exit 1
  end
