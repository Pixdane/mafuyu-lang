(* Tarjan, emitting dependencies before their users. Edges name dependencies. *)
let groups dependencies vertices =
  let nodes = Hashtbl.create (List.length vertices) in
  List.iter (fun vertex -> Hashtbl.add nodes vertex (ref None)) vertices;
  let next = ref 0 in
  let pending = Stack.create () in
  let result = ref [] in
  let rec visit vertex cell =
    let index = !next in
    incr next;
    let low = ref index and active = ref true in
    cell := Some (index, low, active);
    Stack.push (vertex, active) pending;
    List.iter
      (fun dependency ->
        match Hashtbl.find_opt nodes dependency with
        | None -> ()
        | Some target -> (
            match !target with
            | None -> low := min !low (visit dependency target)
            | Some (index, _, active) when !active -> low := min !low index
            | Some _ -> ()
          )
      )
      (dependencies vertex);
    ( if !low = index then
        let rec pop acc =
          let node, active = Stack.pop pending in
          active := false;
          let acc = node :: acc in
          if node = vertex then acc else pop acc
        in
        result := pop [] :: !result
    );
    !low
  in
  List.iter
    (fun vertex ->
      let cell = Hashtbl.find nodes vertex in
      if Option.is_none !cell then ignore (visit vertex cell)
    )
    vertices;
  List.rev !result
