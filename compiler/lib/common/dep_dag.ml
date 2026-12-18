type t = Symbol.Set.t Symbol.Map.t

let of_dependencies bindings =
  List.fold_left (fun graph (sym, deps) -> Symbol.Map.add sym deps graph) Symbol.Map.empty bindings

let dependencies graph symbol =
  match Symbol.Map.find_opt symbol graph with Some deps -> deps | None -> Symbol.Set.empty

let sccs graph =
  let indices = Hashtbl.create 32 in
  let active = Hashtbl.create 32 in
  let stack = Stack.create () in
  let next = ref 0 and output = ref [] in
  let rec visit sym =
    let index = !next in
    incr next;
    Hashtbl.add indices sym.Symbol.id index;
    Hashtbl.add active sym.id ();
    Stack.push sym stack;
    let low =
      Symbol.Set.fold (fun dep low ->
        if not (Symbol.Map.mem dep graph) then low
        else match Hashtbl.find_opt indices dep.id with
          | None -> min low (visit dep)
          | Some idx when Hashtbl.mem active dep.id -> min low idx
          | Some _ -> low)
        (dependencies graph sym) index
    in
    if low = index then (
      let rec pop acc =
        let member = Stack.pop stack in
        Hashtbl.remove active member.id;
        if Symbol.equal member sym then member :: acc else pop (member :: acc)
      in
      output := pop [] :: !output);
    low
  in
  Symbol.Map.iter (fun sym _ -> if not (Hashtbl.mem indices sym.id) then ignore (visit sym)) graph;
  List.rev !output

let topological (type key) ~compare (bindings : (key * key list) list) =
  let module Keys = Map.Make (struct type t = key let compare = compare end) in
  let graph = List.fold_left (fun graph (key, deps) -> Keys.add key deps graph) Keys.empty bindings in
  let state = ref Keys.empty in
  let sorted = ref [] in
  let rec cycle root suffix = function
    | [] -> suffix
    | x :: _ when compare root x = 0 -> x :: suffix
    | x :: rest -> cycle root (x :: suffix) rest
  in
  let rec visit path key =
    match Keys.find_opt key !state with
    | Some `Done -> Ok ()
    | Some `Active -> Error (cycle key [ key ] path)
    | None ->
        match Keys.find_opt key graph with
        | None -> Ok ()
        | Some deps ->
            state := Keys.add key `Active !state;
            match visit_all (key :: path) deps with
            | Error _ as error -> error
            | Ok () ->
                state := Keys.add key `Done !state;
                sorted := key :: !sorted;
                Ok ()
  and visit_all path = function
    | [] -> Ok ()
    | key :: rest ->
        match visit path key with
        | Error _ as error -> error
        | Ok () -> visit_all path rest
  in
  match visit_all [] (List.map fst bindings) with
  | Error _ as error -> error
  | Ok () -> Ok (List.rev !sorted)
