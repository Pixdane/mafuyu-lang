(** Task-local [World] snapshots: globals, method slots, open-dispatch tables, nominal
    type descriptors, instance descriptors and persisted state roots.

    A [World] is immutable once published; hot reload builds a fresh candidate and
    atomically swaps it only after every root migrated. Dispatch caches are per-world so a
    cached handler can never leak across a reload. *)

module D = Decision_ir

(** Process-wide monotonic counter backing both lazy node identities during migration and
    the sequence used by safepoints. Never reset on rollback. *)
let safepoint_seq = Atomic.make 1

let fresh_safepoint_id () = Atomic.fetch_and_add safepoint_seq 1

type type_meta = {
  type_stamp : int;
  type_name : string;
  type_origin : string;
  type_visibility : Core_ast.visibility;
  type_kind : Types.kind;
  type_layout : Kind.nominal_layout;
  type_fields : (string * Types.t) list;
  type_constructors : (string * Types.t) list;
  type_newtype_rhs : Types.t option;
  type_persistable : bool;
  mutable type_auto_structural : bool;
}

type instance_meta = {
  instance_head : Types.t;
  instance_premises : Types.constraint_ list;
  instance_factory : string * string;
  instance_trait : string;
  instance_arity : int;
}

type dispatch_state = {
  tables : (int, D.dispatch_entry list) Hashtbl.t;
  primary :
    (int, (int * int array * D.global * Value.value array) option Atomic.t) Hashtbl.t;
  composite : (int, (string, D.global * Value.value array) Hashtbl.t) Hashtbl.t;
  rcon : (int, (string, D.global * Value.value array) Hashtbl.t) Hashtbl.t;
  world_id : int;
}

type t = {
  id : int;
  globals : (string * string, Value.value) Hashtbl.t;
  method_slots : (string, Value.value) Hashtbl.t;
  dispatch : dispatch_state;
  types : (int, type_meta) Hashtbl.t;
  mutable instances : instance_meta list;
  roots : (string, Value.TypeRep.t * Value.value) Hashtbl.t;
}

let next_world = Atomic.make 0

let create () =
  {
    id = Atomic.fetch_and_add next_world 1;
    globals = Hashtbl.create 128;
    method_slots = Hashtbl.create 64;
    dispatch =
      {
        tables = Hashtbl.create 16;
        primary = Hashtbl.create 16;
        composite = Hashtbl.create 16;
        rcon = Hashtbl.create 16;
        world_id = Atomic.fetch_and_add next_world 1;
      };
    types = Hashtbl.create 64;
    instances = [];
    roots = Hashtbl.create 8;
  }

let global t key = Hashtbl.find_opt t.globals key
let bind_global t key value = Hashtbl.replace t.globals key value
let method_slot t key = Hashtbl.find_opt t.method_slots key
let bind_method_slot t key value = Hashtbl.replace t.method_slots key value
let find_type t stamp = Hashtbl.find_opt t.types stamp
let add_type t meta = Hashtbl.replace t.types meta.type_stamp meta
let roots t = t.roots
let register_root t ~name ~typ value = Hashtbl.replace t.roots name (typ, value)

let root_list t =
  Hashtbl.fold (fun name (typ, value) acc -> (name, typ, value) :: acc) t.roots []

(* -------------------------------------------------------------------------- *)
(* Open dispatch: node matching and partial order                             *)
(* -------------------------------------------------------------------------- *)

let rec type_pattern_vars pattern =
  match pattern with
  | D.TP_var index -> index + 1
  | D.TP_con _ -> 0
  | D.TP_app (left, right) -> max (type_pattern_vars left) (type_pattern_vars right)
  | D.TP_row_type fields ->
      List.fold_left
        (fun count (_, field) -> max count (type_pattern_vars field))
        0 fields
  | D.TP_row_proto elements ->
      List.fold_left
        (fun count element -> max count (type_pattern_vars element))
        0 elements

let node_vars node =
  List.fold_left (fun count pattern -> max count (type_pattern_vars pattern)) 0 node

(** Match a node tuple against runtime type representations, binding each canonical
    variable index to the representation it denotes. *)
let rec match_type_pattern pattern rep bindings =
  match pattern with
  | D.TP_var index -> (
      match bindings.(index) with
      | Some bound -> Value.TypeRep.equal (Value.as_typerep "open dispatch" bound) rep
      | None ->
          bindings.(index) <- Some (Value.VTypeRep rep);
          true
    )
  | D.TP_con (stamp, _) -> (
      match Value.TypeRep.desc rep with
      | Value.TypeRep.RCon constructor -> constructor.stamp = stamp
      | _ -> false
    )
  | D.TP_app (head, argument) -> (
      match Value.TypeRep.desc rep with
      | Value.TypeRep.RApp (actual_head, actual_argument) ->
          match_type_pattern head actual_head bindings
          && match_type_pattern argument actual_argument bindings
      | _ -> false
    )
  | D.TP_row_type fields -> (
      match Value.TypeRep.desc rep with
      | Value.TypeRep.RRowType actual ->
          List.length fields = Array.length actual
          && List.for_all2
               (fun (label, field) (actual_label, actual_rep) ->
                 String.equal label actual_label
                 && match_type_pattern field actual_rep bindings
               )
               fields (Array.to_list actual)
      | _ -> false
    )
  | D.TP_row_proto elements -> (
      match Value.TypeRep.desc rep with
      | Value.TypeRep.RRowProto actual ->
          let patterns = Array.of_list elements in
          let count = Array.length patterns in
          if count <> Array.length actual then false
          else
            let used = Array.make count false in
            let rec place index =
              if index = count then true
              else
                let rec find candidate =
                  if candidate = count then false
                  else if
                    (not used.(candidate))
                    && match_ground_pattern patterns.(index) actual.(candidate)
                  then begin
                    used.(candidate) <- true;
                    if place (index + 1) then true
                    else begin
                      used.(candidate) <- false;
                      find (candidate + 1)
                    end
                  end
                  else find (candidate + 1)
                in
                find 0
            in
            place 0
      | _ -> false
    )

and match_ground_pattern pattern rep =
  match pattern with
  | D.TP_var _ -> false
  | D.TP_con _ -> match_type_pattern pattern rep [||]
  | D.TP_app _ -> match_type_pattern pattern rep [||]
  | D.TP_row_type fields -> match_type_pattern (D.TP_row_type fields) rep [||]
  | D.TP_row_proto elements -> match_type_pattern (D.TP_row_proto elements) rep [||]

let match_node node reps =
  let bindings = Array.make (node_vars node) None in
  let rec check node index =
    if index = List.length node then true
    else
      match_type_pattern (List.nth node index) reps.(index) bindings
      && check node (index + 1)
  in
  if List.length node <> Array.length reps || not (check node 0) then None
  else
    Some
      (Array.map
         (fun binding -> match binding with Some value -> value | None -> Value.VUnit)
         bindings
      )

let rec ground_equal_pattern left right =
  match (left, right) with
  | D.TP_var left, D.TP_var right -> left = right
  | D.TP_con (left_stamp, _), D.TP_con (right_stamp, _) -> left_stamp = right_stamp
  | D.TP_app (left_head, left_argument), D.TP_app (right_head, right_argument) ->
      ground_equal_pattern left_head right_head
      && ground_equal_pattern left_argument right_argument
  | D.TP_row_type left, D.TP_row_type right ->
      List.length left = List.length right
      && List.for_all2
           (fun (left_label, left_field) (right_label, right_field) ->
             String.equal left_label right_label
             && ground_equal_pattern left_field right_field
           )
           left right
  | D.TP_row_proto left, D.TP_row_proto right ->
      List.length left = List.length right
      && List.for_all2 ground_equal_pattern left right
  | _ -> false

(** [pattern_subsumes specific general bindings]: does [specific] instantiate [general]?
    [bindings] holds the values already assigned to [general]'s variables. *)
let rec pattern_subsumes specific general bindings =
  match general with
  | D.TP_var index -> (
      match bindings.(index) with
      | Some bound -> ground_equal_pattern bound specific
      | None ->
          bindings.(index) <- Some specific;
          true
    )
  | D.TP_con (general_stamp, _) -> (
      match specific with D.TP_con (stamp, _) -> stamp = general_stamp | _ -> false
    )
  | D.TP_app (general_head, general_argument) -> (
      match specific with
      | D.TP_app (head, argument) ->
          pattern_subsumes head general_head bindings
          && pattern_subsumes argument general_argument bindings
      | _ -> false
    )
  | D.TP_row_type fields -> (
      match specific with
      | D.TP_row_type actual ->
          List.length fields = List.length actual
          && List.for_all2
               (fun (label, field) (actual_label, actual_field) ->
                 String.equal label actual_label
                 && pattern_subsumes actual_field field bindings
               )
               actual fields
      | _ -> false
    )
  | D.TP_row_proto elements -> (
      match specific with
      | D.TP_row_proto actual ->
          List.length elements = List.length actual
          && List.for_all2
               (fun actual element -> ground_equal_pattern element actual)
               actual elements
      | _ -> false
    )

let node_subsumes specific general =
  if List.length specific <> List.length general then false
  else
    let bindings = Array.make (node_vars general) None in
    List.for_all2
      (fun specific general -> pattern_subsumes specific general bindings)
      specific general

let strictly_more_specific candidate other =
  node_subsumes candidate other && not (node_subsumes other candidate)

let ids_key ids = String.concat "," (Array.to_list (Array.map string_of_int ids))

let all_zero_arg_rcon reps =
  Array.for_all
    (fun rep ->
      match Value.TypeRep.desc rep with Value.TypeRep.RCon _ -> true | _ -> false
    )
    reps

let rcon_key reps =
  Array.map
    (fun rep ->
      match Value.TypeRep.desc rep with
      | Value.TypeRep.RCon constructor -> constructor.stamp
      | _ -> assert false
    )
    reps

let world_counter = Atomic.make 0
let new_world_id () = Atomic.fetch_and_add world_counter 1

let node_equal left right =
  List.length left = List.length right && List.for_all2 ground_equal_pattern left right

let make_dispatch_state world_id =
  {
    tables = Hashtbl.create 16;
    primary = Hashtbl.create 16;
    composite = Hashtbl.create 16;
    rcon = Hashtbl.create 16;
    world_id;
  }

let register_dispatch_entries state ~id entries =
  let current = Option.value (Hashtbl.find_opt state.tables id) ~default:[] in
  let effective =
    List.fold_left
      (fun entries (entry : D.dispatch_entry) ->
        match
          List.find_opt
            (fun (candidate : D.dispatch_entry) -> node_equal candidate.node entry.node)
            entries
        with
        | None -> entries @ [ entry ]
        | Some existing ->
            if entry.override && not existing.override then
              List.map
                (fun (candidate : D.dispatch_entry) ->
                  if node_equal candidate.node entry.node then entry else candidate
                )
                entries
            else entries
      )
      current entries
  in
  Hashtbl.replace state.tables id effective

let secondary_key reps =
  if all_zero_arg_rcon reps then `Rcon (ids_key (rcon_key reps))
  else `Composite (ids_key (Array.map Value.TypeRep.id reps))

let dispatch_entry state _span id reps =
  let ids = Array.map Value.TypeRep.id reps in
  let primary_cell =
    match Hashtbl.find_opt state.primary id with
    | Some cell -> cell
    | None ->
        let cell = Atomic.make None in
        Hashtbl.add state.primary id cell;
        cell
  in
  match Atomic.get primary_cell with
  | Some (world_id, cached_ids, handler, locals)
    when world_id = state.world_id && cached_ids = ids ->
      (handler, locals)
  | _ -> (
      let secondary =
        match secondary_key reps with
        | `Rcon key ->
            let table =
              match Hashtbl.find_opt state.rcon id with
              | Some table -> table
              | None ->
                  let table = Hashtbl.create 64 in
                  Hashtbl.add state.rcon id table;
                  table
            in
            `Lookup (table, key)
        | `Composite key ->
            let table =
              match Hashtbl.find_opt state.composite id with
              | Some table -> table
              | None ->
                  let table = Hashtbl.create 64 in
                  Hashtbl.add state.composite id table;
                  table
            in
            if Hashtbl.length table > 4096 then Hashtbl.reset table;
            `Lookup (table, key)
      in
      let remember handler locals =
        Atomic.set primary_cell (Some (state.world_id, ids, handler, locals));
        match secondary with
        | `Lookup (table, key) -> Hashtbl.replace table key (handler, locals)
      in
      match secondary with
      | `Lookup (table, key) -> (
          match Hashtbl.find_opt table key with
          | Some (handler, locals) ->
              Atomic.set primary_cell (Some (state.world_id, ids, handler, locals));
              (handler, locals)
          | None -> (
              let entries =
                match Hashtbl.find_opt state.tables id with
                | Some entries -> entries
                | None ->
                    raise (Value.Error (Printf.sprintf "unknown dispatch table %d" id))
              in
              let matches =
                List.filter_map
                  (fun (entry : D.dispatch_entry) ->
                    match match_node entry.node reps with
                    | Some locals -> Some (entry.node, entry.handler, locals)
                    | None -> None
                  )
                  entries
              in
              let rec choose = function
                | [] -> None
                | (node, handler, locals) :: rest ->
                    if
                      List.exists
                        (fun (other, _, _) -> strictly_more_specific other node)
                        matches
                    then choose rest
                    else Some (node, handler, locals)
              in
              match choose matches with
              | None ->
                  raise
                    (Value.Error
                       "open dispatch found no matching type node; the static closure \
                        check should have rejected this program"
                    )
              | Some (_, handler, locals) ->
                  remember handler locals;
                  (handler, locals)
            )
        )
    )
