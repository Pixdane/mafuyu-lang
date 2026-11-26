(** Layer-1 interpreter for the strictly left-to-right ANF produced by {!Anf}.

    Interpreted tail calls run in a trampoline-shaped loop: every transition replaces the
    machine state instead of calling back into OCaml. Calls that are not in tail position
    push an explicit [K_let] continuation frame, so arbitrary deep non-tail recursion
    consumes heap rather than the native stack.

    Interpreted closures and partially applied runtime constructors are private exceptions
    stored inside [Value.VNative]; a separate dynamic closure table would be observable
    state that the runtime does not have. *)

module D = Decision_ir
module IntMap = Map.Make (Int)

type join = { join_param : D.local option; join_body : Anf.term; join_env : env }

and dispatch_state = {
  tables : (int, D.dispatch_entry list) Hashtbl.t;
  primary :
    (int, (int * int array * D.global * Value.value array) option Atomic.t) Hashtbl.t;
  composite : (int, (string, D.global * Value.value array) Hashtbl.t) Hashtbl.t;
  rcon : (int, (string, D.global * Value.value array) Hashtbl.t) Hashtbl.t;
  world_id : int;
}

and env = {
  globals : (string * string, Value.value) Hashtbl.t;
  slots : (string * string, Value.value option ref) Hashtbl.t;
      (* Dictionary slots allocated before any initializer runs. A slot stays [None]
         only while the module's first initialization step is still in progress. *)
  vars : Value.value IntMap.t;
  rec_vars : (int, Value.value) Hashtbl.t list;
      (* Right-hand sides of a recursive group are evaluated against a shared table so
         every closure in the group sees the complete set of bindings. *)
  memos : (int * (int, Value.value) Hashtbl.t) list;
  joins : (int * join) list;
  dispatch : dispatch_state;
}

type closure = { closure_env : env; parameter : D.local; body : Anf.term }

type constructor_state = {
  constructor : D.constructor;
  remaining : int;
  arguments : Value.value list;
}

type frame =
  | K_let of D.local * Anf.term * env
  | K_memo of int * (int, Value.value) Hashtbl.t
  | K_apply of Span.t * Value.value list
(* Apply the remaining arguments of a dispatch handler on the returned function. *)

type state =
  | Eval of Anf.term * env * frame list
  | Eval_rhs of Span.t * Anf.rhs * env * frame list
  | Bounce of Span.t * Value.value * Value.value * frame list
    (* Defunctionalized application thunk. *)
  | Return of Value.value * frame list

exception Closure of closure
exception Constructor of constructor_state
exception Runtime_error of Span.t * string

let empty_env globals slots dispatch =
  { globals; slots; vars = IntMap.empty; rec_vars = []; memos = []; joins = []; dispatch }

let bind_local env local value = { env with vars = IntMap.add local value env.vars }

let lookup_local env local =
  let rec find_table = function
    | [] -> IntMap.find_opt local env.vars
    | table :: rest -> (
        match Hashtbl.find_opt table local with
        | Some value -> Some value
        | None -> find_table rest
      )
  in
  find_table env.rec_vars

let find_memo_slot env slot =
  let rec find = function
    | [] -> None
    | (candidate, table) :: rest -> if candidate = slot then Some table else find rest
  in
  find env.memos

let find_join env label = List.assoc_opt label env.joins
let runtime_error span message = raise (Runtime_error (span, message))

let protected span thunk =
  try thunk () with
  | Value.Error message -> runtime_error span message
  | Division_by_zero -> runtime_error span "division by zero"
  | Invalid_argument message -> runtime_error span message

(* -------------------------------------------------------------------------- *)
(* Runtime primitives                                                          *)
(* -------------------------------------------------------------------------- *)

let int_binary name operation =
  Value.VFun2
    (fun left right ->
      match (left, right) with
      | Value.VInt left, Value.VInt right -> operation left right
      | _ -> raise (Value.Error (name ^ " expects Int arguments"))
    )

let int_compare name operation =
  int_binary name (fun left right -> Value.VBool (operation left right))

let call2 call fn first second = call (call fn first) second

let bool_result name = function
  | Value.VBool flag -> flag
  | _ -> raise (Value.Error (name ^ " did not return a Bool"))

let string_result name = function
  | Value.VString text -> text
  | _ -> raise (Value.Error (name ^ " did not return a String"))

let int_result name = function
  | Value.VInt number -> number
  | _ -> raise (Value.Error (name ^ " did not return an Int"))

let sign number = if number < 0 then -1 else if number > 0 then 1 else 0

let ordering_sign call convert ordering =
  sign (int_result "ordering converter" (call convert ordering))

let aligned_fields name entries fields =
  if Array.length fields <> Array.length entries then
    raise
      (Value.Error
         (name ^ " received a record whose slots do not match the row dictionary")
      );
  Array.iteri
    (fun index (label, _) ->
      if label <> fst entries.(index) then
        raise
          (Value.Error
             (name ^ " received a record whose slots do not match the row dictionary")
          )
    )
    fields

let record_fields name rowdict record_ =
  let entries = Value.row_dict_entries rowdict in
  match record_ with
  | Value.VRec { fields; _ } ->
      aligned_fields name entries fields;
      (entries, fields)
  | _ -> raise (Value.Error (name ^ " expects Rec values"))

let variant_slot name rowdict value =
  match value with
  | Value.VPolyVar { sym; depth; payload; _ } -> (
      match Value.row_dict_variant_id sym depth rowdict with
      | index, dict -> (index, dict, sym, payload)
      | exception Value.Error message -> raise (Value.Error (name ^ ": " ^ message))
    )
  | _ -> raise (Value.Error (name ^ " expects Variant values"))

let primitives ~print ~call =
  let table = Hashtbl.create 32 in
  let add name value = Hashtbl.add table name value in
  let emit value =
    match value with
    | Value.VString text ->
        print text;
        Value.VUnit
    | _ -> raise (Value.Error "print expects a String")
  in
  add "%print" (Value.VFun1 emit);
  add "%int_add" (int_binary "int addition" (fun a b -> Value.VInt (a + b)));
  add "%int_sub" (int_binary "int subtraction" (fun a b -> Value.VInt (a - b)));
  add "%int_mul" (int_binary "int multiplication" (fun a b -> Value.VInt (a * b)));
  add "%int_div" (int_binary "int division" (fun a b -> Value.VInt (a / b)));
  add "%int_eq" (int_compare "int equality" ( = ));
  add "%int_ne" (int_compare "int inequality" ( <> ));
  add "%int_lt" (int_compare "int comparison" ( < ));
  add "%int_le" (int_compare "int comparison" ( <= ));
  add "%int_gt" (int_compare "int comparison" ( > ));
  add "%int_ge" (int_compare "int comparison" ( >= ));
  add "%int_to_string"
    (Value.VFun1
       (fun value -> Value.VString (string_of_int (int_result "int_to_string" value)))
    );
  add "%bool_to_string"
    (Value.VFun1
       (fun value ->
         match value with
         | Value.VBool flag -> Value.VString (if flag then "true" else "false")
         | _ -> raise (Value.Error "bool_to_string expects a Bool")
       )
    );
  add "%str_concat"
    (Value.VFun2
       (fun left right ->
         Value.VString (string_result "str_concat" left ^ string_result "str_concat" right)
       )
    );
  add "%str_eq"
    (Value.VFun2
       (fun left right ->
         Value.VBool
           (String.equal (string_result "str_eq" left) (string_result "str_eq" right))
       )
    );
  add "%str_cmp"
    (Value.VFun2
       (fun left right ->
         Value.VInt
           (sign
              (String.compare
                 (string_result "str_cmp" left)
                 (string_result "str_cmp" right)
              )
           )
       )
    );
  add "%rec_eq"
    (Value.VFun3
       (fun rowdict left right ->
         let entries, left = record_fields "rec_eq" rowdict left in
         let _, right = record_fields "rec_eq" rowdict right in
         let rec loop index =
           index >= Array.length entries
           ||
           let _, dict = entries.(index) in
           bool_result "Eq.eq"
             (call2 call (Value.dict_method dict 0) (snd left.(index)) (snd right.(index)))
           && loop (index + 1)
         in
         Value.VBool (loop 0)
       )
    );
  add "%variant_eq"
    (Value.VFun3
       (fun rowdict left right ->
         let index_left, dict_left, _, payload_left =
           variant_slot "variant_eq" rowdict left
         in
         let index_right, _, _, payload_right = variant_slot "variant_eq" rowdict right in
         if index_left <> index_right then Value.VBool false
         else
           Value.VBool
             (bool_result "Eq.eq"
                (call2 call (Value.dict_method dict_left 0) payload_left payload_right)
             )
       )
    );
  add "%rec_cmp"
    (Value.VFun4
       (fun rowdict convert left right ->
         let entries, left = record_fields "rec_cmp" rowdict left in
         let _, right = record_fields "rec_cmp" rowdict right in
         let rec loop index =
           if index >= Array.length entries then 0
           else
             let _, dict = entries.(index) in
             let ordering =
               call2 call (Value.dict_method dict 0) (snd left.(index)) (snd right.(index))
             in
             let result = ordering_sign call convert ordering in
             if result <> 0 then result else loop (index + 1)
         in
         Value.VInt (loop 0)
       )
    );
  add "%variant_cmp"
    (Value.VFun4
       (fun rowdict convert left right ->
         let index_left, dict_left, _, payload_left =
           variant_slot "variant_cmp" rowdict left
         in
         let index_right, _, _, payload_right =
           variant_slot "variant_cmp" rowdict right
         in
         if index_left <> index_right then Value.VInt (Int.compare index_left index_right)
         else
           let ordering =
             call2 call (Value.dict_method dict_left 0) payload_left payload_right
           in
           Value.VInt (ordering_sign call convert ordering)
       )
    );
  add "%rec_show"
    (Value.VFun2
       (fun rowdict record_ ->
         let entries, fields = record_fields "rec_show" rowdict record_ in
         let buffer = Buffer.create 64 and visible = ref 0 in
         Buffer.add_string buffer "#{";
         Array.iteri
           (fun index (label, value) ->
             if index = 0 || fst entries.(index) <> fst entries.(index - 1) then begin
               if !visible > 0 then Buffer.add_string buffer ", "
               else Buffer.add_char buffer ' ';
               incr visible;
               Buffer.add_string buffer (Symbol.name_of_id label);
               Buffer.add_string buffer " = ";
               let _, dict = entries.(index) in
               Buffer.add_string buffer
                 (string_result "Show.show" (call (Value.dict_method dict 0) value))
             end
           )
           fields;
         if !visible > 0 then Buffer.add_char buffer ' ';
         Buffer.add_char buffer '}';
         Value.VString (Buffer.contents buffer)
       )
    );
  add "%variant_show"
    (Value.VFun2
       (fun rowdict value ->
         let _, dict, symbol, payload = variant_slot "variant_show" rowdict value in
         let buffer = Buffer.create 32 in
         Buffer.add_char buffer '`';
         Buffer.add_string buffer (Symbol.name_of_id symbol);
         ( match payload with
         | Value.VUnit -> ()
         | payload ->
             Buffer.add_char buffer '(';
             Buffer.add_string buffer
               (string_result "Show.show" (call (Value.dict_method dict 0) payload));
             Buffer.add_char buffer ')'
         );
         Value.VString (Buffer.contents buffer)
       )
    );
  add "%pack"
    (Value.VFun3
       (fun rep dicts payload ->
         let rep = Value.as_typerep "pack" rep in
         Value.any rep (Value.row_dict_entries dicts) payload
       )
    );
  add "%type_id_eq"
    (Value.VFun2
       (fun left right ->
         Value.VBool
           (Value.TypeRep.equal
              (Value.as_typerep "type_id_eq" left)
              (Value.as_typerep "type_id_eq" right)
           )
       )
    );
  add "%type_id_cmp"
    (Value.VFun2
       (fun left right ->
         Value.VInt
           (Value.TypeRep.compare
              (Value.as_typerep "type_id_cmp" left)
              (Value.as_typerep "type_id_cmp" right)
           )
       )
    );
  add "%type_id_show"
    (Value.VFun1
       (fun value ->
         Value.VString (Value.TypeRep.show (Value.as_typerep "type_id_show" value))
       )
    );
  add "%ref_new" (Value.VFun1 (fun value -> Value.VRef (ref value)));
  add "%ref_get"
    (Value.VFun1
       (fun value ->
         match value with
         | Value.VRef cell -> !cell
         | _ -> raise (Value.Error "ref_get expects a Ref")
       )
    );
  add "%ref_set"
    (Value.VFun2
       (fun reference value ->
         match reference with
         | Value.VRef cell ->
             cell := value;
             Value.VUnit
         | _ -> raise (Value.Error "ref_set expects a Ref")
       )
    );
  add "%coerce" (Value.VFun1 Fun.id);
  table

(* -------------------------------------------------------------------------- *)
(* Atoms, rhs values and projections                                          *)
(* -------------------------------------------------------------------------- *)

let literal_equal literal value =
  match (literal, value) with
  | Core_ast.L_unit, Value.VUnit -> true
  | Core_ast.L_bool expected, Value.VBool actual -> expected = actual
  | Core_ast.L_int expected, Value.VInt actual -> (
      try int_of_string expected = actual with Failure _ -> false
    )
  | Core_ast.L_float expected, Value.VFloat actual -> (
      try float_of_string expected = actual with Failure _ -> false
    )
  | Core_ast.L_string expected, Value.VString actual -> String.equal expected actual
  | _ -> false

let truthy span value =
  match value with
  | Value.VBool flag -> flag
  | _ -> runtime_error span "if condition is not Bool"

let test_passes test value =
  match test with
  | D.Literal_is literal -> literal_equal literal value
  | D.Tag_is tag -> (
      match value with Value.VVariant { tag = actual; _ } -> actual = tag | _ -> false
    )
  | D.Poly_is symbol -> Value.poly_matches symbol value
  | D.Typerep_is_con stamp -> (
      match value with
      | Value.VTypeRep rep -> (
          match Value.TypeRep.desc rep with
          | Value.TypeRep.RCon constructor -> constructor.stamp = stamp
          | _ -> false
        )
      | _ -> false
    )
  | D.Typerep_is_app -> (
      match value with
      | Value.VTypeRep rep -> (
          match Value.TypeRep.desc rep with Value.TypeRep.RApp _ -> true | _ -> false
        )
      | _ -> false
    )
  | D.Typerep_is_row_type labels -> (
      match value with
      | Value.VTypeRep rep -> (
          match Value.TypeRep.desc rep with
          | Value.TypeRep.RRowType fields ->
              List.length labels = Array.length fields
              && List.for_all2
                   (fun label (name, _) -> String.equal (Symbol.text label) name)
                   labels (Array.to_list fields)
          | _ -> false
        )
      | _ -> false
    )

let variant_payload span value =
  match value with
  | Value.VVariant { payload; _ }
  | Value.VPolyVar { payload; _ }
  | Value.VAny { payload; _ } ->
      payload
  | _ -> runtime_error span "variant projection on a non-variant value"

let constructor_argument span arity index value =
  match value with
  | Value.VVariant { payload; _ } ->
      if arity = 1 then payload
      else if arity > 1 then
        match payload with
        | Value.VTuple { elems; _ } ->
            if index < 0 || index >= Array.length elems then
              runtime_error span "constructor field index out of bounds"
            else elems.(index)
        | _ -> runtime_error span "multi-field constructor payload is not a tuple"
      else runtime_error span "argument projection on a nullary constructor"
  | _ -> runtime_error span "constructor projection on a non-variant value"

let tuple_item span index value =
  match value with
  | Value.VTuple { elems; _ } ->
      if index < 0 || index >= Array.length elems then
        runtime_error span "tuple field index out of bounds"
      else elems.(index)
  | _ -> runtime_error span "tuple projection on a non-tuple value"

let project span projection value =
  match projection with
  | D.Tuple_item index -> tuple_item span index value
  | D.Field (label, depth) -> protected span (fun () -> Value.field_at value label depth)
  | D.Constructor_arg (arity, index) -> constructor_argument span arity index value
  | D.Payload -> variant_payload span value
  | D.Row_rest labels -> protected span (fun () -> Value.remove_fields value labels)
  | D.Peel label -> protected span (fun () -> Value.peel label value)
  | D.Typerep_app_fun -> protected span (fun () -> Value.typerep_app_fun value)
  | D.Typerep_app_arg -> protected span (fun () -> Value.typerep_app_arg value)
  | D.Typerep_row_item index ->
      protected span (fun () -> Value.typerep_row_item index value)
  | D.Typerep_row_type_field label ->
      protected span (fun () -> Value.typerep_row_type_field label value)
  | D.Typerep_row_type_rest label ->
      protected span (fun () -> Value.typerep_row_type_rest label value)
  | D.Any_rep -> protected span (fun () -> Value.any_rep value)
  | D.Any_dicts -> protected span (fun () -> Value.any_dicts value)
  | D.Any_payload -> protected span (fun () -> Value.any_payload value)
  | D.Typerep_row_proto_remove _ ->
      runtime_error span "protocol row removal is an expression, not a projection"

let negate span value =
  match value with
  | Value.VInt number -> Value.VInt (-number)
  | Value.VFloat number -> Value.VFloat (-.number)
  | _ -> runtime_error span "negation expects Int or Float"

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

let make_dispatch_state () =
  {
    tables = Hashtbl.create 16;
    primary = Hashtbl.create 16;
    composite = Hashtbl.create 16;
    rcon = Hashtbl.create 16;
    world_id = new_world_id ();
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

let dispatch_entry state span id reps =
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
                    runtime_error span (Printf.sprintf "unknown dispatch table %d" id)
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
                  runtime_error span
                    "open dispatch found no matching type node; the static closure check \
                     should have rejected this program"
              | Some (_, handler, locals) ->
                  remember handler locals;
                  (handler, locals)
            )
        )
    )

(* -------------------------------------------------------------------------- *)
(* Trampoline machine                                                          *)
(* -------------------------------------------------------------------------- *)

(* Global values are held in the per-run environment so a closure returned by one run
   can never observe another run's bindings. *)
let rec eval_atom span env atom =
  match atom with
  | Anf.Var (D.Local local) -> (
      match lookup_local env local with
      | Some value -> value
      | None -> runtime_error span (Printf.sprintf "unbound local %d at runtime" local)
    )
  | Anf.Var (D.Global (module_name, name)) -> (
      match Hashtbl.find_opt env.slots (module_name, name) with
      | Some slot -> (
          match !slot with
          | Some value -> value
          | None ->
              runtime_error span
                (Printf.sprintf "dictionary slot %s.%s read before initialization"
                   module_name name
                )
        )
      | None -> (
          match Hashtbl.find_opt env.globals (module_name, name) with
          | Some value -> value
          | None ->
              runtime_error span (Printf.sprintf "unbound global %s.%s" module_name name)
        )
    )
  | Anf.Literal literal -> protected span (fun () -> Value.literal literal)
  | Anf.Constructor constructor ->
      if constructor.arity = 0 then Value.variant constructor.tag Value.VUnit
      else
        Value.VNative
          (Constructor { constructor; remaining = constructor.arity; arguments = [] })
  | Anf.Fun (parameter, body) ->
      Value.VNative (Closure { closure_env = env; parameter; body })

and loop = function
  | Return (value, []) -> value
  | Return (value, K_let (local, body, env) :: rest) ->
      loop (Eval (body, bind_local env local value, rest))
  | Return (value, K_memo (view_slot, table) :: rest) ->
      Hashtbl.replace table view_slot value;
      loop (Return (value, rest))
  | Return (value, K_apply (span, argument :: rest_arguments) :: rest) ->
      loop (Bounce (span, value, argument, K_apply (span, rest_arguments) :: rest))
  | Return (value, K_apply (_, []) :: rest) -> loop (Return (value, rest))
  | Eval (term, env, continuation) -> (
      match term.Anf.node with
      | Anf.Return atom -> loop (Return (eval_atom term.Anf.span env atom, continuation))
      | Anf.Let (local, rhs, body) ->
          loop
            (Eval_rhs (term.Anf.span, rhs, env, K_let (local, body, env) :: continuation))
      | Anf.Let_rec (bindings, body) ->
          let table = Hashtbl.create (List.length bindings) in
          let body_env = { env with rec_vars = table :: env.rec_vars } in
          List.iter
            (fun (local, atom) ->
              match atom with
              | Anf.Fun _ ->
                  Hashtbl.add table local (eval_atom term.Anf.span body_env atom)
              | _ -> runtime_error term.Anf.span "recursive binding is not a function"
            )
            bindings;
          loop (Eval (body, body_env, continuation))
      | Anf.If (condition, then_, else_) ->
          let branch =
            if truthy term.Anf.span (eval_atom term.Anf.span env condition) then then_
            else else_
          in
          loop (Eval (branch, env, continuation))
      | Anf.Test (test, scrutinee, then_, else_) ->
          let value = eval_atom term.Anf.span env scrutinee in
          let branch = if test_passes test value then then_ else else_ in
          loop (Eval (branch, env, continuation))
      | Anf.Tail_call (function_atom, argument_atom) ->
          let fn = eval_atom term.Anf.span env function_atom in
          let argument = eval_atom term.Anf.span env argument_atom in
          loop (Bounce (term.Anf.span, fn, argument, continuation))
      | Anf.Join (label, parameter, body, main) ->
          let join = { join_param = parameter; join_body = body; join_env = env } in
          let join_env = { env with joins = (label, join) :: env.joins } in
          loop (Eval (main, join_env, continuation))
      | Anf.Jump (label, argument) -> (
          match find_join env label with
          | None -> runtime_error term.Anf.span "unknown join label"
          | Some join ->
              let body_env =
                match (join.join_param, argument) with
                | None, None -> join.join_env
                | Some parameter, Some atom ->
                    bind_local join.join_env parameter (eval_atom term.Anf.span env atom)
                | Some _, None ->
                    runtime_error term.Anf.span "parameterized join requires an argument"
                | None, Some _ ->
                    runtime_error term.Anf.span "non-parameterized join got an argument"
              in
              loop (Eval (join.join_body, body_env, continuation))
        )
      | Anf.Memo_scope (slot, body) ->
          let env = { env with memos = (slot, Hashtbl.create 4) :: env.memos } in
          loop (Eval (body, env, continuation))
      | Anf.Fail message -> runtime_error term.Anf.span message
    )
  | Eval_rhs (span, rhs, env, continuation) -> (
      match rhs with
      | Anf.Atom atom -> loop (Return (eval_atom span env atom, continuation))
      | Anf.Dispatch (id, rep_atoms, evidence_atoms, value_atoms) -> (
          let reps =
            Array.of_list
              (List.map
                 (fun atom -> Value.as_typerep "open dispatch" (eval_atom span env atom))
                 rep_atoms
              )
          in
          let evidence = List.map (eval_atom span env) evidence_atoms in
          let values = List.map (eval_atom span env) value_atoms in
          let handler, locals = dispatch_entry env.dispatch span id reps in
          let fn =
            match Hashtbl.find_opt env.globals handler with
            | Some value -> value
            | None ->
                runtime_error span
                  (Printf.sprintf "unbound dispatch handler %s.%s" (fst handler)
                     (snd handler)
                  )
          in
          let arguments = Array.to_list locals @ evidence @ values in
          match arguments with
          | [] -> loop (Return (fn, continuation))
          | first :: rest ->
              loop (Bounce (span, fn, first, K_apply (span, rest) :: continuation))
        )
      | Anf.Tuple atoms ->
          let elems = Array.map (eval_atom span env) atoms in
          loop (Return (Value.tuple elems, continuation))
      | Anf.Array atoms ->
          let elems = Array.map (eval_atom span env) atoms in
          loop (Return (Value.VArray elems, continuation))
      | Anf.Record fields ->
          let entries =
            Array.map (fun (label, atom) -> (label, eval_atom span env atom)) fields
          in
          loop (Return (Value.record entries, continuation))
      | Anf.Row_extend (fields, base) ->
          let entries =
            Array.map (fun (label, atom) -> (label, eval_atom span env atom)) fields
          in
          let base = eval_atom span env base in
          loop
            (Return (protected span (fun () -> Value.extend base entries), continuation))
      | Anf.Row_update (base, fields) ->
          let base = eval_atom span env base in
          let entries =
            Array.map (fun (label, atom) -> (label, eval_atom span env atom)) fields
          in
          loop
            (Return (protected span (fun () -> Value.update base entries), continuation))
      | Anf.Row_remove (base, label) ->
          let base = eval_atom span env base in
          loop (Return (protected span (fun () -> Value.remove base label), continuation))
      | Anf.Make_dict (supers, methods) ->
          (* Methods are already values; supers only become [once_cell] thunks. *)
          let supers =
            Array.map
              (fun super () -> call_value span (eval_atom span env super) Value.VUnit)
              supers
          in
          let methods = Array.map (eval_atom span env) methods in
          loop (Return (Value.make_dict supers methods, continuation))
      | Anf.Make_rec_dict (self, captures, supers, methods) ->
          (* Allocate the self scope, bind every cached capture to its own [once_cell]
             without forcing it, build all member closures against the same scope, then
             publish the flat dictionary. No member or capture body runs here. *)
          let table = Hashtbl.create 8 in
          let inner = { env with rec_vars = table :: env.rec_vars } in
          let closure = function
            | Anf.Fun (parameter, body) ->
                Value.VNative (Closure { closure_env = inner; parameter; body })
            | _ -> runtime_error span "recursive dictionary member is not a closure"
          in
          List.iter
            (fun (slot, atom) ->
              Hashtbl.replace table slot
                (Value.once (fun () -> call_value span (closure atom) Value.VUnit))
            )
            captures;
          let supers =
            Array.of_list
              (List.map (fun atom () -> call_value span (closure atom) Value.VUnit) supers)
          in
          let methods = Array.of_list (List.map closure methods) in
          let dictionary = Value.make_dict supers methods in
          Hashtbl.replace table self dictionary;
          loop (Return (dictionary, continuation))
      | Anf.Dict_super (dict, index) ->
          let dictionary = eval_atom span env dict in
          loop
            (Return
               (protected span (fun () -> Value.dict_super dictionary index), continuation)
            )
      | Anf.Dict_method (dict, index) ->
          let dictionary = eval_atom span env dict in
          loop
            (Return
               ( protected span (fun () -> Value.dict_method dictionary index),
                 continuation
               )
            )
      | Anf.Make_once atom ->
          let fn = eval_atom span env atom in
          let cell = Value.once (fun () -> call_value span fn Value.VUnit) in
          loop (Return (cell, continuation))
      | Anf.Force_once atom ->
          let cell = eval_atom span env atom in
          loop (Return (protected span (fun () -> Value.force_cell cell), continuation))
      | Anf.Row_dict_empty -> loop (Return (Value.row_dict_empty, continuation))
      | Anf.Row_dict_extend (label, field, tail) ->
          let entry = eval_atom span env field in
          let row = eval_atom span env tail in
          loop
            (Return
               ( protected span (fun () -> Value.row_dict_extend label entry row),
                 continuation
               )
            )
      | Anf.Row_dict_super (dict, index) ->
          let row = eval_atom span env dict in
          loop
            (Return
               (protected span (fun () -> Value.row_dict_super index row), continuation)
            )
      | Anf.Row_dict_field (label, dict) ->
          let row = eval_atom span env dict in
          loop
            (Return
               (protected span (fun () -> Value.row_dict_field label row), continuation)
            )
      | Anf.Row_dict_rest (label, dict) ->
          let row = eval_atom span env dict in
          loop
            (Return
               (protected span (fun () -> Value.row_dict_rest label row), continuation)
            )
      | Anf.Typerep_con (stamp, name) ->
          loop (Return (Value.typerep_con stamp name, continuation))
      | Anf.Typerep_app (function_atom, argument_atom) ->
          let function_ = eval_atom span env function_atom in
          let argument = eval_atom span env argument_atom in
          loop
            (Return
               ( protected span (fun () -> Value.typerep_app function_ argument),
                 continuation
               )
            )
      | Anf.Typerep_row_type fields ->
          let fields =
            Array.map
              (fun (label, atom) -> (Symbol.text label, eval_atom span env atom))
              fields
          in
          loop
            (Return
               (protected span (fun () -> Value.typerep_row_type fields), continuation)
            )
      | Anf.Typerep_row_proto elements ->
          let elements = Array.map (eval_atom span env) elements in
          loop
            (Return
               (protected span (fun () -> Value.typerep_row_proto elements), continuation)
            )
      | Anf.Typerep_row_type_extend (label, field_atom, tail_atom) ->
          let field = eval_atom span env field_atom in
          let tail = eval_atom span env tail_atom in
          loop
            (Return
               ( protected span (fun () -> Value.typerep_row_type_extend label field tail),
                 continuation
               )
            )
      | Anf.Typerep_row_proto_extend (proto_atom, tail_atom) ->
          let proto = eval_atom span env proto_atom in
          let tail = eval_atom span env tail_atom in
          loop
            (Return
               ( protected span (fun () -> Value.typerep_row_proto_extend proto tail),
                 continuation
               )
            )
      | Anf.Typerep_same (left_atom, right_atom) ->
          let left = eval_atom span env left_atom in
          let right = eval_atom span env right_atom in
          loop
            (Return
               ( Value.VBool (protected span (fun () -> Value.typerep_same left right)),
                 continuation
               )
            )
      | Anf.Proto_dict_empty -> loop (Return (Value.proto_dict_empty, continuation))
      | Anf.Proto_dict_extend (proto_atom, entry_atom, tail_atom) ->
          let proto = eval_atom span env proto_atom in
          let entry = eval_atom span env entry_atom in
          let tail = eval_atom span env tail_atom in
          loop
            (Return
               ( protected span (fun () ->
                     Value.proto_dict_extend
                       (Value.as_typerep "protocol row extension" proto)
                       entry tail
                 ),
                 continuation
               )
            )
      | Anf.Proto_dict_find (proto_atom, dict_atom) ->
          let proto = eval_atom span env proto_atom in
          let dict = eval_atom span env dict_atom in
          loop
            (Return
               ( protected span (fun () ->
                     Value.proto_dict_find
                       (Value.as_typerep "protocol row lookup" proto)
                       dict
                 ),
                 continuation
               )
            )
      | Anf.Proto_dict_remove (proto_atom, dict_atom) ->
          let proto = eval_atom span env proto_atom in
          let dict = eval_atom span env dict_atom in
          loop
            (Return
               ( protected span (fun () ->
                     Value.proto_dict_remove
                       (Value.as_typerep "protocol row removal" proto)
                       dict
                 ),
                 continuation
               )
            )
      | Anf.Typerep_row_proto_remove (proto_atom, row_atom) ->
          let proto = eval_atom span env proto_atom in
          let row = eval_atom span env row_atom in
          loop
            (Return
               ( protected span (fun () -> Value.typerep_row_proto_remove proto row),
                 continuation
               )
            )
      | Anf.Poly (label, payload) ->
          loop (Return (Value.poly label (eval_atom span env payload), continuation))
      | Anf.Inject (label, payload) ->
          loop (Return (Value.inject label (eval_atom span env payload), continuation))
      | Anf.Project (projection, scrutinee) ->
          let value = eval_atom span env scrutinee in
          loop (Return (project span projection value, continuation))
      | Anf.Neg operand ->
          let value = eval_atom span env operand in
          loop (Return (negate span value, continuation))
      | Anf.Call (function_atom, argument_atom) ->
          let fn = eval_atom span env function_atom in
          let argument = eval_atom span env argument_atom in
          loop (Bounce (span, fn, argument, continuation))
      | Anf.Memo_apply (slot, view_slot, view_global, argument_atom) -> (
          match find_memo_slot env slot with
          | None -> runtime_error span "full view has no enclosing memo scope"
          | Some table -> (
              match Hashtbl.find_opt table view_slot with
              | Some value -> loop (Return (value, continuation))
              | None ->
                  let fn = eval_atom span env (Anf.Var (D.Global view_global)) in
                  let argument = eval_atom span env argument_atom in
                  loop
                    (Bounce (span, fn, argument, K_memo (view_slot, table) :: continuation)
                    )
            )
        )
    )
  | Bounce (span, fn, argument, continuation) -> (
      match fn with
      | Value.VNative exception_ -> (
          match exception_ with
          | Closure closure ->
              loop
                (Eval
                   ( closure.body,
                     bind_local closure.closure_env closure.parameter argument,
                     continuation
                   )
                )
          | Constructor state ->
              if state.remaining > 1 then
                let next =
                  {
                    constructor = state.constructor;
                    remaining = state.remaining - 1;
                    arguments = argument :: state.arguments;
                  }
                in
                loop (Return (Value.VNative (Constructor next), continuation))
              else
                let payload =
                  match state.arguments with
                  | [] -> argument
                  | reversed ->
                      let values = Array.make state.constructor.arity argument in
                      let rec fill i = function
                        | [] -> ()
                        | value :: rest ->
                            values.(i) <- value;
                            fill (i - 1) rest
                      in
                      fill (state.constructor.arity - 2) reversed;
                      Value.tuple values
                in
                let result =
                  if state.constructor.erased then payload
                  else Value.variant state.constructor.tag payload
                in
                loop (Return (result, continuation))
          | _ -> runtime_error span "value is not callable"
        )
      | Value.VFun1 fn ->
          loop (Return (protected span (fun () -> fn argument), continuation))
      | Value.VFun2 fn ->
          loop
            (Return
               ( Value.VFun1 (fun second -> protected span (fun () -> fn argument second)),
                 continuation
               )
            )
      | Value.VFun3 fn ->
          loop
            (Return
               ( Value.VFun2
                   (fun second third ->
                     protected span (fun () -> fn argument second third)
                   ),
                 continuation
               )
            )
      | Value.VFun4 fn ->
          loop
            (Return
               ( Value.VFun3
                   (fun second third fourth ->
                     protected span (fun () -> fn argument second third fourth)
                   ),
                 continuation
               )
            )
      | Value.VFunN _ ->
          runtime_error span "n-ary native function cannot be partially applied"
      | _ -> runtime_error span "value is not callable"
    )

and call_value span fn argument = loop (Bounce (span, fn, argument, []))

(* -------------------------------------------------------------------------- *)
(* Modules and entry point                                                     *)
(* -------------------------------------------------------------------------- *)

let is_function_term (term : Anf.term) =
  match term.Anf.node with Anf.Return (Anf.Fun _) -> true | _ -> false

let eval_top globals slots dispatch term =
  loop (Eval (term, empty_env globals slots dispatch, []))

let callable = function
  | Value.VFun1 _ | Value.VFun2 _ | Value.VFun3 _ | Value.VFun4 _ | Value.VFunN _ -> true
  | Value.VNative exception_ -> (
      match exception_ with Closure _ | Constructor _ -> true | _ -> false
    )
  | _ -> false

let eval_modules ~entry ~print modules =
  let globals : (string * string, Value.value) Hashtbl.t = Hashtbl.create 128 in
  let slots : (string * string, Value.value option ref) Hashtbl.t = Hashtbl.create 64 in
  let dispatch = make_dispatch_state () in
  let entry_span = Span.initial entry in
  let call fn argument = loop (Bounce (entry_span, fn, argument, [])) in
  let prims = primitives ~print ~call in
  let bind_global global value = Hashtbl.replace globals global value in
  let eval_term term = eval_top globals slots dispatch term in
  let eval_and_bind (global, term) = bind_global global (eval_term term) in
  List.iter
    (fun (module_ : Anf.modul) ->
      List.iter
        (fun (top : Anf.top) ->
          match top with
          | Anf.Dispatch_table (id, entries) ->
              register_dispatch_entries dispatch ~id entries
          | _ -> ()
        )
        module_.Anf.declarations
    )
    modules;
  List.iter
    (fun (module_ : Anf.modul) ->
      (* Primitive bindings are available before any dictionary is built. *)
      List.iter
        (fun (top : Anf.top) ->
          match top with
          | Anf.Builtin (global, primitive, span) -> (
              match Hashtbl.find_opt prims primitive with
              | Some value -> bind_global global value
              | None ->
                  runtime_error span
                    (Printf.sprintf "unknown runtime primitive %s" primitive)
            )
          | Anf.Bindings _ | Anf.Dictionaries _ | Anf.Dispatch_table _ -> ()
        )
        module_.Anf.declarations;
      (* Two-step initialization: allocate every slot first, then populate the slots
         strictly in declaration order. Constructing a dictionary never forces one. *)
      let dictionaries =
        List.filter_map
          (fun (top : Anf.top) ->
            match top with Anf.Dictionaries entries -> Some entries | _ -> None
          )
          module_.Anf.declarations
        |> List.concat
      in
      List.iter (fun (global, _) -> Hashtbl.replace slots global (ref None)) dictionaries;
      List.iter
        (fun (global, term) ->
          let slot =
            match Hashtbl.find_opt slots global with
            | Some slot -> slot
            | None -> runtime_error term.Anf.span "unallocated dictionary slot"
          in
          slot := Some (eval_term term)
        )
        dictionaries;
      (* Ordinary values run only after the module's dictionary slots are populated. *)
      List.iter
        (fun (top : Anf.top) ->
          match top with
          | Anf.Builtin _ | Anf.Dictionaries _ | Anf.Dispatch_table _ -> ()
          | Anf.Bindings (recursive, bindings) ->
              if recursive then (
                let functions, values =
                  List.partition (fun (_, term) -> is_function_term term) bindings
                in
                List.iter eval_and_bind functions;
                List.iter eval_and_bind values
              )
              else List.iter eval_and_bind bindings
        )
        module_.Anf.declarations
    )
    modules;
  match Hashtbl.find_opt globals (entry, "main") with
  | None ->
      runtime_error entry_span
        (Printf.sprintf "entry module %s has no 'main' binding" entry)
  | Some main ->
      if callable main then loop (Bounce (entry_span, main, Value.VUnit, [])) else main

let run ?print ~entry modules =
  let print = Option.value print ~default:print_string in
  try Ok (eval_modules ~entry ~print modules) with
  | Runtime_error (span, message) ->
      Error (Diagnostic.make Diagnostic.Runtime span message)
  | Value.Error message ->
      Error (Diagnostic.make Diagnostic.Runtime (Span.initial entry) message)
