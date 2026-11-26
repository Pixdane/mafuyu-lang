(** Static machinery for open multiple dispatch (Phase 3b).

    A dispatch node is a tuple of first-order type patterns, one per dispatched type
    dimension. Patterns are alpha-canonical: [TP_var] indices are assigned by first
    occurrence left to right, so structural equality is alpha-equivalence.

    This module owns canonicalisation, the instantiation partial order used at runtime,
    Robinson MGU intersection (with occurs check), and the whole-World closure check. It
    deliberately does not depend on inference or the runtime. *)

type type_pat =
  | TP_var of int
  | TP_con of int * string
  | TP_app of type_pat * type_pat
  | TP_row_type of (string * type_pat) list
  | TP_row_proto of type_pat list

exception Error of string

let fail format = Printf.ksprintf (fun message -> raise (Error message)) format
let text = Symbol.text

(* ------------------------------------------------------------------ *)
(* Canonicalisation                                                     *)
(* ------------------------------------------------------------------ *)

let canonical_with_mapping node =
  let mapping = Hashtbl.create 8 in
  let next = ref 0 in
  let rec visit pattern =
    match pattern with
    | TP_var id -> (
        match Hashtbl.find_opt mapping id with
        | Some canonical -> TP_var canonical
        | None ->
            let canonical = !next in
            incr next;
            Hashtbl.add mapping id canonical;
            TP_var canonical
      )
    | TP_con _ as constant -> constant
    | TP_app (head, argument) -> TP_app (visit head, visit argument)
    | TP_row_type fields ->
        TP_row_type (List.map (fun (label, field) -> (label, visit field)) fields)
    | TP_row_proto elements -> TP_row_proto (List.map visit elements)
  in
  let node = List.map visit node in
  let mapping =
    Hashtbl.fold (fun raw canonical acc -> (raw, canonical) :: acc) mapping []
  in
  (node, mapping)

let canonical node = fst (canonical_with_mapping node)

let rec equal_pattern left right =
  match (left, right) with
  | TP_var left, TP_var right -> left = right
  | TP_con (left_stamp, _), TP_con (right_stamp, _) -> left_stamp = right_stamp
  | TP_app (left_head, left_argument), TP_app (right_head, right_argument) ->
      equal_pattern left_head right_head && equal_pattern left_argument right_argument
  | TP_row_type left, TP_row_type right ->
      List.length left = List.length right
      && List.for_all2
           (fun (left_label, left_field) (right_label, right_field) ->
             String.equal left_label right_label && equal_pattern left_field right_field
           )
           left right
  | TP_row_proto left, TP_row_proto right ->
      List.length left = List.length right && List.for_all2 equal_pattern left right
  | _ -> false

let equal_node left right =
  List.length left = List.length right && List.for_all2 equal_pattern left right

let root dimensions = List.init dimensions (fun index -> TP_var index)

let is_root dimensions node =
  List.length node = dimensions
  && List.for_all2
       (fun pattern index -> match pattern with TP_var id -> id = index | _ -> false)
       node
       (List.init dimensions (fun index -> index))

(* ------------------------------------------------------------------ *)
(* Rendering (diagnostics)                                              *)
(* ------------------------------------------------------------------ *)

let rec render = function
  | TP_var index -> Printf.sprintf "t%d" index
  | TP_con (stamp, name) ->
      if stamp = min_int then "->"
      else if stamp <= -2 then Printf.sprintf "Tuple%d" (-stamp - 1)
      else name
  | TP_app (head, argument) -> Printf.sprintf "(%s %s)" (render head) (render argument)
  | TP_row_type fields ->
      if fields = [] then "{}"
      else
        "{ "
        ^ String.concat ", "
            (List.map (fun (label, field) -> label ^ " : " ^ render field) fields)
        ^ " }"
  | TP_row_proto elements ->
      if elements = [] then "{}"
      else "{ " ^ String.concat " | " (List.map render elements) ^ " }"

let render_node node = "(" ^ String.concat ", " (List.map render node) ^ ")"

(* ------------------------------------------------------------------ *)
(* Conversion from resolved types                                       *)
(* ------------------------------------------------------------------ *)

type conversion = {
  node : type_pat list;
  infos : (int * Types.tcon_info) list;
      (* Every nominal constructor mentioned, keyed by stamp. *)
  variables : (int * int) list;
      (* raw binder id -> canonical variable index, alpha-canonical order. *)
}

let collect_fields row =
  let rec loop acc row =
    match Types.repr row with
    | Types.TRow_extend (label, field, rest) -> loop ((label, field) :: acc) rest
    | Types.TRow_empty -> Some (List.rev acc)
    | _ -> None
  in
  loop [] row

let sort_fields fields =
  List.sort (fun (left, _) (right, _) -> String.compare left right) fields

let rec convert_type infos typ =
  match Types.repr typ with
  | Types.TVar _ | Types.TForall _ | Types.TQual _ ->
      fail "a type pattern contains an unresolved type variable"
  | Types.TSkolem (binder, _) | Types.TBound binder -> TP_var binder.binder_id
  | Types.TCon info ->
      Hashtbl.replace infos info.stamp info;
      TP_con (info.stamp, info.name)
  | Types.TApp (head, argument) ->
      TP_app (convert_type infos head, convert_type infos argument)
  | Types.TArrow (domain, codomain) ->
      let stamp, name = Reflection.arrow in
      TP_app
        ( TP_app (TP_con (stamp, name), convert_type infos domain),
          convert_type infos codomain
        )
  | Types.TTuple members ->
      let stamp, name = Reflection.tuple (List.length members) in
      List.fold_left
        (fun head member -> TP_app (head, convert_type infos member))
        (TP_con (stamp, name))
        members
  | Types.TRow_empty -> TP_row_type []
  | Types.TRow_extend _ -> (
      match collect_fields typ with
      | Some fields ->
          TP_row_type
            (sort_fields
               (List.map
                  (fun (label, field) -> (text label, convert_type infos field))
                  fields
               )
            )
      | None -> fail "an open row cannot appear in a dispatch type pattern"
    )
  | Types.TTraits_empty -> TP_row_proto []
  | Types.TTraits_extend _ ->
      let elements, tail = Types.trait_spine typ in
      ( match Types.repr tail with
      | Types.TTraits_empty -> ()
      | _ -> fail "an open protocol row cannot appear in a dispatch type pattern"
      );
      let elements =
        List.map
          (fun element ->
            if not (Reflection.is_ground element) then
              fail "an open dispatch protocol element must be ground: %s"
                (Types.show element);
            convert_type infos element
          )
          elements
      in
      TP_row_proto
        (List.sort
           (fun left right -> String.compare (render left) (render right))
           elements
        )

let of_types types =
  let infos = Hashtbl.create 8 in
  let raw = List.map (convert_type infos) types in
  let node, variables = canonical_with_mapping raw in
  {
    node;
    infos =
      Hashtbl.fold (fun stamp info acc -> (stamp, info) :: acc) infos []
      |> List.sort (fun (left, _) (right, _) -> Int.compare left right);
    variables;
  }

let con_stamps node =
  let found = Hashtbl.create 8 in
  let rec visit pattern =
    match pattern with
    | TP_var _ -> ()
    | TP_con (stamp, _) -> if stamp > 0 then Hashtbl.replace found stamp ()
    | TP_app (head, argument) ->
        visit head;
        visit argument
    | TP_row_type fields -> List.iter (fun (_, field) -> visit field) fields
    | TP_row_proto elements -> List.iter visit elements
  in
  List.iter visit node;
  Hashtbl.fold (fun stamp () acc -> stamp :: acc) found []

(* ------------------------------------------------------------------ *)
(* Instantiation partial order                                          *)
(* ------------------------------------------------------------------ *)

(** [subsumes specific general]: is [specific] an instance of [general]? The variables of
    [general] are existential here; the variables of [specific] are rigid, so alpha
    indices are compared literally. *)
let subsumes specific general =
  let binding = Hashtbl.create 8 in
  let matches_rigid left right = equal_pattern left right in
  let rec go specific general =
    match general with
    | TP_var index -> (
        match Hashtbl.find_opt binding index with
        | Some bound -> matches_rigid bound specific
        | None ->
            Hashtbl.add binding index specific;
            true
      )
    | TP_con (general_stamp, _) -> (
        match specific with TP_con (stamp, _) -> stamp = general_stamp | _ -> false
      )
    | TP_app (general_head, general_argument) -> (
        match specific with
        | TP_app (head, argument) -> go head general_head && go argument general_argument
        | _ -> false
      )
    | TP_row_type general_fields -> (
        match specific with
        | TP_row_type fields ->
            List.length fields = List.length general_fields
            && List.for_all2
                 (fun (label, field) (general_label, general_field) ->
                   String.equal label general_label && go field general_field
                 )
                 fields general_fields
        | _ -> false
      )
    | TP_row_proto general_elements -> (
        match specific with
        | TP_row_proto elements ->
            List.length elements = List.length general_elements
            && List.for_all2 equal_pattern elements general_elements
        | _ -> false
      )
  in
  List.length specific = List.length general && List.for_all2 go specific general

let strictly_more_specific candidate other =
  subsumes candidate other && not (subsumes other candidate)

(* ------------------------------------------------------------------ *)
(* Robinson MGU with occurs check                                       *)
(* ------------------------------------------------------------------ *)

let offset = 1_000_000

let rename_second pattern =
  let rec visit = function
    | TP_var index -> TP_var (offset + index)
    | TP_con _ as constant -> constant
    | TP_app (head, argument) -> TP_app (visit head, visit argument)
    | TP_row_type fields ->
        TP_row_type (List.map (fun (label, field) -> (label, visit field)) fields)
    | TP_row_proto elements -> TP_row_proto (List.map visit elements)
  in
  visit pattern

let rec ground_equal left right =
  match (left, right) with
  | TP_con (left_stamp, _), TP_con (right_stamp, _) -> left_stamp = right_stamp
  | TP_app (left_head, left_argument), TP_app (right_head, right_argument) ->
      ground_equal left_head right_head && ground_equal left_argument right_argument
  | TP_row_type left, TP_row_type right ->
      List.length left = List.length right
      && List.for_all2
           (fun (left_label, left_field) (right_label, right_field) ->
             String.equal left_label right_label && ground_equal left_field right_field
           )
           left right
  | TP_row_proto left, TP_row_proto right ->
      List.length left = List.length right && List.for_all2 ground_equal left right
  | TP_var _, _ | _, TP_var _ -> false
  | _ -> false

(** Intersection of two nodes: their simultaneous unifier's most general instance, or
    [None] when the intersection is empty. *)
let intersection left right =
  let right = List.map rename_second right in
  let subst = Hashtbl.create 8 in
  let rec resolve pattern =
    match pattern with
    | TP_var index -> (
        match Hashtbl.find_opt subst index with
        | Some target ->
            let resolved = resolve target in
            Hashtbl.replace subst index resolved;
            resolved
        | None -> pattern
      )
    | _ -> pattern
  in
  let rec occurs index pattern =
    match resolve pattern with
    | TP_var other -> other = index
    | TP_con _ -> false
    | TP_app (head, argument) -> occurs index head || occurs index argument
    | TP_row_type fields -> List.exists (fun (_, field) -> occurs index field) fields
    | TP_row_proto elements -> List.exists (occurs index) elements
  in
  let rec unify left right =
    match (resolve left, resolve right) with
    | TP_var left_index, TP_var right_index when left_index = right_index -> true
    | TP_var index, target | target, TP_var index ->
        if occurs index target then false
        else begin
          Hashtbl.add subst index target;
          true
        end
    | TP_con (left_stamp, _), TP_con (right_stamp, _) -> left_stamp = right_stamp
    | TP_app (left_head, left_argument), TP_app (right_head, right_argument) ->
        unify left_head right_head && unify left_argument right_argument
    | TP_row_type left_fields, TP_row_type right_fields ->
        List.length left_fields = List.length right_fields
        && List.for_all2
             (fun (left_label, left_field) (right_label, right_field) ->
               String.equal left_label right_label && unify left_field right_field
             )
             left_fields right_fields
    | TP_row_proto left_elements, TP_row_proto right_elements ->
        List.length left_elements = List.length right_elements
        && List.for_all2 ground_equal left_elements right_elements
    | _ -> false
  in
  let rec apply pattern =
    match resolve pattern with
    | TP_var _ as variable -> variable
    | TP_con _ as constant -> constant
    | TP_app (head, argument) -> TP_app (apply head, apply argument)
    | TP_row_type fields ->
        TP_row_type (List.map (fun (label, field) -> (label, apply field)) fields)
    | TP_row_proto elements -> TP_row_proto (List.map apply elements)
  in
  if List.length left <> List.length right then None
  else if not (List.for_all2 unify left right) then None
  else Some (canonical (List.map apply left))

(* ------------------------------------------------------------------ *)
(* World closure                                                        *)
(* ------------------------------------------------------------------ *)

(** Returns every MGU node missing from [nodes], paired with the two parents. *)
let missing_intersections nodes =
  let missing = ref [] in
  let rec pairs = function
    | [] -> ()
    | node :: rest ->
        List.iter
          (fun other ->
            if not (equal_node node other) then
              match intersection node other with
              | None -> ()
              | Some merged ->
                  if
                    not
                      (List.exists
                         (fun (candidate : type_pat list) -> equal_node candidate merged)
                         nodes
                      )
                  then missing := (node, other, merged) :: !missing
          )
          rest;
        pairs rest
  in
  pairs nodes;
  List.rev !missing

(* ------------------------------------------------------------------ *)
(* Rebuilding resolved types (branch refinement)                        *)
(* ------------------------------------------------------------------ *)

let var_count node =
  let maximum = ref (-1) in
  let rec visit = function
    | TP_var index -> if index > !maximum then maximum := index
    | TP_con _ -> ()
    | TP_app (head, argument) ->
        visit head;
        visit argument
    | TP_row_type fields -> List.iter (fun (_, field) -> visit field) fields
    | TP_row_proto elements -> List.iter visit elements
  in
  List.iter visit node;
  !maximum + 1

let app_chain pattern =
  let rec loop arguments = function
    | TP_app (head, argument) -> loop (argument :: arguments) head
    | head -> (head, arguments)
  in
  loop [] pattern

let to_types ~vars ~infos node =
  let info stamp =
    match List.assoc_opt stamp infos with
    | Some info -> info
    | None -> fail "internal error: dispatch pattern constructor %d has no metadata" stamp
  in
  let rec build pattern =
    match pattern with
    | TP_var index -> vars.(index)
    | TP_con (stamp, _) ->
        if stamp = min_int then Types.TCon (info_named "->")
        else if stamp <= -2 then
          Types.TCon (info_named (Printf.sprintf "Tuple%d" (-stamp - 1)))
        else Types.TCon (info stamp)
    | TP_app _ -> build_app pattern
    | TP_row_type fields ->
        let row =
          List.fold_right
            (fun (label, field) row ->
              Types.TRow_extend (Symbol.of_string label, build field, row)
            )
            fields Types.TRow_empty
        in
        row
    | TP_row_proto elements ->
        List.fold_right
          (fun element row -> Types.TTraits_extend (build element, row))
          elements Types.TTraits_empty
  and info_named name =
    match List.find_opt (fun (_, info) -> String.equal info.Types.name name) infos with
    | Some (_, info) -> info
    | None -> fail "internal error: missing builtin constructor %s" name
  and build_app pattern =
    let head, arguments = app_chain pattern in
    match (head, arguments) with
    | TP_con (stamp, _), [ domain; codomain ] when stamp = min_int ->
        Types.TArrow (build domain, build codomain)
    | TP_con (stamp, _), members when stamp <= -2 && -stamp - 1 = List.length members ->
        Types.TTuple (List.map build members)
    | TP_con _, _ ->
        List.fold_left
          (fun head argument -> Types.TApp (head, build argument))
          (build head) arguments
    | _ ->
        List.fold_left
          (fun head argument -> Types.TApp (head, build argument))
          (build head) arguments
  in
  List.map build node
