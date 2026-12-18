(* Layer 4 §3.2: four-branch contract-hash migration for #[state] values.

   The classifier compares the [Live_graph.type_contract] of the previous and
   next revision of a nominal type:

   1. unchanged [type_contract_hash] -> O(1) retain;
   2. [non_reverifiable_hash] changed -> require an explicit `#[migrate(T)]`;
   3. only [reverifiable_hash] changed -> re-verify [check_invariants];
   4. [layout_hash] changed -> explicit migrator, else same-name field/default
      auto-migration followed by [check_invariants], else [MigrationPrompt].

   Auto-migration works over the live runtime representation (an OCaml array
   of QOmega fields for boxed structs, or a single unboxed field; constructor
   blocks with a tag slot for boxed enums). *)

type branch =
  | Unchanged
  | Non_reverifiable_changed
  | Only_reverifiable_changed
  | Layout_changed

let branch_name = function
  | Unchanged -> "unchanged"
  | Non_reverifiable_changed -> "non_reverifiable"
  | Only_reverifiable_changed -> "only_reverifiable"
  | Layout_changed -> "layout"

type prompt = {
  prompt_type_name : string;
  prompt_branch : branch;
  prompt_reason : string;
}

type outcome =
  | Retained of Obj.t
  | Reverified of Obj.t
  | Migrated of Obj.t
  | Prompt of prompt

let prompt_message (p : prompt) =
  Printf.sprintf "MigrationPrompt: %s (%s): %s" p.prompt_type_name
    (branch_name p.prompt_branch) p.prompt_reason

let classify (old : Live_graph.type_contract) (new_ : Live_graph.type_contract) :
    branch =
  if Live_graph.contract_equal old new_ then Unchanged
  else if not (Live_graph.non_reverifiable_equal old new_) then
    Non_reverifiable_changed
  else if not (Live_graph.layout_equal old new_) then Layout_changed
  else if not (Live_graph.reverifiable_equal old new_) then
    Only_reverifiable_changed
  else Unchanged

(* ------------------------------------------------------------------ *)
(* Runtime value helpers                                               *)
(* ------------------------------------------------------------------ *)

let block_fields (v : Obj.t) : Obj.t array option =
  if Obj.is_int v then None
  else
    match Obj.tag v with
    | 0 -> Some (Array.init (Obj.size v) (fun i -> Obj.field v i))
    | _ -> None

let int_field (v : Obj.t) : int option =
  if Obj.is_int v then Some (Obj.obj v : int) else None

let default_value_of_tm (tm : Core_ir.tm) : Obj.t option =
  let rec convert tm =
    match tm with
    | Core_ir.CLit l -> Some (Bytecode.value_of_literal l)
    | Core_ir.CTuple xs -> (
        let rec go acc = function
          | [] -> Some (Obj.repr (Array.of_list (List.rev acc)))
          | x :: rest -> (
              match convert x with
              | Some v -> go (v :: acc) rest
              | None -> None)
        in
        go [] xs)
    | Core_ir.CStruct (_, _, xs) -> (
        let rec go acc = function
          | [] -> Some (Obj.repr (Array.of_list (List.rev acc)))
          | x :: rest -> (
              match convert x with
              | Some v -> go (v :: acc) rest
              | None -> None)
        in
        go [] xs)
    | _ -> None
  in
  convert tm

let omega_fields (fields : Core_ir.field list) =
  List.filter
    (fun (f : Core_ir.field) ->
      f.Core_ir.field_binder.Core_ir.qty = Core_ir.QOmega)
    fields

let omega_binders (binders : Core_ir.binder list) =
  List.filter (fun (b : Core_ir.binder) -> b.Core_ir.qty = Core_ir.QOmega) binders

let is_unboxed = function Some Anf_ir.Unboxed_single -> true | _ -> false

let struct_fields = function
  | Some (n : Core_ir.nominal) -> (
      match n.Core_ir.nominal_kind with
      | Core_ir.Struct fields -> Some fields
      | _ -> None)
  | None -> None

let enum_ctors = function
  | Some (n : Core_ir.nominal) -> (
      match n.Core_ir.nominal_kind with
      | Core_ir.Enum ctors -> Some ctors
      | _ -> None)
  | None -> None

let extract_fields ~layout (value : Obj.t) (nfields : int) : Obj.t list option =
  if is_unboxed layout then
    if nfields <= 1 then Some [ value ] else None
  else
    match block_fields value with
    | Some arr when Array.length arr = nfields -> Some (Array.to_list arr)
    | Some arr when Array.length arr = 1 && nfields = 1 -> Some [ arr.(0) ]
    | None when nfields = 1 -> Some [ value ]
    | _ -> None

let make_record ~layout (values : Obj.t list) : Obj.t option =
  if is_unboxed layout then
    match values with [ v ] -> Some v | _ -> None
  else Some (Obj.repr (Array.of_list values))

let find_field_index (fields : Core_ir.field list) (name : string) =
  let rec go i = function
    | [] -> None
    | (f : Core_ir.field) :: rest ->
        if String.equal f.Core_ir.field_name name then Some i else go (i + 1) rest
  in
  go 0 fields

let auto_migrate_struct ~eval_default ~old_nominal ~new_nominal ~old_layout
    ~new_layout (value : Obj.t) : (Obj.t, string) result =
  match (struct_fields old_nominal, struct_fields new_nominal) with
  | Some old_fields, Some new_fields -> (
      let old_omega = omega_fields old_fields in
      let new_omega = omega_fields new_fields in
      match extract_fields ~layout:old_layout value (List.length old_omega) with
      | None -> Error "old runtime value does not match previous struct layout"
      | Some old_values -> (
          let old_arr = Array.of_list old_values in
          let rec build acc = function
            | [] -> Ok (List.rev acc)
            | (f : Core_ir.field) :: rest -> (
                match find_field_index old_omega f.Core_ir.field_name with
                | Some idx when idx < Array.length old_arr ->
                    build (old_arr.(idx) :: acc) rest
                | _ -> (
                    match f.Core_ir.field_default with
                    | Some tm -> (
                        match eval_default tm with
                        | Some v -> build (v :: acc) rest
                        | None ->
                            Error
                              (Printf.sprintf
                                 "cannot evaluate default for new field %s"
                                 f.Core_ir.field_name))
                    | None ->
                        Error
                          (Printf.sprintf "new field %s has no default value"
                             f.Core_ir.field_name)))
          in
          match build [] new_omega with
          | Error _ as e -> e
          | Ok values -> (
              match make_record ~layout:new_layout values with
              | Some v -> Ok v
              | None -> Error "cannot construct new struct layout")))
  | _ -> Error "layout change on non-struct nominal"

let auto_migrate_enum ~eval_default ~old_nominal ~new_nominal ~old_layout
    ~new_layout (value : Obj.t) : (Obj.t, string) result =
  match (enum_ctors old_nominal, enum_ctors new_nominal) with
  | Some old_ctors, Some new_ctors -> (
      let old_tag, old_payload =
        if is_unboxed old_layout then (0, [ value ])
        else
          match block_fields value with
          | Some arr when Array.length arr >= 1 -> (
              match int_field arr.(0) with
              | Some tag ->
                  (tag, Array.to_list (Array.sub arr 1 (Array.length arr - 1)))
              | None -> (-1, []))
          | _ -> (-1, [])
      in
      match List.nth_opt old_ctors old_tag with
      | None -> Error "old constructor tag is out of range"
      | Some old_ctor -> (
          let same_ctor (c : Core_ir.constructor) =
            Symbol.equal c.Core_ir.ctor_sym old_ctor.Core_ir.ctor_sym
            || String.equal c.Core_ir.ctor_sym.Symbol.orig_name
                 old_ctor.Core_ir.ctor_sym.Symbol.orig_name
          in
          match
            List.mapi (fun i c -> (i, c)) new_ctors
            |> List.find_opt (fun (_, c) -> same_ctor c)
          with
          | None -> Error "constructor was removed in the new layout"
          | Some (new_tag, new_ctor) -> (
              let payload_result =
                match (old_ctor.Core_ir.ctor_record, new_ctor.Core_ir.ctor_record) with
                | Some old_fields, Some new_fields ->
                    let old_omega = omega_fields old_fields in
                    let new_omega = omega_fields new_fields in
                    let old_arr = Array.of_list old_payload in
                    let rec build acc = function
                      | [] -> Ok (List.rev acc)
                      | (f : Core_ir.field) :: rest -> (
                          match find_field_index old_omega f.Core_ir.field_name with
                          | Some idx when idx < Array.length old_arr ->
                              build (old_arr.(idx) :: acc) rest
                          | _ -> (
                              match f.Core_ir.field_default with
                              | Some tm -> (
                                  match eval_default tm with
                                  | Some v -> build (v :: acc) rest
                                  | None ->
                                      Error
                                        (Printf.sprintf
                                           "cannot evaluate default for new constructor field %s"
                                           f.Core_ir.field_name))
                              | None ->
                                  Error
                                    (Printf.sprintf
                                       "new constructor field %s has no default value"
                                       f.Core_ir.field_name)))
                    in
                    build [] new_omega
                | _ ->
                    let old_args = omega_binders old_ctor.Core_ir.ctor_args in
                    let new_args = omega_binders new_ctor.Core_ir.ctor_args in
                    if List.length old_args = List.length new_args then
                      Ok old_payload
                    else
                      Error "constructor payload arity changed without record fields"
              in
              match payload_result with
              | Error _ as e -> e
              | Ok payload -> (
                  if is_unboxed new_layout then
                    match payload with
                    | [ v ] -> Ok v
                    | _ -> Error "unboxed enum constructor needs one payload value"
                  else
                    let arr =
                      Array.of_list (Obj.repr new_tag :: payload)
                    in
                    Ok (Obj.repr arr)))))
  | _ -> Error "layout change on non-enum nominal"

(* ------------------------------------------------------------------ *)
(* Public migration entry point                                        *)
(* ------------------------------------------------------------------ *)

let migrate ~(type_name : string)
    ~(old_contract : Live_graph.type_contract)
    ~(new_contract : Live_graph.type_contract) ?(old_nominal : Core_ir.nominal option)
    ?(new_nominal : Core_ir.nominal option) ?(migrator : (Obj.t -> Obj.t) option)
    ?(check_invariants : (Obj.t -> (unit, string) result) option)
    ?(eval_default : (Core_ir.tm -> Obj.t option) option)
    ?(old_layout : Anf_ir.type_layout option)
    ?(new_layout : Anf_ir.type_layout option) (value : Obj.t) : outcome =
  let branch = classify old_contract new_contract in
  let prompt reason =
    Prompt
      {
        prompt_type_name = type_name;
        prompt_branch = branch;
        prompt_reason = reason;
      }
  in
  let run_check v =
    match check_invariants with
    | None -> Ok ()
    | Some check -> check v
  in
  let run_explicit f =
    try
      let v' = f value in
      match run_check v' with
      | Ok () -> Migrated v'
      | Error msg -> prompt ("migrator result failed check_invariants: " ^ msg)
    with exn -> prompt ("migrator raised " ^ Printexc.to_string exn)
  in
  let eval_default_eff tm =
    match eval_default with
    | Some f -> (
        match f tm with Some v -> Some v | None -> default_value_of_tm tm)
    | None -> default_value_of_tm tm
  in
  match branch with
  | Unchanged -> Retained value
  | Non_reverifiable_changed -> (
      match migrator with
      | Some f -> run_explicit f
      | None -> prompt "non-reverifiable contract changed; provide #[migrate(T)]")
  | Only_reverifiable_changed -> (
      match run_check value with
      | Ok () -> Reverified value
      | Error msg -> prompt ("check_invariants failed: " ^ msg))
  | Layout_changed -> (
      match migrator with
      | Some f -> run_explicit f
      | None -> (
          let auto =
            match
              ( struct_fields old_nominal,
                struct_fields new_nominal,
                enum_ctors old_nominal,
                enum_ctors new_nominal )
            with
            | Some _, Some _, _, _ ->
                auto_migrate_struct ~eval_default:eval_default_eff ~old_nominal
                  ~new_nominal ~old_layout ~new_layout value
            | _, _, Some _, Some _ ->
                auto_migrate_enum ~eval_default:eval_default_eff ~old_nominal
                  ~new_nominal ~old_layout ~new_layout value
            | _ ->
                Error
                  "layout changed and no same-name field/default migration is available"
          in
          match auto with
          | Error msg -> prompt msg
          | Ok v' -> (
              match run_check v' with
              | Ok () -> Migrated v'
              | Error msg ->
                  prompt ("auto-migrated value failed check_invariants: " ^ msg))))
