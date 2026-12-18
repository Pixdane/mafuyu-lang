(* Layer 4 §3.1: #[state] admissibility boundary and live state store.

   [StateValue] admits only closed first-order immutable data: scalars, Nat,
   String, ImmBytes, immutable Array / Vec / List / tuples / first-order
   structs and enums (all recursively admissible), unboxed numeric
   FlatArray / Tensor, Json, and persistent Rebuildable Set / Map.

   Statically rejected: function closures, Slice, Bytes, every Region-indexed
   local handle (Cell, Ref, MutBuf, MutArray, MutVec, MutMap, MutSet,
   MutTensor, Scope, Boundary, Task, Continuation), AsyncMutex / Queue /
   Promise, Domain, Channel, AnyBox and SendAnyBox. *)

module SSet = Symbol.Set

let uchar_to_string (c : Uchar.t) : string =
  let buf = Buffer.create 4 in
  Buffer.add_utf_8_uchar buf c;
  Buffer.contents buf

(* ------------------------------------------------------------------ *)
(* Type validation                                                     *)
(* ------------------------------------------------------------------ *)

type validator_config = {
  allow_persistent : Symbol.t -> bool;
  allow_numeric : Symbol.t -> bool;
  forbidden : Symbol.t -> string option;
}

let short_name (s : Symbol.t) = s.Symbol.orig_name

let named (s : Symbol.t) (name : string) = String.equal (short_name s) name

let default_validator_config =
  {
    allow_persistent =
      (fun s -> named s "Set" || named s "Map" || named s "Json");
    allow_numeric = (fun s -> named s "FlatArray" || named s "Tensor");
    forbidden =
      (fun s ->
        let n = short_name s in
        if String.equal n "Slice" then
          Some "Slice retains a backing array and is not admitted in StateValue"
        else if
          List.mem n
            [
              "Cell";
              "Ref";
              "MutBuf";
              "MutArray";
              "MutVec";
              "MutMap";
              "MutSet";
              "MutTensor";
              "Scope";
              "Boundary";
              "Task";
              "Continuation";
              "RawCont";
              "Bytes";
              "AnyBox";
              "SendAnyBox";
              "Domain";
              "Channel";
              "AsyncMutex";
              "AsyncQueue";
              "AsyncPromise";
              "StateSlot";
              "SendFn";
              "Code";
              "Region";
              "TypeId";
            ]
        then Some (n ^ " is not an immutable first-order StateValue")
        else None);
  }

let quiet_env (env : Core_env.t) : Core_env.t =
  { env with Core_env.on_unfold = (fun _ -> ()) }

let normalize_type (env : Core_env.t) (tm : Core_ir.tm) : Core_ir.tm =
  let env = quiet_env env in
  try Nbe.normalize env tm with
  | Nbe.Out_of_fuel _ -> Nbe.whnf env tm
  | Stack_overflow -> tm

let intrinsic_id_of_sym (env : Core_env.t) (sym : Symbol.t) : Intrinsic_id.t option =
  Intrinsic_id.Map.fold
    (fun id s acc ->
      match acc with
      | Some _ -> acc
      | None -> if Symbol.equal s sym then Some id else None)
    env.Core_env.intrinsics None

let is_level_binder (env : Core_env.t) (b : Core_ir.binder) =
  match Nbe.whnf (quiet_env env) b.Core_ir.ty with
  | Core_ir.CSort Core_ir.SLevel -> true
  | _ -> false

let is_type_binder (env : Core_env.t) (b : Core_ir.binder) =
  match Nbe.whnf (quiet_env env) b.Core_ir.ty with
  | Core_ir.CSort _ -> true
  | _ -> false

let scalar_intrinsics =
  [
    Intrinsic_id.Ty_unit;
    Intrinsic_id.Ty_void;
    Intrinsic_id.Ty_bool;
    Intrinsic_id.Ty_nat;
    Intrinsic_id.Ty_int;
    Intrinsic_id.Ty_float;
    Intrinsic_id.Ty_char;
    Intrinsic_id.Ty_string;
    Intrinsic_id.Ty_imm_bytes;
  ]

let is_scalar_intrinsic id = List.mem id scalar_intrinsics

let fallback_intrinsic (sym : Symbol.t) : Intrinsic_id.t option =
  match short_name sym with
  | "Unit" -> Some Intrinsic_id.Ty_unit
  | "Void" -> Some Intrinsic_id.Ty_void
  | "Bool" -> Some Intrinsic_id.Ty_bool
  | "Nat" -> Some Intrinsic_id.Ty_nat
  | "Int" -> Some Intrinsic_id.Ty_int
  | "Float" -> Some Intrinsic_id.Ty_float
  | "Char" -> Some Intrinsic_id.Ty_char
  | "String" -> Some Intrinsic_id.Ty_string
  | "ImmBytes" -> Some Intrinsic_id.Ty_imm_bytes
  | "Bytes" -> Some Intrinsic_id.Ty_bytes
  | "AnyBox" -> Some Intrinsic_id.Ty_any_box
  | "SendAnyBox" -> Some Intrinsic_id.Ty_send_any_box
  | "Region" -> Some Intrinsic_id.Ty_region
  | "Scope" -> Some Intrinsic_id.Ty_scope
  | "Cell" -> Some Intrinsic_id.Ty_cell
  | "Ref" -> Some Intrinsic_id.Ty_ref
  | "MutBuf" -> Some Intrinsic_id.Ty_mut_buf
  | "Boundary" -> Some Intrinsic_id.Ty_boundary
  | "Array" -> Some Intrinsic_id.Ty_array
  | "MutArray" -> Some Intrinsic_id.Ty_mut_array
  | "Continuation" -> Some Intrinsic_id.Ty_continuation
  | "Domain" -> Some Intrinsic_id.Ty_domain
  | "Channel" -> Some Intrinsic_id.Ty_channel
  | "StateSlot" -> Some Intrinsic_id.Ty_state_slot
  | "SendFn" -> Some Intrinsic_id.Ty_send_fn
  | "Code" -> Some Intrinsic_id.Ty_code
  | "TypeId" -> Some Intrinsic_id.Ty_type_id
  | "Task" -> Some Intrinsic_id.Ty_task
  | "AsyncMutex" -> Some Intrinsic_id.Ty_async_mutex
  | "AsyncQueue" -> Some Intrinsic_id.Ty_async_queue
  | "AsyncPromise" -> Some Intrinsic_id.Ty_async_promise
  | _ -> None

let intrinsic_of_symbol env sym =
  match intrinsic_id_of_sym env sym with
  | Some id -> Some id
  | None -> fallback_intrinsic sym

let omega_fields (fields : Core_ir.field list) =
  List.filter
    (fun (f : Core_ir.field) ->
      f.Core_ir.field_binder.Core_ir.qty = Core_ir.QOmega)
    fields

let omega_binders (binders : Core_ir.binder list) =
  List.filter (fun (b : Core_ir.binder) -> b.Core_ir.qty = Core_ir.QOmega) binders

let nominal_type_params env (n : Core_ir.nominal) =
  List.filter (fun b -> not (is_level_binder env b)) n.Core_ir.nominal_params

let subst_nominal_args env (n : Core_ir.nominal) args (tm : Core_ir.tm) :
    Core_ir.tm =
  let params = nominal_type_params env n in
  let rec go tm params args =
    match (params, args) with
    | b :: bs, a :: rest -> go (Core_term.subst b.Core_ir.var a tm) bs rest
    | _ -> tm
  in
  go tm params args

type check_ctx = {
  env : Core_env.t;
  config : validator_config;
  seen : (string, unit) Hashtbl.t;
}

let rec check_tm ctx bound (tm : Core_ir.tm) : (unit, string) result =
  let tm = normalize_type ctx.env tm in
  match tm with
  | Core_ir.CVar v ->
      if SSet.mem v bound then Ok ()
      else
        Error
          ("type variable " ^ Symbol.qualified v
         ^ " is not closed (StateValue must be closed)")
  | Core_ir.CPi _ -> Error "function closure type is not admitted in StateValue"
  | Core_ir.CTupleTy ts -> check_list ctx bound ts
  | Core_ir.CTyCon (sym, _, args) -> check_tycon ctx bound sym args
  | Core_ir.CGlobal (sym, _) -> check_tycon ctx bound sym []
  | Core_ir.CLit _ -> Error "literal term is not a StateValue type"
  | Core_ir.CDataCon _ -> Error "value constructor term is not a StateValue type"
  | Core_ir.CStruct _ -> Error "struct term is not a StateValue type"
  | Core_ir.CEffRow _ -> Error "effect row is not a StateValue type"
  | Core_ir.CSort _ -> Error "sort is not a StateValue type"
  | Core_ir.CApp _ -> Error "partially applied type is not a StateValue type"
  | Core_ir.CIntrinsic (id, _, _) ->
      Error (Intrinsic_id.to_string id ^ " is not admitted in StateValue")
  | _ -> Error "term is not a closed first-order StateValue type"

and check_list ctx bound tms =
  List.fold_left
    (fun acc tm ->
      match acc with
      | Error _ as e -> e
      | Ok () -> check_tm ctx bound tm)
    (Ok ()) tms

and check_tycon ctx bound sym args =
  let env = ctx.env in
  match ctx.config.forbidden sym with
  | Some reason -> Error reason
  | None -> (
      match intrinsic_of_symbol env sym with
      | Some id ->
          if is_scalar_intrinsic id then
            if args = [] then Ok ()
            else
              Error
                (Intrinsic_id.to_string id
               ^ " expects no type arguments as a scalar StateValue")
          else if id = Intrinsic_id.Ty_array then
            match args with
            | [ elem ] -> check_tm ctx bound elem
            | _ ->
                Error
                  (Intrinsic_id.to_string id
                 ^ " expects exactly one element type argument")
          else
            Error
              (Intrinsic_id.to_string id ^ " is not admitted in StateValue")
      | None -> (
          match Core_env.find_nominal env sym with
          | Some nominal -> check_nominal ctx bound nominal args
          | None -> (
              (* A definition whose intrinsic tag was not surfaced through the
                 environment's intrinsic map (e.g. an untouched imported
                 primitive) is still classified by its declared intrinsic. *)
              match Core_env.find_def env sym with
              | Some { Core_ir.def_intrinsic = Some id; _ } ->
                  if is_scalar_intrinsic id then
                    if args = [] then Ok ()
                    else
                      Error
                        (Intrinsic_id.to_string id
                       ^ " expects no type arguments as a scalar StateValue")
                  else if id = Intrinsic_id.Ty_array then
                    match args with
                    | [ elem ] -> check_tm ctx bound elem
                    | _ -> Error "Array expects one element type argument"
                  else
                    Error
                      (Intrinsic_id.to_string id
                     ^ " is not admitted in StateValue")
              | _ ->
                  if
                    ctx.config.allow_persistent sym
                    || ctx.config.allow_numeric sym
                  then
                    let rec check_args = function
                      | [] -> Ok ()
                      | arg :: rest -> (
                          match arg with
                          | Core_ir.CLit _ | Core_ir.CDataCon _ | Core_ir.CStruct _
                          | Core_ir.CTuple _ ->
                              check_args rest
                          | _ -> (
                              match check_tm ctx bound arg with
                              | Error _ as e -> e
                              | Ok () -> check_args rest))
                    in
                    check_args args
                  else
                    Error
                      ("unknown or unregistered type constructor "
                     ^ Symbol.qualified sym))))

and check_nominal ctx bound (n : Core_ir.nominal) args =
  let env = ctx.env in
  match ctx.config.forbidden n.Core_ir.nominal_sym with
  | Some reason -> Error reason
  | None ->
      let subst tm = subst_nominal_args env n args tm in
      let key =
        Digest.to_hex
          (Lower_anf.abi_hash_of_ty
             (Core_ir.CTyCon (n.Core_ir.nominal_sym, [], args)))
      in
      if Hashtbl.mem ctx.seen key then Ok ()
      else begin
        Hashtbl.add ctx.seen key ();
        match n.Core_ir.nominal_kind with
        | Core_ir.Abstract ->
            if
              ctx.config.allow_persistent n.Core_ir.nominal_sym
              || ctx.config.allow_numeric n.Core_ir.nominal_sym
            then
              let params = nominal_type_params env n in
              let pairs =
                let rec go ps xs acc =
                  match (ps, xs) with
                  | p :: ps', x :: xs' -> go ps' xs' ((p, x) :: acc)
                  | _ -> List.rev acc
                in
                go params args []
              in
              let rec check_pairs = function
                | [] -> Ok ()
                | (p, arg) :: rest ->
                    if is_type_binder env p then
                      match check_tm ctx bound arg with
                      | Error _ as e -> e
                      | Ok () -> check_pairs rest
                    else check_pairs rest
              in
              check_pairs pairs
            else
              Error
                ("abstract type " ^ Symbol.qualified n.Core_ir.nominal_sym
               ^ " is not admitted as StateValue")
        | Core_ir.Trait _ ->
            Error
              ("trait dictionary " ^ Symbol.qualified n.Core_ir.nominal_sym
             ^ " contains closures and is not admitted as StateValue")
        | Core_ir.Effect _ ->
            Error
              ("effect handler " ^ Symbol.qualified n.Core_ir.nominal_sym
             ^ " is not admitted as StateValue")
        | Core_ir.Struct fields ->
            let fields = omega_fields fields in
            let rec check_fields bound = function
              | [] -> Ok ()
              | (f : Core_ir.field) :: rest -> (
                  let fty = subst f.Core_ir.field_binder.Core_ir.ty in
                  match check_tm ctx bound fty with
                  | Error _ as e -> e
                  | Ok () ->
                      check_fields
                        (SSet.add f.Core_ir.field_binder.Core_ir.var bound)
                        rest)
            in
            check_fields bound fields
        | Core_ir.Enum ctors ->
            let check_ctor (c : Core_ir.constructor) =
              let bound' =
                List.fold_left
                  (fun acc (b : Core_ir.binder) ->
                    SSet.add b.Core_ir.var acc)
                  bound c.Core_ir.ctor_implicits
              in
              let args_omega = omega_binders c.Core_ir.ctor_args in
              let rec check_ctors_args bound = function
                | [] -> Ok ()
                | (b : Core_ir.binder) :: rest -> (
                    match check_tm ctx bound (subst b.Core_ir.ty) with
                    | Error _ as e -> e
                    | Ok () -> check_ctors_args (SSet.add b.Core_ir.var bound) rest)
              in
              match check_ctors_args bound' args_omega with
              | Error _ as e -> e
              | Ok () -> (
                  match c.Core_ir.ctor_record with
                  | None -> Ok ()
                  | Some fields ->
                      let fields = omega_fields fields in
                      let rec check_fields bound = function
                        | [] -> Ok ()
                        | (f : Core_ir.field) :: rest -> (
                            let fty = subst f.Core_ir.field_binder.Core_ir.ty in
                            match check_tm ctx bound fty with
                            | Error _ as e -> e
                            | Ok () ->
                                check_fields
                                  (SSet.add
                                     f.Core_ir.field_binder.Core_ir.var bound)
                                  rest)
                      in
                      check_fields bound' fields)
            in
            let rec check_ctors = function
              | [] -> Ok ()
              | c :: rest -> (
                  match check_ctor c with
                  | Error _ as e -> e
                  | Ok () -> check_ctors rest)
            in
            check_ctors ctors
      end

let validate_state_type ?(config = default_validator_config) (env : Core_env.t)
    (ty : Core_ir.tm) : (unit, string) result =
  let ctx = { env; config; seen = Hashtbl.create 16 } in
  check_tm ctx SSet.empty ty

let is_state_type ?config env ty =
  match validate_state_type ?config env ty with Ok () -> true | Error _ -> false

(* ------------------------------------------------------------------ *)
(* Type pretty-printing                                                *)
(* ------------------------------------------------------------------ *)

let literal_repr = function
  | Literal.LUnit -> "()"
  | Literal.LBool b -> if b then "true" else "false"
  | Literal.LNat z -> Z.to_string z
  | Literal.LInt i -> Int64.to_string i
  | Literal.LFloat f ->
      let s = Printf.sprintf "%.12g" f in
      s
  | Literal.LChar c -> uchar_to_string c
  | Literal.LString s -> Printf.sprintf "%S" s

let repr_of_type_core (env : Core_env.t) (ty : Core_ir.tm) : string =
  let rec go depth tm =
    if depth <= 0 then "..." else
    match tm with
    | Core_ir.CVar v -> v.Symbol.orig_name
    | Core_ir.CGlobal (s, _) -> Symbol.qualified s
    | Core_ir.CSort _ -> "Type"
    | Core_ir.CEffRow _ -> "Effects"
    | Core_ir.CLit l -> literal_repr l
    | Core_ir.CLam _ -> "<lambda>"
    | Core_ir.CPi (b, eff, ret) ->
        let arrow =
          if Core_ir.is_empty_row eff then " -> " else " ->[...] "
        in
        "(" ^ go (depth - 1) b.Core_ir.ty ^ ")" ^ arrow ^ go (depth - 1) ret
    | Core_ir.CApp (f, _, a) ->
        go (depth - 1) f ^ " " ^ go (depth - 1) a
    | Core_ir.CLet { var; ty; rhs; body; _ } ->
        Printf.sprintf "let %s : %s = %s in %s" var.Symbol.orig_name
          (go (depth - 1) ty) (go (depth - 1) rhs) (go (depth - 1) body)
    | Core_ir.CLetRec (bindings, body) ->
        let bs =
          List.map
            (fun (v, _, rhs) -> v.Symbol.orig_name ^ " = " ^ go (depth - 1) rhs)
            bindings
        in
        "let rec " ^ String.concat " and " bs ^ " in " ^ go (depth - 1) body
    | Core_ir.CJoin { join_ty; rest; _ } ->
        go (depth - 1) join_ty ^ " join " ^ go (depth - 1) rest
    | Core_ir.CJump (l, args) ->
        "jump " ^ l.Symbol.orig_name ^ "("
        ^ String.concat ", " (List.map (go (depth - 1)) args)
        ^ ")"
    | Core_ir.CTupleTy ts ->
        "(" ^ String.concat ", " (List.map (go (depth - 1)) ts) ^ ")"
    | Core_ir.CTuple ts ->
        "(" ^ String.concat ", " (List.map (go (depth - 1)) ts) ^ ")"
    | Core_ir.CTupleProj (t, i) -> go (depth - 1) t ^ "." ^ string_of_int i
    | Core_ir.CTyCon (s, _, args) ->
        let name = Symbol.qualified s in
        if args = [] then name
        else
          name ^ " " ^ String.concat " "
            (List.map (go (depth - 1)) args)
    | Core_ir.CDataCon (s, _, args) ->
        Symbol.qualified s ^ "("
        ^ String.concat ", " (List.map (go (depth - 1)) args)
        ^ ")"
    | Core_ir.CStruct (s, _, fields) ->
        Symbol.qualified s ^ "{"
        ^ String.concat ", " (List.map (go (depth - 1)) fields)
        ^ "}"
    | Core_ir.CProj { target; field_idx; _ } ->
        go (depth - 1) target ^ "." ^ string_of_int field_idx
    | Core_ir.CMatch _ -> "<match>"
    | Core_ir.CMatchLit _ -> "<match>"
    | Core_ir.CPerform { eff_sym; args; _ } ->
        Symbol.qualified eff_sym ^ "("
        ^ String.concat ", " (List.map (go (depth - 1)) args)
        ^ ")"
    | Core_ir.CHandle _ -> "<handle>"
    | Core_ir.CMask _ -> "<mask>"
    | Core_ir.CIntrinsic (id, _, args) ->
        Intrinsic_id.to_string id ^ "("
        ^ String.concat ", " (List.map (go (depth - 1)) args)
        ^ ")"
  in
  let ty = try normalize_type env ty with _ -> ty in
  go 8 ty

let repr_of_type (env : Core_env.t) (ty : Core_ir.tm) : string =
  repr_of_type_core env ty

(* ------------------------------------------------------------------ *)
(* Nominal traversal over a type                                       *)
(* ------------------------------------------------------------------ *)

let nominals_in_type (env : Core_env.t) (ty : Core_ir.tm) : SSet.t =
  let seen = Hashtbl.create 16 in
  let acc = ref SSet.empty in
  let rec visit tm =
    let tm = normalize_type env tm in
    match tm with
    | Core_ir.CTupleTy ts -> List.iter visit ts
    | Core_ir.CTyCon (sym, _, args) ->
        visit_nominal sym args;
        List.iter visit args
    | Core_ir.CGlobal (sym, _) ->
        (match Core_env.find_nominal env sym with
        | Some _ -> visit_nominal sym []
        | None -> ())
        | Core_ir.CApp (f, _, a) -> visit f; visit a
    | _ -> ()
  and visit_nominal sym args =
    match Core_env.find_nominal env sym with
    | None -> ()
    | Some n ->
        acc := SSet.add sym !acc;
        let key =
          Digest.to_hex
            (Lower_anf.abi_hash_of_ty (Core_ir.CTyCon (sym, [], args)))
        in
        if Hashtbl.mem seen key then ()
        else begin
          Hashtbl.add seen key ();
          let subst tm = subst_nominal_args env n args tm in
          match n.Core_ir.nominal_kind with
          | Core_ir.Struct fields ->
              List.iter
                (fun (f : Core_ir.field) ->
                  visit (subst f.Core_ir.field_binder.Core_ir.ty))
                (omega_fields fields)
          | Core_ir.Enum ctors ->
              List.iter
                (fun (c : Core_ir.constructor) ->
                  List.iter
                    (fun (b : Core_ir.binder) -> visit (subst b.Core_ir.ty))
                    (omega_binders c.Core_ir.ctor_args);
                  match c.Core_ir.ctor_record with
                  | None -> ()
                  | Some fields ->
                      List.iter
                        (fun (f : Core_ir.field) ->
                          visit (subst f.Core_ir.field_binder.Core_ir.ty))
                        (omega_fields fields))
                ctors
          | Core_ir.Abstract | Core_ir.Trait _ | Core_ir.Effect _ -> ()
        end
  in
  visit ty;
  !acc

(* ------------------------------------------------------------------ *)
(* Runtime value rendering                                             *)
(* ------------------------------------------------------------------ *)

let safe_block_fields (v : Obj.t) : Obj.t array option =
  if Obj.is_int v then None
  else
    match Obj.tag v with
    | 0 -> Some (Array.init (Obj.size v) (fun i -> Obj.field v i))
    | _ -> None

let generic_value_repr ?(depth = 8) (v : Obj.t) : string =
  let rec go depth v =
    if depth <= 0 then "..."
    else if Obj.is_int v then string_of_int (Obj.obj v : int)
    else
      match Obj.tag v with
      | t when t = Obj.string_tag -> Printf.sprintf "%S" (Obj.obj v : string)
      | t when t = Obj.double_tag -> Printf.sprintf "%.12g" (Obj.obj v : float)
      | 0 ->
          let n = Obj.size v in
          let fields =
            List.init n (fun i -> go (depth - 1) (Obj.field v i))
          in
          "[" ^ String.concat ", " fields ^ "]"
      | _ -> "<opaque>"
  in
  go depth v

let rec value_repr_with_env (env : Core_env.t) (v : Obj.t) (ty : Core_ir.tm option) :
    string =
  match ty with
  | None -> generic_value_repr v
  | Some ty -> (
      let ty = normalize_type env ty in
      match ty with
      | Core_ir.CTupleTy ts -> (
          match safe_block_fields v with
          | Some arr when Array.length arr = List.length ts ->
              "("
              ^ String.concat ", "
                  (List.map2
                     (fun t x -> value_repr_with_env env x (Some t))
                     ts (Array.to_list arr))
              ^ ")"
          | _ -> generic_value_repr v)
      | Core_ir.CTyCon (sym, _, args) -> (
          match intrinsic_of_symbol env sym with
          | Some Intrinsic_id.Ty_bool -> (
              match safe_block_fields v with
              | Some arr when Array.length arr >= 1 && Obj.is_int arr.(0) ->
                  if (Obj.obj arr.(0) : int) = 1 then "true" else "false"
              | _ -> generic_value_repr v)
          | Some Intrinsic_id.Ty_nat ->
              (try Z.to_string (Obj.obj v : Z.t) with _ -> generic_value_repr v)
          | Some Intrinsic_id.Ty_int ->
              (try string_of_int (Obj.obj v : int) with _ -> generic_value_repr v)
          | Some Intrinsic_id.Ty_float ->
              (try Printf.sprintf "%.12g" (Obj.obj v : float) with _ -> generic_value_repr v)
          | Some Intrinsic_id.Ty_string ->
              (try Printf.sprintf "%S" (Obj.obj v : string) with _ -> generic_value_repr v)
          | Some Intrinsic_id.Ty_imm_bytes ->
              (try
                 Printf.sprintf "ImmBytes(%d)"
                   (String.length (Obj.obj v : string))
               with _ -> generic_value_repr v)
          | Some Intrinsic_id.Ty_char ->
              (try uchar_to_string (Obj.obj v : Uchar.t)
               with _ -> generic_value_repr v)
          | Some Intrinsic_id.Ty_unit -> "()"
          | Some Intrinsic_id.Ty_array -> (
              match safe_block_fields v with
              | Some arr ->
                  let elem_ty = match args with a :: _ -> Some a | [] -> None in
                  "["
                  ^ String.concat ", "
                      (Array.to_list
                         (Array.map
                            (fun x -> value_repr_with_env env x elem_ty)
                            arr))
                  ^ "]"
              | None -> generic_value_repr v)
          | Some _ -> generic_value_repr v
          | None -> (
              match Core_env.find_nominal env sym with
              | Some n -> value_repr_nominal env n args v
              | None -> generic_value_repr v))
      | _ -> generic_value_repr v)

and value_repr_nominal (env : Core_env.t) (n : Core_ir.nominal)
    (args : Core_ir.tm list) (v : Obj.t) : string =
  let subst tm = subst_nominal_args env n args tm in
  match n.Core_ir.nominal_kind with
  | Core_ir.Struct fields ->
      let fs = omega_fields fields in
      let nf = List.length fs in
      (match safe_block_fields v with
      | Some _ when nf = 0 -> "{}"
      | Some arr when Array.length arr = nf ->
          let items =
            List.mapi
              (fun i (f : Core_ir.field) ->
                f.Core_ir.field_name ^ " = "
                ^ value_repr_with_env env arr.(i)
                    (Some (subst f.Core_ir.field_binder.Core_ir.ty)))
              fs
          in
          "{" ^ String.concat ", " items ^ "}"
      | _ when nf = 1 ->
          let f = List.hd fs in
          "{" ^ f.Core_ir.field_name ^ " = "
          ^ value_repr_with_env env v
              (Some (subst f.Core_ir.field_binder.Core_ir.ty))
          ^ "}"
      | _ -> generic_value_repr v)
  | Core_ir.Enum ctors ->
      let render_ctor tag payload =
        match List.nth_opt ctors tag with
        | None -> "<ctor " ^ string_of_int tag ^ ">"
        | Some (c : Core_ir.constructor) ->
            let types =
              match c.Core_ir.ctor_record with
              | Some fields ->
                  List.map
                    (fun (f : Core_ir.field) ->
                      subst f.Core_ir.field_binder.Core_ir.ty)
                    (omega_fields fields)
              | None ->
                  List.map
                    (fun (b : Core_ir.binder) -> subst b.Core_ir.ty)
                    (omega_binders c.Core_ir.ctor_args)
            in
            let name = c.Core_ir.ctor_sym.Symbol.orig_name in
            if types = [] then name
            else if List.length types = List.length payload then
              name ^ "("
              ^ String.concat ", "
                  (List.map2
                     (fun t x -> value_repr_with_env env x (Some t))
                     types payload)
              ^ ")"
            else name ^ "(...)"
      in
      (match safe_block_fields v with
      | Some arr when Array.length arr >= 1 && Obj.is_int arr.(0) ->
          let tag = (Obj.obj arr.(0) : int) in
          let payload =
            Array.to_list (Array.sub arr 1 (Array.length arr - 1))
          in
          render_ctor tag payload
      | None -> render_ctor 0 [ v ]
      | _ -> generic_value_repr v)
  | Core_ir.Abstract | Core_ir.Trait _ | Core_ir.Effect _ ->
      generic_value_repr v

(* ------------------------------------------------------------------ *)
(* State store                                                         *)
(* ------------------------------------------------------------------ *)

type slot = {
  slot_sym : Symbol.t;
  slot_module_path : string list;
  mutable slot_type : Core_ir.tm option;
  mutable slot_type_repr : string;
  mutable slot_contract_hash : Digest.t;
  slot_cell : Obj.t ref;
  mutable slot_init : unit -> Obj.t;
}

type slot_view = {
  state_sym : string;
  state_name : string;
  module_path : string list;
  type_repr : string;
  value_repr : string;
  contract_hash : string;
  schema_epoch : int;
}

type t = {
  slots : (int, slot) Hashtbl.t;
  migrators : (int, Obj.t -> Obj.t) Hashtbl.t;
  mutable renderer : Obj.t -> Core_ir.tm option -> string;
}

let create ?(renderer = fun v _ -> generic_value_repr v) () : t =
  { slots = Hashtbl.create 16; migrators = Hashtbl.create 8; renderer }

let set_renderer (t : t) (f : Obj.t -> Core_ir.tm option -> string) : unit =
  t.renderer <- f

let register_state (t : t) ~(sym : Symbol.t) ~(module_path : string list)
    ?(ty : Core_ir.tm option) ~(type_repr : string) ~(contract_hash : Digest.t)
    ~(cell : Obj.t ref) ~(init : unit -> Obj.t) () : slot =
  let slot =
    match Hashtbl.find_opt t.slots sym.Symbol.id with
    | Some existing ->
        existing.slot_type <- ty;
        existing.slot_type_repr <- type_repr;
        existing.slot_contract_hash <- contract_hash;
        existing.slot_init <- init;
        existing
    | None ->
        let slot =
          {
            slot_sym = sym;
            slot_module_path = module_path;
            slot_type = ty;
            slot_type_repr = type_repr;
            slot_contract_hash = contract_hash;
            slot_cell = cell;
            slot_init = init;
          }
        in
        Hashtbl.replace t.slots sym.Symbol.id slot;
        slot
  in
  slot

let find_slot (t : t) (sym : Symbol.t) : slot option =
  Hashtbl.find_opt t.slots sym.Symbol.id

let all_slots (t : t) : slot list =
  Hashtbl.fold (fun _ s acc -> s :: acc) t.slots []
  |> List.sort (fun a b -> Symbol.compare a.slot_sym b.slot_sym)

let get_value (t : t) (sym : Symbol.t) : Obj.t option =
  Option.map (fun s -> !(s.slot_cell)) (find_slot t sym)

let set_value (t : t) (sym : Symbol.t) (v : Obj.t) : unit =
  match find_slot t sym with
  | Some s -> s.slot_cell := v
  | None -> invalid_arg ("State_store.set_value: unknown state " ^ Symbol.qualified sym)

let update_slot_metadata (t : t) (sym : Symbol.t) ?(ty : Core_ir.tm option)
    ~type_repr ~contract_hash ?(init : (unit -> Obj.t) option) () : unit =
  match find_slot t sym with
  | None -> ()
  | Some slot ->
      (match ty with Some _ -> slot.slot_type <- ty | None -> ());
      slot.slot_type_repr <- type_repr;
      slot.slot_contract_hash <- contract_hash;
      Option.iter (fun f -> slot.slot_init <- f) init;
      ignore t

let value_repr (t : t) (v : Obj.t) (ty : Core_ir.tm option) : string =
  t.renderer v ty

let inspect_state (t : t) ?(module_path : string list option)
    ?(state_name : string option) () : slot_view list =
  all_slots t
  |> List.filter (fun (s : slot) ->
         let module_ok =
           match module_path with
           | None -> true
           | Some path -> path = s.slot_module_path
         in
         let name_ok =
           match state_name with
           | None -> true
           | Some name ->
               String.equal s.slot_sym.Symbol.orig_name name
               || String.equal (Symbol.qualified s.slot_sym) name
               || String.equal
                    (String.concat "." (s.slot_module_path @ [ s.slot_sym.Symbol.orig_name ]))
                    name
         in
         module_ok && name_ok)
  |> List.map (fun (s : slot) ->
         {
           state_sym = Symbol.qualified s.slot_sym;
           state_name = s.slot_sym.Symbol.orig_name;
           module_path = s.slot_module_path;
           type_repr = s.slot_type_repr;
           value_repr = value_repr t !(s.slot_cell) s.slot_type;
           contract_hash = Digest.to_hex s.slot_contract_hash;
           schema_epoch = Mafuyu_runtime.Kernel_state.current_epoch ();
         })

let reset_state (t : t) (sym : Symbol.t) : Obj.t =
  match find_slot t sym with
  | None ->
      invalid_arg ("State_store.reset_state: unknown state " ^ Symbol.qualified sym)
  | Some slot ->
      let v = slot.slot_init () in
      slot.slot_cell := v;
      v

let register_migrator (t : t) (type_sym : Symbol.t) (f : Obj.t -> Obj.t) : unit =
  Hashtbl.replace t.migrators type_sym.Symbol.id f

let find_migrator (t : t) (type_sym : Symbol.t) : (Obj.t -> Obj.t) option =
  Hashtbl.find_opt t.migrators type_sym.Symbol.id
