(* Layer 3 §4.2: OCaml 5 native code generator.

   The emitter lowers `Anf_ir.modul` values into a single, self-contained
   OCaml source file which links against `Mafuyu_runtime` and `zarith`.
   Every Mafuyu value is represented by an `Obj.t` runtime word; typed
   runtime services are reached through explicit, paired
   `Mafuyu_runtime.Erased_boundary` conversions at the boundary.  This mirrors
   the erased representation exactly: unboxed nominal values are the payload
   itself, nominal records are flat blocks and nominal constructors are a
   tagged block whose field 0 is the constructor tag.

   All code in this module is pure string generation; it never executes
   generated code.  The companion `Build_driver` writes the source and invokes
   `ocamlopt`. *)

open Anf_ir

exception Emit_error of string

type options = {
  deny_todo : bool;
  on_todo : string -> unit;
  entry : Symbol.t option;
  print_result : bool;
}

let default_options =
  {
    deny_todo = false;
    on_todo = (fun message -> prerr_endline ("warning: " ^ message));
    entry = None;
    print_result = true;
  }

type fun_info = {
  fi_sym : Symbol.t;
  fi_params : Symbol.t list;
  fi_body : anf_expr;
  fi_module : string list;
}

type ctor_info = { ci_tag : int; ci_arity : int }

type ctx = {
  funs : (Symbol.t, fun_info) Hashtbl.t;
  fun_order : Symbol.t list;
  states : (Symbol.t, anf_expr) Hashtbl.t;
  state_order : Symbol.t list;
  ctors : (Symbol.t, ctor_info) Hashtbl.t;
  layouts : (Symbol.t, type_layout) Hashtbl.t;
  bool_false : int;
  bool_true : int;
  option_none : int;
  option_some : int;
  opts : options;
  mutable counter : int;
  mutable loc : string;
}

let fresh ctx prefix =
  let n = ctx.counter in
  ctx.counter <- n + 1;
  Printf.sprintf "__%s_%d" prefix n

let var_name (s : Symbol.t) = Printf.sprintf "mfv_%d" s.Symbol.id
let fun_name (s : Symbol.t) = Printf.sprintf "mff_%d" s.Symbol.id
let state_name (s : Symbol.t) = Printf.sprintf "mfs_%d" s.Symbol.id
let join_name (s : Symbol.t) = Printf.sprintf "mfj_%d" s.Symbol.id

let qualified (s : Symbol.t) = String.concat "." (s.Symbol.module_path @ [ s.Symbol.orig_name ])

let indent level = String.make (level * 2) ' '

let ocaml_string s =
  let buffer = Buffer.create (String.length s + 2) in
  Buffer.add_char buffer '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string buffer "\\\""
      | '\\' -> Buffer.add_string buffer "\\\\"
      | '\n' -> Buffer.add_string buffer "\\n"
      | '\t' -> Buffer.add_string buffer "\\t"
      | '\r' -> Buffer.add_string buffer "\\r"
      | c when Char.code c < 32 || Char.code c = 127 ->
          Buffer.add_string buffer (Printf.sprintf "\\%03d" (Char.code c))
      | c -> Buffer.add_char buffer c)
    s;
  Buffer.add_char buffer '"';
  Buffer.contents buffer

let nat_literal (z : Z.t) = Printf.sprintf "(Z.of_string %S)" (Z.to_string z)

(* 63-bit two's-complement Int literal, reduced at compile time. *)
let int_literal (n : int64) =
  let z = Z.of_int64 n in
  let modulus = Z.shift_left Z.one 63 in
  let half = Z.shift_left Z.one 62 in
  let v = Z.erem z modulus in
  let v = if Z.geq v half then Z.sub v modulus else v in
  string_of_int (Z.to_int v)

let float_literal (f : float) =
  Printf.sprintf "(Int64.float_of_bits 0x%LxL)" (Int64.bits_of_float f)

let char_literal (u : Uchar.t) =
  Printf.sprintf "(Uchar.of_int %d)" (Uchar.to_int u)

(* ------------------------------------------------------------------ *)
(* Collection and ordering                                            *)
(* ------------------------------------------------------------------ *)

let collect (opts : options) (moduls : modul list) : ctx =
  let funs = Hashtbl.create 128 in
  let fun_order = ref [] in
  let states = Hashtbl.create 32 in
  let state_order = ref [] in
  let ctors = Hashtbl.create 64 in
  let layouts = Hashtbl.create 64 in
  List.iter
    (fun (m : modul) ->
      List.iter
        (fun (d : anf_fun_decl) ->
          if not (Hashtbl.mem funs d.sym) then fun_order := d.sym :: !fun_order;
          Hashtbl.replace funs d.sym
            {
              fi_sym = d.sym;
              fi_params = d.params;
              fi_body = d.body;
              fi_module = m.module_path;
            })
        m.funs;
      List.iter
        (fun ((sym, _digest, init) : anf_state_decl) ->
          if not (Hashtbl.mem states sym) then state_order := sym :: !state_order;
          Hashtbl.replace states sym init)
        m.states;
      List.iter
        (fun (sym, layout) ->
          Hashtbl.replace layouts sym layout;
          match layout with
          | Boxed_enum { ctors = cs; _ } ->
              List.iter
                (fun (c : constructor_layout) ->
                  Hashtbl.replace ctors c.ctor_sym
                    { ci_tag = c.ctor_tag; ci_arity = c.ctor_arity })
                cs
          | Unboxed_single | Boxed_struct _ | Abstract_layout -> ())
        m.layouts)
    moduls;
  {
    funs;
    fun_order = List.rev !fun_order;
    states;
    state_order = List.rev !state_order;
    ctors;
    layouts;
    bool_false = 0;
    bool_true = 1;
    option_none = 0;
    option_some = 1;
    opts;
    counter = 0;
    loc = "<unknown>";
  }

let add_dep ctx set sym =
  ignore ctx;
  if Hashtbl.mem ctx.funs sym then set := Symbol.Set.add sym !set

let rec scan_atom ctx set = function
  | AVar _ -> ()
  | ALit _ -> ()
  | AGlobal (sym, _) -> add_dep ctx set sym

and scan_expr ctx set = function
  | AReturn a -> scan_atom ctx set a
  | ALet (_, c, rest) ->
      scan_comp ctx set c;
      scan_expr ctx set rest
  | AJoin { join_body; rest; _ } ->
      scan_expr ctx set join_body;
      scan_expr ctx set rest
  | AJump (_, args) -> List.iter (scan_atom ctx set) args
  | ASwitch { scrut; cases; default } ->
      scan_atom ctx set scrut;
      List.iter (fun (_, e) -> scan_expr ctx set e) cases;
      Option.iter (scan_expr ctx set) default
  | ASwitchLit { scrut; cases; default } ->
      scan_atom ctx set scrut;
      List.iter (fun (_, e) -> scan_expr ctx set e) cases;
      Option.iter (scan_expr ctx set) default
  | ASwitchNat { scrut; zero_case; succ_case; _ } ->
      scan_atom ctx set scrut;
      scan_expr ctx set zero_case;
      scan_expr ctx set succ_case

and scan_comp ctx set = function
  | CAtom a -> scan_atom ctx set a
  | CCall { fn; args; _ } ->
      scan_atom ctx set fn;
      List.iter (scan_atom ctx set) args
  | CMakeClosure { fn; captures } ->
      add_dep ctx set fn;
      List.iter (scan_atom ctx set) captures
  | CMakeTuple args -> List.iter (scan_atom ctx set) args
  | CTupleProj { target; _ } -> scan_atom ctx set target
  | CMakeStruct (_, args) -> List.iter (scan_atom ctx set) args
  | CMakeCtor { args; _ } -> List.iter (scan_atom ctx set) args
  | CField { target; _ } -> scan_atom ctx set target
  | CCtorField { target; _ } -> scan_atom ctx set target
  | CPerform { args; _ } -> List.iter (scan_atom ctx set) args
  | CHandle h ->
      List.iter
        (fun (handler : anf_eff_handler) ->
          List.iter
            (fun (op : anf_handler_op) -> scan_expr ctx set op.op_body)
            handler.ops)
        h.handlers;
      scan_expr ctx set h.body_expr;
      scan_expr ctx set h.ret_expr
  | CMask { body_fn; captures; _ } ->
      add_dep ctx set body_fn;
      List.iter (scan_atom ctx set) captures
  | CIntrinsic (_, args) -> List.iter (scan_atom ctx set) args
  | CExtOcaml { args; _ } -> List.iter (scan_atom ctx set) args
  | CNatSucc a -> scan_atom ctx set a

let deps_of ctx sym =
  match Hashtbl.find_opt ctx.funs sym with
  | None -> []
  | Some info ->
      let set = ref Symbol.Set.empty in
      scan_expr ctx set info.fi_body;
      Symbol.Set.elements !set

(* Tarjan SCCs, emitted dependency-first. *)
let strongly_connected ctx =
  let index = Hashtbl.create 64 in
  let low = Hashtbl.create 64 in
  let on_stack = Hashtbl.create 64 in
  let stack = ref [] in
  let next = ref 0 in
  let out = ref [] in
  let rec visit v =
    Hashtbl.replace index v !next;
    Hashtbl.replace low v !next;
    incr next;
    stack := v :: !stack;
    Hashtbl.replace on_stack v true;
    List.iter
      (fun w ->
        if not (Hashtbl.mem index w) then begin
          visit w;
          Hashtbl.replace low v
            (min (Hashtbl.find low v) (Hashtbl.find low w))
        end
        else if Hashtbl.find_opt on_stack w = Some true then
          Hashtbl.replace low v
            (min (Hashtbl.find low v) (Hashtbl.find index w)))
      (deps_of ctx v);
    if Hashtbl.find low v = Hashtbl.find index v then begin
      let component = ref [] in
      let rec pop () =
        match !stack with
        | [] -> ()
        | w :: rest ->
            stack := rest;
            Hashtbl.replace on_stack w false;
            component := w :: !component;
            if not (Symbol.equal w v) then pop ()
      in
      pop ();
      out := !component :: !out
    end
  in
  List.iter (fun v -> if not (Hashtbl.mem index v) then visit v) ctx.fun_order;
  List.rev !out

(* ------------------------------------------------------------------ *)
(* Atom and expression generation                                     *)
(* ------------------------------------------------------------------ *)

let fn_arity ctx sym =
  match Hashtbl.find_opt ctx.funs sym with
  | Some info -> List.length info.fi_params
  | None -> 0

let closure_literal _ctx sym arity =
  let f = fun_name sym in
  let apply =
    if arity = 0 then Printf.sprintf "(fun (_ : Obj.t array) -> %s)" f
    else
      let accesses =
        List.init arity (fun i -> Printf.sprintf "%s.(%d)" "args" i)
        |> String.concat " "
      in
      Printf.sprintf "(fun (args : Obj.t array) -> %s %s)" f accesses
  in
  Printf.sprintf "({ mf_arity = %d; mf_apply = %s } : mf_fn)" arity apply

let ctor_value ctx sym =
  match Hashtbl.find_opt ctx.ctors sym with
  | Some info when info.ci_arity = 0 ->
      Printf.sprintf "(mf_ctor %d [||])" info.ci_tag
  | Some info ->
      raise
        (Emit_error
           (Printf.sprintf
              "constructor %s with arity %d used as a value"
              (qualified sym) info.ci_arity))
  | None ->
      if Hashtbl.mem ctx.layouts sym then
        raise
          (Emit_error
             (Printf.sprintf "constructor %s has no boxed tag" (qualified sym)))
      else
        raise
          (Emit_error
             (Printf.sprintf "unknown constructor %s" (qualified sym)))

let rec gen_atom ctx = function
  | AVar sym -> var_name sym
  | ALit (Literal.LUnit) -> "mf_unit"
  | ALit (Literal.LBool true) -> "mf_true"
  | ALit (Literal.LBool false) -> "mf_false"
  | ALit (Literal.LNat z) -> Printf.sprintf "(mf_box %s)" (nat_literal z)
  | ALit (Literal.LInt n) ->
      Printf.sprintf "(mf_box (%s : int))" (int_literal n)
  | ALit (Literal.LFloat f) -> Printf.sprintf "(mf_box %s)" (float_literal f)
  | ALit (Literal.LChar u) -> Printf.sprintf "(mf_box %s)" (char_literal u)
  | ALit (Literal.LString s) -> Printf.sprintf "(mf_box %s)" (ocaml_string s)
  | AGlobal (sym, _) -> (
      if Hashtbl.mem ctx.ctors sym then ctor_value ctx sym
      else if Hashtbl.mem ctx.states sym then
        Printf.sprintf "(Erased_boundary.cast %s)" (state_name sym)
      else
        match Hashtbl.find_opt ctx.funs sym with
        | Some info when info.fi_params = [] -> fun_name sym
        | Some info ->
            Printf.sprintf "(mf_box %s)"
              (closure_literal ctx sym (List.length info.fi_params))
        | None ->
            raise
              (Emit_error
                 (Printf.sprintf "unknown global %s" (qualified sym))))

and gen_call ctx fn args =
  let args = List.map (gen_atom ctx) args in
  let array = Printf.sprintf "[| %s |]" (String.concat "; " args) in
  match fn with
  | AGlobal (sym, _) when Hashtbl.mem ctx.funs sym -> (
      let arity = fn_arity ctx sym in
      let supplied = List.length args in
      if arity > 0 && supplied = arity then
        Printf.sprintf "%s %s" (fun_name sym) (String.concat " " args)
      else if arity > 0 then
        Printf.sprintf "mf_apply %s %s"
          (closure_literal ctx sym arity)
          array
      else
        Printf.sprintf "mf_apply (mf_unbox (%s) : mf_fn) %s"
          (gen_atom ctx fn) array)
  | _ ->
      Printf.sprintf "mf_apply (mf_unbox (%s) : mf_fn) %s"
        (gen_atom ctx fn) array

and gen_block ctx args =
  match args with
  | [] -> "mf_unit"
  | [ a ] -> gen_atom ctx a
  | _ ->
      Printf.sprintf "(mf_box [| %s |])"
        (String.concat "; " (List.map (gen_atom ctx) args))


and gen_lit_eq ctx value lit =
  match lit with
  | Literal.LUnit -> "true"
  | Literal.LBool b ->
      let tag = if b then ctx.bool_true else ctx.bool_false in
      Printf.sprintf "(mf_tag (%s) = %d)" value tag
  | Literal.LNat z ->
      Printf.sprintf "(Z.equal (mf_unbox (%s) : Z.t) %s)" value (nat_literal z)
  | Literal.LInt n ->
      Printf.sprintf "((mf_unbox (%s) : int) = %s)" value (int_literal n)
  | Literal.LFloat f ->
      Printf.sprintf
        "(Int64.equal (Int64.bits_of_float (mf_unbox (%s) : float)) 0x%LxL)"
        value (Int64.bits_of_float f)
  | Literal.LChar u ->
      Printf.sprintf "(Uchar.equal (mf_unbox (%s) : Uchar.t) %s)" value
        (char_literal u)
  | Literal.LString s ->
      Printf.sprintf "(String.equal (mf_unbox (%s) : string) %s)" value
        (ocaml_string s)

let rec gen_expr ctx level = function
  | AReturn atom -> gen_atom ctx atom
  | ALet (sym, comp, rest) ->
      let value = gen_comp ctx (level + 1) comp in
      Printf.sprintf "let %s : Obj.t = %s in\n%s%s"
        (var_name sym) value (indent level) (gen_expr ctx level rest)
  | AJoin { label; params; join_body; rest } ->
      let f = join_name label in
      let params =
        String.concat ""
          (List.map
             (fun p -> Printf.sprintf " (%s : Obj.t)" (var_name p))
             params)
      in
      Printf.sprintf
        "let rec %s%s : Obj.t =\n%s%s\n%sin\n%s%s"
        f params (indent (level + 1))
        (gen_expr ctx (level + 1) join_body)
        (indent level) (indent level) (gen_expr ctx level rest)
  | AJump (label, args) ->
      Printf.sprintf "%s%s" (join_name label)
        (String.concat ""
           (List.map (fun a -> " " ^ gen_atom ctx a) args))
  | ASwitch { scrut; cases; default } ->
      let scrut = gen_atom ctx scrut in
      let branches =
        List.map
          (fun (tag, expr) ->
            Printf.sprintf "| %d ->\n%s%s" tag (indent (level + 2))
              (gen_expr ctx (level + 2) expr))
          cases
      in
      let fallback =
        match default with
        | Some expr ->
            Printf.sprintf "| _ ->\n%s%s" (indent (level + 2))
              (gen_expr ctx (level + 2) expr)
        | None ->
            Printf.sprintf
              "| _ -> invalid_arg \"mafuyu: unhandled constructor tag\""
      in
      Printf.sprintf "(match %s with\n%s%s\n%s)"
        (Printf.sprintf "(mf_tag (%s))" scrut)
        (indent (level + 1))
        (String.concat "\n" (branches @ [ fallback ]))
        (indent level)
  | ASwitchLit { scrut; cases; default } ->
      let scrut_name = fresh ctx "lit" in
      let rec chain = function
        | [] -> (
            match default with
            | Some expr -> gen_expr ctx (level + 1) expr
            | None -> "invalid_arg \"mafuyu: unhandled literal\"")
        | (lit, expr) :: rest ->
            Printf.sprintf "if %s then\n%s%s\n%selse\n%s%s"
              (gen_lit_eq ctx scrut_name lit)
              (indent (level + 2)) (gen_expr ctx (level + 2) expr)
              (indent (level + 1)) (indent (level + 1)) (chain rest)
      in
      Printf.sprintf "let %s : Obj.t = %s in\n%s%s" scrut_name
        (gen_atom ctx scrut) (indent level) (chain cases)
  | ASwitchNat { scrut; zero_case; succ_var; succ_case } ->
      let scrut_name = fresh ctx "nat" in
      Printf.sprintf
        "let %s : Obj.t = %s in\n\
         %sif Z.equal (mf_unbox %s : Z.t) Z.zero then\n%s%s\n\
         %selse\n%slet %s : Obj.t = mf_box (Z.pred (mf_unbox %s : Z.t)) in\n%s%s"
        scrut_name (gen_atom ctx scrut) (indent level) scrut_name
        (indent (level + 1)) (gen_expr ctx (level + 1) zero_case)
        (indent level) (indent (level + 1)) (var_name succ_var) scrut_name
        (indent (level + 2)) (gen_expr ctx (level + 2) succ_case)

and gen_comp ctx level comp =
  match comp with
  | CAtom atom -> gen_atom ctx atom
  | CCall { fn; args; _ } -> gen_call ctx fn args
  | CMakeClosure { fn; captures } ->
      let total = fn_arity ctx fn in
      let arity = max 0 (total - List.length captures) in
      let captures_s =
        String.concat " " (List.map (fun a -> gen_atom ctx a) captures)
      in
      if List.length captures = 0 then
        Printf.sprintf "(mf_box %s)" (closure_literal ctx fn arity)
      else
        let accesses =
          List.init arity (fun i -> Printf.sprintf "args.(%d)" i)
          |> String.concat " "
        in
        let call =
          if arity = 0 then
            Printf.sprintf "%s %s" (fun_name fn) captures_s
          else
            Printf.sprintf "%s %s %s" (fun_name fn) captures_s accesses
        in
        Printf.sprintf
          "(mf_box ({ mf_arity = %d; mf_apply = (fun (args : Obj.t array) -> %s) } : mf_fn))"
          arity call
  | CMakeTuple args -> gen_block ctx args
  | CTupleProj { target; idx } ->
      Printf.sprintf "(mf_proj (%s) %d)" (gen_atom ctx target) idx
  | CMakeStruct (sym, args) -> (
      match Hashtbl.find_opt ctx.layouts sym with
      | Some Unboxed_single -> (
          match args with
          | [ a ] -> gen_atom ctx a
          | _ ->
              raise
                (Emit_error
                   (Printf.sprintf
                      "unboxed struct %s has %d runtime fields"
                      (qualified sym) (List.length args))))
      | Some (Boxed_struct { runtime_indices; runtime_fields }) ->
          let expected = runtime_indices + runtime_fields in
          if expected <> List.length args then
            raise
              (Emit_error
                 (Printf.sprintf
                    "struct %s has %d runtime fields, layout says %d"
                    (qualified sym) (List.length args) expected));
          if expected = 1 then
            match args with
            | [ a ] -> Printf.sprintf "(mf_box [| %s |])" (gen_atom ctx a)
            | _ ->
                raise
                  (Emit_error
                     (Printf.sprintf "struct %s lost its runtime field"
                        (qualified sym)))
          else gen_block ctx args
      | Some (Boxed_enum _) ->
          raise
            (Emit_error
               (Printf.sprintf "struct constructor %s is an enum" (qualified sym)))
      | Some Abstract_layout | None -> gen_block ctx args)
  | CMakeCtor { ctor; tag; unboxed; args } ->
      if unboxed then
        match args with
        | [ a ] -> gen_atom ctx a
        | _ ->
            raise
              (Emit_error
                 (Printf.sprintf
                    "unboxed constructor %s has %d runtime arguments"
                    (qualified ctor) (List.length args)))
      else
        Printf.sprintf "(mf_ctor %d [| %s |])" tag
          (String.concat "; " (List.map (gen_atom ctx) args))
  | CField { target; idx; unboxed } ->
      if unboxed then gen_atom ctx target
      else Printf.sprintf "(mf_proj (%s) %d)" (gen_atom ctx target) idx
  | CCtorField { target; idx; unboxed; ctor_tag = _ } ->
      if unboxed then gen_atom ctx target
      else Printf.sprintf "(mf_proj (%s) %d)" (gen_atom ctx target) (idx + 1)
  | CPerform { eff_sym; op_idx; args } ->
      Printf.sprintf
        "(Evv.perform ~eff_sym:%d ~op_idx:%d ~args:[| %s |])"
        eff_sym.Symbol.id op_idx
        (String.concat "; " (List.map (gen_atom ctx) args))
  | CHandle bundle -> gen_handle ctx level bundle
  | CMask { skip; eff_sym; body_fn; captures } ->
      let args =
        String.concat " "
          (List.map (fun a -> gen_atom ctx a) captures)
      in
      let call =
        if Hashtbl.mem ctx.funs body_fn then
          let arity = fn_arity ctx body_fn in
          let supplied = List.length captures in
          if arity = supplied + 1 then
            Printf.sprintf "%s %smf_unit" (fun_name body_fn)
              (if args = "" then "" else args ^ " ")
          else
            Printf.sprintf "mf_apply (mf_unbox (%s) : mf_fn) [| %s |]"
              (gen_atom ctx (AGlobal (body_fn, Digest.string "")))
              (String.concat "; "
                 (List.map (gen_atom ctx) captures @ [ "mf_unit" ]))
        else
          Printf.sprintf "mf_apply (mf_unbox (%s) : mf_fn) [| %s |]"
            (gen_atom ctx (AGlobal (body_fn, Digest.string "")))
            (String.concat "; " (List.map (gen_atom ctx) captures @ [ "mf_unit" ]))
      in
      Printf.sprintf "(Evv.mask ~skip:%d ~eff_sym:%d (fun () -> %s))" skip
        eff_sym.Symbol.id call
  | CIntrinsic (id, args) -> gen_intrinsic ctx id args
  | CExtOcaml { raw_code; args } -> (
      match args with
      | [] -> Printf.sprintf "(mf_box (%s))" raw_code
      | _ ->
          let args =
            String.concat " "
              (List.map
                 (fun a -> Printf.sprintf "(mf_unbox (%s))" (gen_atom ctx a))
                 args)
          in
          Printf.sprintf "(mf_box ((%s) %s))" raw_code args)
  | CNatSucc atom ->
      Printf.sprintf "(mf_box (Z.succ (mf_unbox (%s) : Z.t)))"
        (gen_atom ctx atom)

and gen_handle ctx level (h : anf_handler_bundle) =
  let outer = fresh ctx "outer" in
  let result = fresh ctx "result" in
  let ret_name = fresh ctx "ret" in
  let buf = Buffer.create 256 in
  let entries = ref [] in
  let wrappers = ref [] in
  let add_entry s = Buffer.add_string buf s in
  List.iter
    (fun (handler : anf_eff_handler) ->
      let eff_sym = handler.eff_sym.Symbol.id in
      match handler.tier with
      | Anf_tier_tail_ops ->
          let ops = gen_tail_ops ctx level handler in
          let name = fresh ctx "entry" in
          add_entry
            (Printf.sprintf
               "let %s : Fiber_ctx.ev_entry =\n  { eff_sym = %d; handler = Fiber_ctx.Tail_ops %s; parent_evv = %s } in\n"
               name eff_sym ops outer);
          entries := !entries @ [ name ]
      | Anf_tier_abort ->
          let prompt = fresh ctx "prompt" in
          let name = fresh ctx "entry" in
          add_entry
            (Printf.sprintf
               "let %s : int = Fiber_ctx.fresh_prompt_id () in\nlet %s : Fiber_ctx.ev_entry =\n  { eff_sym = %d; handler = Fiber_ctx.Abort_prompt %s; parent_evv = %s } in\n"
               prompt name eff_sym prompt outer);
          entries := !entries @ [ name ];
          wrappers := !wrappers @ [ ("abort", prompt, handler) ]
      | Anf_tier_ctl_scoped | Anf_tier_ctl_detached ->
          let name = fresh ctx "entry" in
          add_entry
            (Printf.sprintf
               "let %s : Fiber_ctx.ev_entry =\n  Evv.make_deep_entry ~parent_evv:%s ~eff_sym:%d () in\n"
               name outer eff_sym);
          entries := !entries @ [ name ];
          wrappers := !wrappers @ [ ("deep", name, handler) ])
    h.handlers;
  let entries_list =
    match !entries with
    | [] -> "[]"
    | xs -> Printf.sprintf "[ %s ]" (String.concat "; " xs)
  in
  let body = gen_expr ctx (level + 1) h.body_expr in
  let ret_fn = fresh ctx "retfn" in
  let ret_binding =
    Printf.sprintf
      "let %s (v : Obj.t) : Obj.t =\n  Evv.with_evv %s (fun () ->\n    let %s : Obj.t = v in\n    %s) in\n"
      ret_fn outer (var_name h.ret_var)
      (gen_expr ctx (level + 2) h.ret_expr)
  in
  let wrapped =
    ref
      (Printf.sprintf "let %s : Obj.t = %s in\n%s %s" ret_name body ret_fn
         ret_name)
  in
  List.iter
    (fun (kind, name, handler) ->
      match kind with
      | "abort" ->
          let dispatch = gen_abort_dispatch ctx (level + 2) handler in
          wrapped :=
            Printf.sprintf
              "Evv.with_abort_prompt ~prompt_id:%s ~on_abort:%s (fun () ->\n%s)"
              name dispatch !wrapped
      | _ ->
          let dispatch = gen_deep_dispatch ctx (level + 2) handler in
          wrapped :=
            Printf.sprintf
              "Evv.with_deep_prompt ~entry:%s ~on_op:%s (fun () ->\n%s)"
              name dispatch !wrapped)
    !wrappers;
  let invoke =
    Printf.sprintf "Evv.with_evv (%s @ %s) (fun () ->\n%s)"
      entries_list outer !wrapped
  in
  Printf.sprintf
    "let %s : Fiber_ctx.ev_entry list = (Fiber_ctx.current ()).Fiber_ctx.evv in\n%s%slet %s : Obj.t = %s in\n%s"
    outer (Buffer.contents buf) ret_binding result invoke result

and handler_params _ctx params =
  let bindings =
    List.mapi
      (fun i p ->
        Printf.sprintf "let %s : Obj.t = args.(%d) in\n" (var_name p) i)
      params
  in
  String.concat "" bindings

and k_binding _ctx raw_var = function
  | Anf_k_unused -> ""
  | Anf_k_tail k ->
      Printf.sprintf
        "let %s : Obj.t = mf_box ({ mf_arity = 1; mf_apply = (fun (a : Obj.t array) -> a.(0)) } : mf_fn) in\n"
        (var_name k)
  | Anf_k_scoped k ->
      Printf.sprintf
        "let %s : Obj.t = mf_box ({ mf_arity = 1; mf_apply = (fun (a : Obj.t array) -> Evv.Raw_cont.resume %s a.(0)) } : mf_fn) in\n"
        (var_name k) raw_var
  | Anf_k_detached k ->
      Printf.sprintf "let %s : Obj.t = mf_box %s in\n" (var_name k) raw_var

and k_binding_deep _ctx raw_var = function
  | Anf_k_unused -> ""
  | Anf_k_tail k | Anf_k_scoped k ->
      Printf.sprintf
        "let %s : Obj.t = mf_box ({ mf_arity = 1; mf_apply = (fun (a : Obj.t array) -> Evv.Raw_cont.resume %s a.(0)) } : mf_fn) in\n"
        (var_name k) raw_var
  | Anf_k_detached k ->
      Printf.sprintf "let %s : Obj.t = mf_box %s in\n" (var_name k) raw_var

and k_binding_abort _ctx = function
  | Anf_k_unused -> ""
  | Anf_k_tail k ->
      Printf.sprintf
        "let %s : Obj.t = mf_box ({ mf_arity = 1; mf_apply = (fun (a : Obj.t array) -> a.(0)) } : mf_fn) in\n"
        (var_name k)
  | Anf_k_scoped k | Anf_k_detached k ->
      Printf.sprintf
        "let %s : Obj.t = mf_box ({ mf_arity = 1; mf_apply = (fun (_ : Obj.t array) -> invalid_arg \"mafuyu: abort handler has no continuation\") } : mf_fn) in\n"
        (var_name k)

and gen_tail_ops ctx level handler =
  let max_idx =
    List.fold_left (fun m (op : anf_handler_op) -> max m op.op_idx) (-1) handler.ops
  in
  let ops = Array.make (max_idx + 1) "" in
  List.iter
    (fun (op : anf_handler_op) ->
      if op.op_idx >= 0 && op.op_idx < Array.length ops then
        let body =
          Printf.sprintf
            "fun (args : Obj.t array) ->\n%s%s%s%s"
            (indent (level + 2)) (handler_params ctx op.params)
            (indent (level + 2))
            (k_binding ctx "()" op.k_kind
            ^ indent (level + 2)
            ^ gen_expr ctx (level + 2) op.op_body)
        in
        ops.(op.op_idx) <- body)
    handler.ops;
  let default =
    "(fun (_ : Obj.t array) -> invalid_arg \"mafuyu: bad tail operation index\")"
  in
  Printf.sprintf "[| %s |]"
    (String.concat "; "
       (Array.to_list
          (Array.map (fun s -> if s = "" then default else s) ops)))

and gen_abort_dispatch ctx level handler =
  let branches =
    List.map
      (fun (op : anf_handler_op) ->
        Printf.sprintf
          "| %d ->\n%s%s%s\n%s(%s)"
          op.op_idx (indent (level + 1))
          (handler_params ctx op.params)
          (k_binding_abort ctx op.k_kind)
          (indent (level + 2))
          (gen_expr ctx (level + 3) op.op_body))
      handler.ops
  in
  Printf.sprintf
    "(fun (op_idx : int) (args : Obj.t array) ->\n%s(match op_idx with\n%s%s\n%s| _ -> invalid_arg \"mafuyu: bad abort operation index\"))"
    (indent (level + 1)) (indent (level + 2))
    (String.concat "\n" branches) (indent (level + 2))

and gen_deep_dispatch ctx level handler =
  let branches =
    List.map
      (fun (op : anf_handler_op) ->
        Printf.sprintf
          "| %d ->\n%s%s%s\n%s(%s)"
          op.op_idx (indent (level + 1))
          (handler_params ctx op.params)
          (k_binding_deep ctx "raw" op.k_kind)
          (indent (level + 2))
          (gen_expr ctx (level + 3) op.op_body))
      handler.ops
  in
  Printf.sprintf
    "(fun (op_idx : int) (args : Obj.t array) (raw : Evv.raw_cont) ->\n%s(match op_idx with\n%s%s\n%s| _ -> invalid_arg \"mafuyu: bad deep operation index\"))"
    (indent (level + 1)) (indent (level + 2))
    (String.concat "\n" branches) (indent (level + 2))

(* ------------------------------------------------------------------ *)
(* Intrinsics                                                         *)
(* ------------------------------------------------------------------ *)

and gen_intrinsic ctx id args =
  let arg_names = List.map (gen_atom ctx) args in
  let argc = List.length arg_names in
  let arg i =
    if i < argc then List.nth arg_names i
    else
      raise
        (Emit_error
           (Printf.sprintf "intrinsic %s expects at least %d arguments"
              (Intrinsic_id.to_string id) (i + 1)))
  in
  let a i = arg i in
  let unbox_fn x = Printf.sprintf "(mf_unbox (%s) : mf_fn)" x in
  let box_nat e = Printf.sprintf "(mf_box (%s : Z.t))" e in
  let box_int e = Printf.sprintf "(mf_box (%s : int))" e in
  let box_string e = Printf.sprintf "(mf_box (%s : string))" e in
  let call fn vals =
    Printf.sprintf "mf_apply %s [| %s |]" fn (String.concat "; " vals)
  in
  let unit = "mf_unit" in
  let expr =
    match id with
    | Intrinsic_id.Ty_unit | Ty_void | Ty_bool | Ty_nat | Ty_int | Ty_float
    | Ty_char | Ty_string | Ty_imm_bytes | Ty_bytes | Ty_any_box
    | Ty_send_any_box | Ty_region | Ty_scope | Ty_cell | Ty_ref | Ty_mut_buf
    | Ty_boundary | Ty_array | Ty_mut_array | Ty_raw_cont | Ty_continuation
    | Ty_domain | Ty_channel | Ty_state_slot | Ty_send_fn | Ty_code
    | Ty_type_id | Ty_task | Ty_async_mutex | Ty_async_queue
    | Ty_async_promise | Proof_decide | Eff_div | Eff_local | Eff_thread
    | Eff_live_state | Eff_unsafe | Eff_ffi | Eff_meta | Trait_send
    | Trait_has_field | Trait_typerep | Trait_comptime_val ->
        unit
    | Debug_todo ->
        let message =
          if argc = 0 then "\"todo\""
          else Printf.sprintf "(mf_unbox (%s) : string)" (a 0)
        in
        let location = ctx.loc in
        if ctx.opts.deny_todo then
          raise
            (Emit_error
               (Printf.sprintf "%s: `todo` is denied by --deny-todo" ctx.loc));
        ctx.opts.on_todo
          (Printf.sprintf "%s: `todo` reached at runtime" ctx.loc);
        Printf.sprintf
          "(Printf.eprintf \"%%s: reached `todo`: %%s\\n%%!\" %S (%s); Stdlib.exit 1)"
          location message
    | Unsafe_pure | Unsafe_io | Local_run ->
        if argc = 0 then unit
        else Printf.sprintf "(mf_run0 %s)" (unbox_fn (a 0))
    | Eff_mask | Eff_mask_behind | Meta_comptime | Meta_reify_code | Send_fn_mk ->
        if argc = 0 then unit else a 0
    | Any_pack ->
        if argc >= 2 then
          Printf.sprintf "(mf_box (((mf_unbox (%s) : string), (%s)) : string * Obj.t))"
            (a 0) (a 1)
        else if argc = 1 then
          Printf.sprintf "(mf_box ((\"\", (%s)) : string * Obj.t))" (a 0)
        else unit
    | Send_any_pack ->
        if argc >= 3 then
          Printf.sprintf "(mf_box (((mf_unbox (%s) : string), (%s)) : string * Obj.t))"
            (a 0) (a 2)
        else if argc = 2 then
          Printf.sprintf "(mf_box (((mf_unbox (%s) : string), (%s)) : string * Obj.t))"
            (a 0) (a 1)
        else if argc = 1 then
          Printf.sprintf "(mf_box ((\"\", (%s)) : string * Obj.t))" (a 0)
        else unit
    | Scope_run ->
        Printf.sprintf
          "(Scope_rt.run (fun (sc : Scope_rt.scope) -> %s))"
          (call (unbox_fn (a 0)) [ Printf.sprintf "(mf_box sc)" ])
    | Scope_on_exit ->
        Printf.sprintf
          "(Scope_rt.on_exit (mf_unbox (%s) : Scope_rt.scope) (fun () -> ignore (mf_run0 %s)); %s)"
          (a 0) (unbox_fn (a 1)) unit
    | Scope_on_abort ->
        Printf.sprintf
          "(Scope_rt.on_abort (mf_unbox (%s) : Scope_rt.scope) (fun () -> ignore (mf_run0 %s)); %s)"
          (a 0) (unbox_fn (a 1)) unit
    | Scope_uncancelable ->
        Printf.sprintf "(Scope_rt.uncancelable (fun () -> mf_run0 %s))"
          (unbox_fn (a 0))
    | Scope_adopt ->
        Printf.sprintf
          "(mf_box (Scope_rt.adopt (mf_unbox (%s) : Scope_rt.scope) (mf_unbox (%s) : Evv.raw_cont)))"
          (a 0) (a 1)
    | Cont_try_resume_cps ->
        Printf.sprintf
          "(Scope_rt.try_resume_cps %s (fun (v : Obj.t) -> %s) (mf_unbox (%s) : Evv.continuation) %s)"
          (a 0) (call (unbox_fn (a 1)) [ "v" ]) (a 2) (a 3)
    | Cell_new | Ref_new -> Printf.sprintf "(mf_box (ref %s))" (a 0)
    | Cell_get | Ref_get ->
        Printf.sprintf "(mf_box (!(mf_unbox (%s) : Obj.t ref)))" (a 0)
    | Cell_set | Ref_set ->
        Printf.sprintf
          "((mf_unbox (%s) : Obj.t ref) := %s; %s)" (a 0) (a 1) unit
    | Boundary_run ->
        Printf.sprintf "(Boundary_rt.run (fun b -> %s))"
          (call (unbox_fn (a 0)) [ "(mf_box b)" ])
    | Boundary_break ->
        Printf.sprintf "(Boundary_rt.break (mf_unbox (%s)) %s)" (a 0) (a 1)
    | Imm_bytes_build ->
        let n = fresh ctx "n" in
        let b = fresh ctx "bytes" in
        Printf.sprintf
          "(let %s : int = Nat.to_int (mf_unbox (%s) : Z.t) in\n\
           let %s : bytes = Bytes.make %s '\\000' in\n\
           ignore (%s);\n\
           mf_box (Bytes.unsafe_to_string %s))"
          n (a 0) b n (call (unbox_fn (a 1)) [ Printf.sprintf "mf_box %s" b ])
          b
    | Imm_bytes_length | Mut_buf_length ->
        Printf.sprintf "(mf_box (Z.of_int (String.length (mf_unbox (%s) : string))))"
          (a 0)
    | Imm_bytes_get_cps | Mut_buf_get_cps ->
        let none = a 0 and some = a 1 in
        let s = a 2 and i = a 3 in
        Printf.sprintf
          "(let i : int = Nat.to_int (mf_unbox (%s) : Z.t) in\n\
           if i >= 0 && i < Bytes.length (mf_unbox (%s) : bytes) then\n\
             %s\n\
           else %s)"
          i s
          (call (unbox_fn some) [ box_nat "Z.of_int (Char.code (Bytes.get (mf_unbox (" ^ s ^ ") : bytes) i))" ])
          none
    | Imm_bytes_to_utf8 ->
        Printf.sprintf
          "(if String.is_valid_utf_8 (mf_unbox (%s) : string) then %s else %s)"
          (a 2) (call (unbox_fn (a 1)) [ a 2 ]) (a 0)
    | Mut_buf_set ->
        let b = a 0 and i = a 1 and v = a 2 in
        Printf.sprintf
          "(let i : int = Nat.to_int (mf_unbox (%s) : Z.t) in\n\
           let v : int = Nat.to_int (mf_unbox (%s) : Z.t) in\n\
           if i >= 0 && i < Bytes.length (mf_unbox (%s) : bytes) && v >= 0 && v <= 255 then\n\
             (Bytes.set (mf_unbox (%s) : bytes) i (Char.chr v); mf_true)\n\
           else mf_false)"
          i v b b
    | Imm_array_lit ->
        if arg_names = [] then "(mf_box ([||] : Obj.t array))"
        else
          Printf.sprintf "(mf_box (Array.of_list [ %s ]))"
            (String.concat "; " arg_names)
    | Imm_array_length ->
        Printf.sprintf
          "(mf_box (Z.of_int (Array.length (mf_unbox (%s) : Obj.t array))))"
          (a 0)
    | Imm_array_get_cps | Mut_array_get_cps ->
        let none = a 0 and some = a 1 and arr = a 2 and i = a 3 in
        Printf.sprintf
          "(let i : int = Nat.to_int (mf_unbox (%s) : Z.t) in\n\
           if i >= 0 && i < Array.length (mf_unbox (%s) : Obj.t array) then\n\
             %s\n\
           else %s)"
          i arr
          (call (unbox_fn some) [ Printf.sprintf "Array.get (mf_unbox (%s) : Obj.t array) i" arr ])
          none
    | Imm_array_append ->
        Printf.sprintf
          "(mf_box (Array.append (mf_unbox (%s) : Obj.t array) (mf_unbox (%s) : Obj.t array)))"
          (a 0) (a 1)
    | Imm_array_unsafe_at ->
        Printf.sprintf
          "(Array.get (mf_unbox (%s) : Obj.t array) (Nat.to_int (mf_unbox (%s) : Z.t)))"
          (a 0) (a 1)
    | Imm_array_slice ->
        Printf.sprintf
          "(mf_box (Array.sub (mf_unbox (%s) : Obj.t array) (Nat.to_int (mf_unbox (%s) : Z.t)) (Nat.to_int (mf_unbox (%s) : Z.t))))"
          (a 0) (a 1) (a 2)
    | Mut_array_empty -> "(mf_box (Mut_array_rt.empty ()))"
    | Mut_array_make ->
        Printf.sprintf "(mf_box (Mut_array_rt.make (mf_unbox (%s) : Z.t) %s))"
          (a 0) (a 1)
    | Mut_array_thaw ->
        Printf.sprintf "(mf_box (Mut_array_rt.thaw (mf_unbox (%s) : Obj.t array)))"
          (a 0)
    | Mut_array_length ->
        Printf.sprintf
          "(mf_box (Mut_array_rt.length (mf_unbox (%s) : Obj.t array)))" (a 0)
    | Mut_array_set ->
        Printf.sprintf
          "(mf_bool (Mut_array_rt.set (mf_unbox (%s) : Obj.t array) (mf_unbox (%s) : Z.t) %s))"
          (a 0) (a 1) (a 2)
    | Mut_array_blit ->
        Printf.sprintf
          "(mf_bool (Mut_array_rt.blit (mf_unbox (%s) : Obj.t array) (mf_unbox (%s) : Z.t) (mf_unbox (%s) : Obj.t array) (mf_unbox (%s) : Z.t) (mf_unbox (%s) : Z.t)))"
          (a 0) (a 1) (a 2) (a 3) (a 4)
    | Mut_array_freeze_slice ->
        Printf.sprintf
          "(mf_box (Mut_array_rt.freeze_slice (mf_unbox (%s) : Obj.t array) (mf_unbox (%s) : Z.t) (mf_unbox (%s) : Z.t)))"
          (a 0) (a 1) (a 2)
    | Thread_spawn ->
        Printf.sprintf "(mf_box (Thread_rt.Domain.spawn (fun () -> mf_run0 %s)))"
          (unbox_fn (a 0))
    | Thread_join ->
        Printf.sprintf "(mf_box (Thread_rt.Domain.join (mf_unbox (%s))))"
          (a 0)
    | Thread_chan_bounded ->
        Printf.sprintf
          "(mf_box (Thread_rt.Channel.bounded_nat (mf_unbox (%s) : Z.t)))" (a 0)
    | Thread_chan_send ->
        Printf.sprintf
          "(Thread_rt.Channel.send (mf_unbox (%s)) %s; %s)" (a 0) (a 1) unit
    | Thread_chan_recv ->
        Printf.sprintf "(mf_box (Thread_rt.Channel.recv (mf_unbox (%s))))" (a 0)
    | Lstate_get ->
        Printf.sprintf "(mf_box (!(mf_unbox (%s) : Obj.t ref)))" (a 0)
    | Lstate_set ->
        Printf.sprintf
          "((mf_unbox (%s) : Obj.t ref) := %s; %s)" (a 0) (a 1) unit
    | Async_both ->
        Printf.sprintf
          "(mf_box (Async_rt.both (fun () -> mf_run0 %s) (fun () -> mf_run0 %s)))"
          (unbox_fn (a 0)) (unbox_fn (a 1))
    | Async_all ->
        Printf.sprintf
          "(mf_box (Async_rt.all (Array.map (fun (x : Obj.t) -> fun () -> mf_run0 (mf_unbox x : mf_fn)) (mf_unbox (%s) : Obj.t array))))"
          (a 0)
    | Async_race ->
        Printf.sprintf
          "(mf_box (Async_rt.race (fun () -> mf_run0 %s) (fun () -> mf_run0 %s)))"
          (unbox_fn (a 0)) (unbox_fn (a 1))
    | Async_spawn ->
        Printf.sprintf
          "(mf_box (Async_rt.spawn (mf_unbox (%s) : Scope_rt.scope) (fun () -> mf_run0 %s)))"
          (a 0) (unbox_fn (a 1))
    | Async_spawn_daemon ->
        Printf.sprintf
          "(Async_rt.spawn_daemon (mf_unbox (%s) : Scope_rt.scope) (fun () -> mf_run0 %s); %s)"
          (a 0) (unbox_fn (a 1)) unit
    | Async_task_await ->
        Printf.sprintf "(mf_box (Async_rt.Task.await (mf_unbox (%s))))" (a 0)
    | Async_task_poll ->
        Printf.sprintf
          "(match Async_rt.Task.poll (mf_unbox (%s)) with | None -> mf_option_none | Some v -> mf_option_some v)"
          (a 0)
    | Async_task_cancel ->
        Printf.sprintf "(Async_rt.Task.cancel (mf_unbox (%s)); %s)" (a 0) unit
    | Async_mutex_new -> "(mf_box (Async_rt.Mutex.create ()))"
    | Async_mutex_with_lock ->
        Printf.sprintf
          "(mf_box (Async_rt.Mutex.with_lock (mf_unbox (%s)) (fun () -> mf_run0 %s)))"
          (a 0) (unbox_fn (a 1))
    | Async_queue_bounded ->
        Printf.sprintf
          "(mf_box (Async_rt.Bounded_queue.create_nat (mf_unbox (%s) : Z.t)))"
          (a 0)
    | Async_queue_push ->
        Printf.sprintf
          "(Async_rt.Bounded_queue.push (mf_unbox (%s)) %s; %s)" (a 0) (a 1)
          unit
    | Async_queue_pop ->
        Printf.sprintf
          "(mf_box (Async_rt.Bounded_queue.pop (mf_unbox (%s))))" (a 0)
    | Async_promise_new -> "(mf_box (Async_rt.Promise.create ()))"
    | Async_promise_fulfill ->
        Printf.sprintf
          "(mf_bool (Async_rt.Promise.fulfill (mf_unbox (%s)) %s))" (a 0) (a 1)
    | Async_promise_await ->
        Printf.sprintf "(mf_box (Async_rt.Promise.await (mf_unbox (%s))))" (a 0)
    | Async_run_test ->
        Printf.sprintf "(mf_box (Async_rt.run_test (fun () -> mf_run0 %s)))"
          (unbox_fn (a 0))
    | Nat_add ->
        Printf.sprintf "(mf_box (Z.add (mf_unbox (%s) : Z.t) (mf_unbox (%s) : Z.t)))"
          (a 0) (a 1)
    | Nat_sub_sat ->
        Printf.sprintf "(mf_box (Nat.sub_sat (mf_unbox (%s) : Z.t) (mf_unbox (%s) : Z.t)))"
          (a 0) (a 1)
    | Nat_mul ->
        Printf.sprintf "(mf_box (Z.mul (mf_unbox (%s) : Z.t) (mf_unbox (%s) : Z.t)))"
          (a 0) (a 1)
    | Nat_div_cps | Nat_mod_cps ->
        let div = id = Intrinsic_id.Nat_div_cps in
        let none = a 0 and some = a 1 and x = a 2 and y = a 3 in
        Printf.sprintf
          "(let x : Z.t = mf_unbox (%s) in\n\
           let y : Z.t = mf_unbox (%s) in\n\
           if Z.equal y Z.zero then %s\n\
           else %s)"
          x y none
          (call (unbox_fn some)
             [ box_nat (if div then "Z.div x y" else "Z.rem x y") ])
    | Nat_eq | Nat_lt | Nat_le ->
        let op =
          match id with
          | Intrinsic_id.Nat_eq -> "Z.equal"
          | Intrinsic_id.Nat_lt -> "Z.lt"
          | _ -> "Z.leq"
        in
        Printf.sprintf "(mf_bool (%s (mf_unbox (%s) : Z.t) (mf_unbox (%s) : Z.t)))"
          op (a 0) (a 1)
    | Nat_show ->
        Printf.sprintf "(mf_box (Z.to_string (mf_unbox (%s) : Z.t)))" (a 0)
    | Nat_to_int_cps ->
        Printf.sprintf
          "(match Nat.to_int_opt (mf_unbox (%s) : Z.t) with None -> %s | Some i -> %s)"
          (a 2) (a 0) (call (unbox_fn (a 1)) [ box_int "i" ])
    | Int_add_wrap ->
        Printf.sprintf "(mf_box ((mf_unbox (%s) : int) + (mf_unbox (%s) : int)))"
          (a 0) (a 1)
    | Int_sub_wrap ->
        Printf.sprintf "(mf_box ((mf_unbox (%s) : int) - (mf_unbox (%s) : int)))"
          (a 0) (a 1)
    | Int_mul_wrap ->
        Printf.sprintf "(mf_box ((mf_unbox (%s) : int) * (mf_unbox (%s) : int)))"
          (a 0) (a 1)
    | Int_neg_wrap ->
        Printf.sprintf "(mf_box (- (mf_unbox (%s) : int)))" (a 0)
    | Int_div_cps | Int_mod_cps ->
        let div = id = Intrinsic_id.Int_div_cps in
        let on_zero = a 0 and on_overflow = a 1 and on_ok = a 2 in
        let x = a 3 and y = a 4 in
        Printf.sprintf
          "(let x : int = mf_unbox (%s) in\n\
           let y : int = mf_unbox (%s) in\n\
           if y = 0 then %s\n\
           else if x = Stdlib.min_int && y = -1 then %s\n\
           else %s)"
          x y on_zero on_overflow
          (call (unbox_fn on_ok)
             [
               box_int
                 (if div then "x / y" else "x mod y");
             ])
    | Int_eq | Int_lt | Int_le ->
        let op =
          match id with
          | Intrinsic_id.Int_eq -> "="
          | Intrinsic_id.Int_lt -> "<"
          | _ -> "<="
        in
        Printf.sprintf "(mf_bool ((mf_unbox (%s) : int) %s (mf_unbox (%s) : int)))"
          (a 0) op (a 1)
    | Int_bit_and ->
        Printf.sprintf "(mf_box (Int.logand (mf_unbox (%s) : int) (mf_unbox (%s) : int)))"
          (a 0) (a 1)
    | Int_bit_or ->
        Printf.sprintf "(mf_box (Int.logor (mf_unbox (%s) : int) (mf_unbox (%s) : int)))"
          (a 0) (a 1)
    | Int_bit_xor ->
        Printf.sprintf "(mf_box (Int.logxor (mf_unbox (%s) : int) (mf_unbox (%s) : int)))"
          (a 0) (a 1)
    | Int_bit_not ->
        Printf.sprintf "(mf_box (Int.lognot (mf_unbox (%s) : int)))" (a 0)
    | Int_shl ->
        Printf.sprintf
          "(mf_box (mf_int_shl (mf_unbox (%s) : int) (Nat.to_int (mf_unbox (%s) : Z.t))))"
          (a 0) (a 1)
    | Int_lsr ->
        Printf.sprintf
          "(mf_box (mf_int_lsr (mf_unbox (%s) : int) (Nat.to_int (mf_unbox (%s) : Z.t))))"
          (a 0) (a 1)
    | Int_asr ->
        Printf.sprintf
          "(mf_box (mf_int_asr (mf_unbox (%s) : int) (Nat.to_int (mf_unbox (%s) : Z.t))))"
          (a 0) (a 1)
    | Int_to_nat_cps ->
        Printf.sprintf
          "(let x : int = mf_unbox (%s) in if x >= 0 then %s else %s)"
          (a 2)
          (call (unbox_fn (a 1)) [ box_nat "Z.of_int x" ])
          (a 0)
    | Int_to_flt ->
        Printf.sprintf "(mf_box (float_of_int (mf_unbox (%s) : int)))" (a 0)
    | Int_show ->
        Printf.sprintf "(mf_box (string_of_int (mf_unbox (%s) : int)))" (a 0)
    | Flt_add ->
        Printf.sprintf "(mf_box ((mf_unbox (%s) : float) +. (mf_unbox (%s) : float)))"
          (a 0) (a 1)
    | Flt_sub ->
        Printf.sprintf "(mf_box ((mf_unbox (%s) : float) -. (mf_unbox (%s) : float)))"
          (a 0) (a 1)
    | Flt_mul ->
        Printf.sprintf "(mf_box ((mf_unbox (%s) : float) *. (mf_unbox (%s) : float)))"
          (a 0) (a 1)
    | Flt_div ->
        Printf.sprintf "(mf_box ((mf_unbox (%s) : float) /. (mf_unbox (%s) : float)))"
          (a 0) (a 1)
    | Flt_rem ->
        Printf.sprintf "(mf_box (Float.rem (mf_unbox (%s) : float) (mf_unbox (%s) : float)))"
          (a 0) (a 1)
    | Flt_pow ->
        Printf.sprintf "(mf_box (Float.pow (mf_unbox (%s) : float) (mf_unbox (%s) : float)))"
          (a 0) (a 1)
    | Flt_neg ->
        Printf.sprintf "(mf_box (-. (mf_unbox (%s) : float)))" (a 0)
    | Flt_eq | Flt_lt ->
        let op =
          match id with Intrinsic_id.Flt_eq -> "=" | _ -> "<"
        in
        Printf.sprintf "(mf_bool ((mf_unbox (%s) : float) %s (mf_unbox (%s) : float)))"
          (a 0) op (a 1)
    | Flt_to_int_cps ->
        Printf.sprintf
          "(match mf_float_to_int (mf_unbox (%s) : float) with None -> %s | Some i -> %s)"
          (a 2) (a 0) (call (unbox_fn (a 1)) [ box_int "i" ])
    | Flt_show ->
        Printf.sprintf "(mf_box (Float.to_string (mf_unbox (%s) : float)))" (a 0)
    | Chr_eq | Chr_lt ->
        let op =
          match id with Intrinsic_id.Chr_eq -> "=" | _ -> "<"
        in
        Printf.sprintf
          "(mf_bool (compare (mf_unbox (%s) : Uchar.t) (mf_unbox (%s) : Uchar.t) %s 0))"
          (a 0) (a 1) op
    | Chr_to_nat ->
        Printf.sprintf
          "(mf_box (Z.of_int (Uchar.to_int (mf_unbox (%s) : Uchar.t))))" (a 0)
    | Chr_from_cps ->
        Printf.sprintf
          "(match mf_uchar_of_nat (mf_unbox (%s) : Z.t) with None -> %s | Some c -> %s)"
          (a 2) (a 0) (call (unbox_fn (a 1)) [ Printf.sprintf "mf_box c" ])
    | Chr_to_utf8 ->
        Printf.sprintf
          "(mf_box (Uchar.to_utf_8_string (mf_unbox (%s) : Uchar.t)))" (a 0)
    | Str_concat ->
        Printf.sprintf
          "(mf_box ((mf_unbox (%s) : string) ^ (mf_unbox (%s) : string)))"
          (a 0) (a 1)
    | Str_byte_len ->
        Printf.sprintf
          "(mf_box (Z.of_int (String.length (mf_unbox (%s) : string))))" (a 0)
    | Str_decode_utf8_cps ->
        Printf.sprintf
          "(match mf_utf8_decode (mf_unbox (%s) : string) (Nat.to_int (mf_unbox (%s) : Z.t)) with\n\
           | None -> %s\n\
           | Some (c, next) -> %s)"
          (a 2) (a 3) (a 0)
          (call (unbox_fn (a 1))
             [
               Printf.sprintf "(mf_box c)";
               box_nat "Z.of_int next";
             ])
    | Str_slice_bytes_cps ->
        Printf.sprintf
          "(match mf_utf8_slice (mf_unbox (%s) : string) (Nat.to_int (mf_unbox (%s) : Z.t)) (Nat.to_int (mf_unbox (%s) : Z.t)) with\n\
           | None -> %s\n\
           | Some s -> %s)"
          (a 2) (a 3) (a 4) (a 0)
          (call (unbox_fn (a 1)) [ box_string "s" ])
    | Str_to_imm_bytes -> a 0
    | Str_eq | Str_lt ->
        (match id with
        | Intrinsic_id.Str_eq ->
            Printf.sprintf "(mf_bool (String.equal (mf_unbox (%s) : string) (mf_unbox (%s) : string)))"
              (a 0) (a 1)
        | _ ->
            Printf.sprintf
              "(mf_bool (String.compare (mf_unbox (%s) : string) (mf_unbox (%s) : string) < 0))"
              (a 0) (a 1))
    | Bytes_create ->
        Printf.sprintf
          "(mf_box (Bytes.make (Nat.to_int (mf_unbox (%s) : Z.t)) (Uchar.to_char (mf_unbox (%s) : Uchar.t))))"
          (a 0) (a 1)
    | Bytes_length ->
        Printf.sprintf
          "(mf_box (Z.of_int (Bytes.length (mf_unbox (%s) : bytes))))" (a 0)
    | Bytes_get_cps ->
        let none = a 0 and some = a 1 and b = a 2 and i = a 3 in
        Printf.sprintf
          "(let i : int = Nat.to_int (mf_unbox (%s) : Z.t) in\n\
           if i >= 0 && i < Bytes.length (mf_unbox (%s) : bytes) then\n\
             %s\n\
           else %s)"
          i b
          (call (unbox_fn some)
             [ Printf.sprintf "(mf_box (Uchar.of_char (Bytes.get (mf_unbox (%s) : bytes) i)))" b ])
          none
    | Bytes_set ->
        let b = a 0 and i = a 1 and c = a 2 in
        Printf.sprintf
          "(let i : int = Nat.to_int (mf_unbox (%s) : Z.t) in\n\
           let c : int = Uchar.to_int (mf_unbox (%s) : Uchar.t) in\n\
           if i >= 0 && i < Bytes.length (mf_unbox (%s) : bytes) && c >= 0 && c <= 255 then\n\
             (Bytes.set (mf_unbox (%s) : bytes) i (Char.chr c); mf_true)\n\
           else mf_false)"
          i c b b
    | Any_downcast | Send_any_downcast ->
        if argc >= 4 then
          Printf.sprintf
            "(let (tag, payload) : string * Obj.t = mf_unbox (%s) in\n\
             if String.equal (mf_unbox (%s) : string) tag then %s else %s)"
            (a 3) (a 0) (call (unbox_fn (a 2)) [ "payload" ]) (a 1)
        else if argc >= 3 then
          Printf.sprintf
            "(let (tag, payload) : string * Obj.t = mf_unbox (%s) in\n\
             if String.equal \"\" tag then %s else %s)"
            (a 2) (call (unbox_fn (a 1)) [ "payload" ]) (a 0)
        else if argc >= 2 then call (unbox_fn (a 1)) [ a 0 ]
        else if argc = 1 then a 0
        else unit
  in
  expr

(* ------------------------------------------------------------------ *)
(* Prelude                                                            *)
(* ------------------------------------------------------------------ *)

let prelude ctx =
  Printf.sprintf
    {|(* Generated by mafuyu_ocaml_backend.  Do not edit. *)
[@@@warning "-26-27-32-33-37-38-39-60-70"]
open Mafuyu_runtime

type mf_fn = { mf_arity : int; mf_apply : Obj.t array -> Obj.t }

let mf_unit : Obj.t = Erased_boundary.cast ()
let mf_box : 'a -> Obj.t = Erased_boundary.box
let mf_unbox : Obj.t -> 'a = Erased_boundary.unbox

let rec mf_apply (f : mf_fn) (args : Obj.t array) : Obj.t =
  let n = Array.length args in
  if n = f.mf_arity then f.mf_apply args
  else if n < f.mf_arity then
    mf_box
      ({ mf_arity = f.mf_arity - n;
         mf_apply = (fun rest -> mf_apply f (Array.append args rest)) } : mf_fn)
  else
    let first = Array.sub args 0 f.mf_arity in
    let rest = Array.sub args f.mf_arity (n - f.mf_arity) in
    mf_apply (mf_unbox (f.mf_apply first) : mf_fn) rest

let mf_run0 (f : mf_fn) : Obj.t =
  if f.mf_arity = 0 then f.mf_apply [||]
  else if f.mf_arity = 1 then f.mf_apply [| mf_unit |]
  else mf_apply f (Array.make f.mf_arity mf_unit)

let mf_ctor (tag : int) (args : Obj.t array) : Obj.t =
  Erased_boundary.cast
    (Array.of_list (Erased_boundary.cast tag :: Array.to_list args))

let mf_tag (v : Obj.t) : int =
  if Obj.is_int v then (Obj.obj v : int)
  else if Obj.is_block v && Obj.size v > 0 then
    (Obj.obj (Obj.field v 0) : int)
  else invalid_arg "mafuyu: value has no constructor tag"

let mf_proj (v : Obj.t) (i : int) : Obj.t =
  if Obj.is_block v && i >= 0 && i < Obj.size v then Obj.field v i
  else invalid_arg "mafuyu: projection out of bounds"

let mf_false : Obj.t = mf_ctor %d [||]
let mf_true : Obj.t = mf_ctor %d [||]
let mf_bool (b : bool) : Obj.t = if b then mf_true else mf_false
let mf_option_none : Obj.t = mf_ctor %d [||]
let mf_option_some (v : Obj.t) : Obj.t = mf_ctor %d [| v |]

let mf_int_shl (x : int) (n : int) : int =
  if n < 0 || n >= 63 then 0 else x lsl n

let mf_int_lsr (x : int) (n : int) : int =
  if n < 0 || n >= 63 then 0 else x lsr n

let mf_int_asr (x : int) (n : int) : int =
  if n < 0 then x
  else if n >= 63 then if x < 0 then -1 else 0
  else x asr n

let mf_float_to_int (f : float) : int option =
  if Float.is_finite f
     && f >= -4611686018427387904.0
     && f < 4611686018427387904.0
  then Some (int_of_float f)
  else None

let mf_uchar_of_nat (n : Z.t) : Uchar.t option =
  if Z.sign n < 0 || Z.gt n (Z.of_int 0x10FFFF) then None
  else
    let k = Z.to_int n in
    if k >= 0xD800 && k <= 0xDFFF then None else Some (Uchar.of_int k)

let mf_utf8_boundary (s : string) (i : int) : bool =
  i = 0 || i = String.length s
  || (Char.code (String.unsafe_get s i) land 0xC0) <> 0x80

let mf_utf8_decode (s : string) (i : int) : (Uchar.t * int) option =
  let n = String.length s in
  if i < 0 || i >= n then None
  else
    let b0 = Char.code (String.unsafe_get s i) in
    let cont k =
      if i + k < n then
        let b = Char.code (String.unsafe_get s (i + k)) in
        if b land 0xC0 = 0x80 then Some (b land 0x3F) else None
      else None
    in
    if b0 < 0x80 then Some (Uchar.of_int b0, i + 1)
    else if b0 land 0xE0 = 0xC0 then
      match cont 1 with
      | None -> None
      | Some b1 ->
          let cp = ((b0 land 0x1F) lsl 6) lor b1 in
          if cp < 0x80 then None else Some (Uchar.of_int cp, i + 2)
    else if b0 land 0xF0 = 0xE0 then
      match (cont 1, cont 2) with
      | Some b1, Some b2 ->
          let cp = ((b0 land 0x0F) lsl 12) lor (b1 lsl 6) lor b2 in
          if cp < 0x800 || (cp >= 0xD800 && cp <= 0xDFFF) then None
          else Some (Uchar.of_int cp, i + 3)
      | _ -> None
    else if b0 land 0xF8 = 0xF0 then
      match (cont 1, cont 2, cont 3) with
      | Some b1, Some b2, Some b3 ->
          let cp =
            ((b0 land 0x07) lsl 18) lor (b1 lsl 12) lor (b2 lsl 6) lor b3
          in
          if cp < 0x10000 || cp > 0x10FFFF then None
          else Some (Uchar.of_int cp, i + 4)
      | _ -> None
    else None

let mf_utf8_slice (s : string) (start : int) (len : int) : string option =
  let n = String.length s in
  if start < 0 || len < 0 || start > n - len then None
  else if not (mf_utf8_boundary s start) then None
  else if not (mf_utf8_boundary s (start + len)) then None
  else Some (String.sub s start len)

let rec mf_show_depth (depth : int) (v : Obj.t) : string =
  if depth <= 0 then "..."
  else if Obj.is_int v then string_of_int (Obj.obj v : int)
  else if Obj.is_block v then
    let tag = Obj.tag v in
    if tag = Obj.string_tag then Printf.sprintf "%%S" (Obj.obj v : string)
    else if tag = Obj.double_tag then Float.to_string (Obj.obj v : float)
    else if tag = 0 then
      let n = Obj.size v in
      let rec fields i acc =
        if i >= n then List.rev acc
        else fields (i + 1) (mf_show_depth (depth - 1) (Obj.field v i) :: acc)
      in
      Printf.sprintf "[|%%s|]" (String.concat "; " (fields 0 []))
    else "<value>"
  else "<value>"

let mf_show (v : Obj.t) : string = mf_show_depth 8 v
|}
    ctx.bool_false ctx.bool_true ctx.option_none ctx.option_some

(* ------------------------------------------------------------------ *)
(* Top-level emission                                                  *)
(* ------------------------------------------------------------------ *)

let emit_fun ctx (info : fun_info) =
  let old = ctx.loc in
  ctx.loc <- qualified info.fi_sym;
  let result =
    match info.fi_params with
    | [] ->
        Printf.sprintf "let %s : Obj.t =\n%s%s\n" (fun_name info.fi_sym)
          (indent 1) (gen_expr ctx 1 info.fi_body)
    | params ->
        let params =
          String.concat ""
            (List.map
               (fun p -> Printf.sprintf " (%s : Obj.t)" (var_name p))
               params)
        in
        Printf.sprintf "let %s%s : Obj.t =\n%s%s\n" (fun_name info.fi_sym)
          params (indent 1) (gen_expr ctx 1 info.fi_body)
  in
  ctx.loc <- old;
  result

let emit_fun_group ctx component =
  match component with
  | [] -> ""
  | [ sym ] ->
      let recursive = List.mem sym (deps_of ctx sym) in
      let info = Hashtbl.find ctx.funs sym in
      let body = emit_fun ctx info in
      if recursive then
        (* Promote the leading [let] to [let rec]. *)
        match String.index_opt body ' ' with
        | Some _ -> "let rec" ^ String.sub body 3 (String.length body - 3)
        | None -> body
      else body
  | syms ->
      List.iter
        (fun sym ->
          let info = Hashtbl.find ctx.funs sym in
          if info.fi_params = [] then
            raise
              (Emit_error
                 (Printf.sprintf
                    "cyclic top-level value initialisation involving %s"
                    (qualified sym))))
        syms;
      let bindings =
        List.map
          (fun sym ->
            let info = Hashtbl.find ctx.funs sym in
            let params =
              String.concat ""
                (List.map
                   (fun p -> Printf.sprintf " (%s : Obj.t)" (var_name p))
                   info.fi_params)
            in
            ctx.loc <- qualified sym;
            Printf.sprintf "%s%s : Obj.t =\n%s%s" (fun_name sym) params
              (indent 1) (gen_expr ctx 1 info.fi_body))
          syms
      in
      "let rec " ^ String.concat "\nand " bindings ^ "\n"

let emit_state_decls ctx =
  let decls =
    List.map
      (fun sym ->
        Printf.sprintf "let %s : Obj.t ref = ref mf_unit\n" (state_name sym))
      ctx.state_order
  in
  String.concat "" decls

let init_depends_on_fun ctx sym =
  match Hashtbl.find_opt ctx.states sym with
  | None -> false
  | Some init ->
      let set = ref Symbol.Set.empty in
      scan_expr ctx set init;
      not (Symbol.Set.is_empty !set)

let emit_state_inits ctx ~early =
  let inits =
    List.filter_map
      (fun sym ->
        let depend = init_depends_on_fun ctx sym in
        if (if early then depend else not depend) then None
        else
          match Hashtbl.find_opt ctx.states sym with
          | None -> None
          | Some init ->
              ctx.loc <- qualified sym;
              Some
                (Printf.sprintf "let () = %s := %s\n" (state_name sym)
                   (gen_expr ctx 1 init)))
      ctx.state_order
  in
  String.concat "" inits

let intrinsic_is_async id =
  match id with
  | Intrinsic_id.Async_both | Async_all | Async_race | Async_spawn
  | Async_spawn_daemon | Async_task_await | Async_task_poll
  | Async_task_cancel | Async_mutex_new | Async_mutex_with_lock
  | Async_queue_bounded | Async_queue_push | Async_queue_pop
  | Async_promise_new | Async_promise_fulfill | Async_promise_await
  | Async_run_test ->
      true
  | _ -> false

let effect_needs_async (sym : Symbol.t) =
  let name = qualified sym in
  let contains needle =
    let n = String.length needle in
    let s = String.length name in
    let rec go i =
      if i + n > s then false
      else if String.sub name i n = needle then true
      else go (i + 1)
    in
    go 0
  in
  contains "Async" || contains "Clock"

let uses_async ctx sym =
  let seen = Hashtbl.create 32 in
  let found = ref false in
  let rec scan_expr e =
    match e with
    | AReturn a -> scan_atom a
    | ALet (_, c, rest) ->
        scan_comp c;
        scan_expr rest
    | AJoin { join_body; rest; _ } ->
        scan_expr join_body;
        scan_expr rest
    | AJump (_, args) -> List.iter scan_atom args
    | ASwitch { scrut; cases; default } ->
        scan_atom scrut;
        List.iter (fun (_, e) -> scan_expr e) cases;
        Option.iter scan_expr default
    | ASwitchLit { scrut; cases; default } ->
        scan_atom scrut;
        List.iter (fun (_, e) -> scan_expr e) cases;
        Option.iter scan_expr default
    | ASwitchNat { scrut; zero_case; succ_case; _ } ->
        scan_atom scrut;
        scan_expr zero_case;
        scan_expr succ_case
  and scan_atom = function
    | AVar _ | ALit _ -> ()
    | AGlobal (s, _) -> visit s
  and scan_comp = function
    | CAtom a -> scan_atom a
    | CCall { fn; args; _ } ->
        scan_atom fn;
        List.iter scan_atom args
    | CMakeClosure { fn; captures } ->
        visit fn;
        List.iter scan_atom captures
    | CMakeTuple args -> List.iter scan_atom args
    | CTupleProj { target; _ } -> scan_atom target
    | CMakeStruct (_, args) -> List.iter scan_atom args
    | CMakeCtor { args; _ } -> List.iter scan_atom args
    | CField { target; _ } -> scan_atom target
    | CCtorField { target; _ } -> scan_atom target
    | CPerform { eff_sym; args; _ } ->
        if effect_needs_async eff_sym then found := true;
        List.iter scan_atom args
    | CHandle h ->
        List.iter
          (fun (handler : anf_eff_handler) ->
            List.iter
              (fun (op : anf_handler_op) -> scan_expr op.op_body)
              handler.ops)
          h.handlers;
        scan_expr h.body_expr;
        scan_expr h.ret_expr
    | CMask { body_fn; captures; _ } ->
        visit body_fn;
        List.iter scan_atom captures
    | CIntrinsic (id, args) ->
        if intrinsic_is_async id then found := true;
        List.iter scan_atom args
    | CExtOcaml { args; _ } -> List.iter scan_atom args
    | CNatSucc a -> scan_atom a
  and visit s =
    if Hashtbl.mem ctx.funs s && not (Hashtbl.mem seen s) then begin
      Hashtbl.replace seen s ();
      match Hashtbl.find_opt ctx.funs s with
      | None -> ()
      | Some info -> scan_expr info.fi_body
    end
  in
  if Hashtbl.mem ctx.funs sym then begin
    Hashtbl.replace seen sym ();
    match Hashtbl.find_opt ctx.funs sym with
    | None -> ()
    | Some info -> scan_expr info.fi_body
  end;
  !found

let emit_entry ctx sym =
  match Hashtbl.find_opt ctx.funs sym with
  | None when Hashtbl.mem ctx.states sym ->
      let body = Printf.sprintf "!(%s)" (state_name sym) in
      Some body
  | None ->
      raise
        (Emit_error
           (Printf.sprintf "entry symbol %s is not a runtime definition"
              (qualified sym)))
  | Some info ->
      let call =
        match info.fi_params with
        | [] -> fun_name sym
        | params ->
            fun_name sym
            ^ String.concat ""
                (List.map (fun _ -> " mf_unit") params)
      in
      let call =
        if uses_async ctx sym then
          Printf.sprintf "(Async_rt.run (fun () -> %s))" call
        else call
      in
      Some call

let emit ?(deny_todo = false) ?on_todo ?entry_sym ?(print_result = true)
    (moduls : modul list) : string =
  let opts =
    {
      deny_todo;
      on_todo = (match on_todo with Some f -> f | None -> default_options.on_todo);
      entry = entry_sym;
      print_result;
    }
  in
  let ctx = collect opts moduls in
  let buffer = Buffer.create 4096 in
  Buffer.add_string buffer (prelude ctx);
  Buffer.add_string buffer "\n(* states *)\n";
  Buffer.add_string buffer (emit_state_decls ctx);
  Buffer.add_string buffer "\n(* state initialisers (constant) *)\n";
  Buffer.add_string buffer (emit_state_inits ctx ~early:true);
  Buffer.add_string buffer "\n(* functions *)\n";
  List.iter
    (fun component ->
      Buffer.add_string buffer (emit_fun_group ctx component);
      Buffer.add_char buffer '\n')
    (strongly_connected ctx);
  Buffer.add_string buffer "\n(* state initialisers (function-dependent) *)\n";
  Buffer.add_string buffer (emit_state_inits ctx ~early:false);
  (match opts.entry with
  | None -> ()
  | Some sym -> (
      match emit_entry ctx sym with
      | None -> ()
      | Some call ->
          Buffer.add_string buffer "\n(* entry wrapper *)\n";
          if opts.print_result then
            Buffer.add_string buffer
              (Printf.sprintf
                 "let () =\n  let __mf_result : Obj.t = %s in\n  Printf.printf \"%%s\\n%%!\" (mf_show __mf_result)\n"
                 call)
          else
            Buffer.add_string buffer
              (Printf.sprintf "let () = ignore (%s : Obj.t)\n" call)));
  Buffer.contents buffer
