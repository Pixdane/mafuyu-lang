(* Layer 3 §4.1: register bytecode for the live VM.

   A [chunk] is the complete execution image of one [Anf_ir.anf_fun_decl]:
   a flat instruction array for the entry block plus separate blocks for
   handler branches and join bodies.  Branch targets are label ids resolved
   through [ch_labels] (one array read, no relocation on hot reload).
   Registers are plain [Obj.t] slots; the whole chunk uses one frame array,
   and each lexical block owns a disjoint, monotonically allocated register
   range, so nested handler / join blocks may share the frame safely.

   Runtime value representation:
   - tuples and nominal structs: OCaml array of fields (retained nominal
     indices first, exactly the runtime layout [Anf_ir] describes);
   - nominal constructors: array whose slot 0 is the integer constructor tag,
     followed by the payload fields (unboxed single-field values are bare);
   - `Nat` is [Z.t]; `Int` is a 63-bit OCaml int; `Char` is [Uchar.t];
     `String` / `ImmBytes` are OCaml strings; `Bool` is the canonical
     two-constructor enum block (False = tag 0, True = tag 1). *)

type instr =
  | LOAD_LIT of int * Literal.t
  | LOAD_GLOBAL of int * Symbol.t * Digest.t
  | MOVE of int * int
  | CALL of int * int * int array
  | TAIL_CALL of int * int array
  | MAKE_CLOSURE of int * Symbol.t * int array
  | MAKE_TUPLE of int * int array
  | TUPLE_PROJ of int * int * int
  | MAKE_STRUCT of int * Symbol.t * bool * int array
  | MAKE_CTOR of int * Symbol.t * int * bool * int array
  | FIELD of int * int * int
  | CTOR_FIELD of int * int * int
  | SWITCH_TAG of int * (int * int) array * int
  | SWITCH_LIT of int * (Literal.t * int) array * int
  | SWITCH_NAT of int * int * int * int
  | JOIN_JUMP of int * int array
  | PERFORM of int * int * int * int array
  | HANDLE of int * handler_bundle
  | MASK of int * int * int * Symbol.t * int array
  | INTRINSIC of int * Intrinsic_id.t * int array
  | EXT_OCAML of int * ext_stub * int array
  | NAT_SUCC of int * int
  | MATCH_FAIL of string
  | RET of int

and block = {
  bl_code : instr array;
  bl_params : int array;  (** join-parameter destination registers, in order *)
  bl_spans : Span.t array;
}

and chunk = {
  ch_sym : Symbol.t;
  ch_abi_hash : Digest.t;
  ch_num_params : int;
  ch_num_regs : int;
  ch_code : instr array;  (** entry block *)
  ch_pc_spans : Span.t array;  (** entry-block pc -> .mf source span *)
  ch_blocks : block array;
  ch_labels : int array;  (** label id -> pc within its block *)
}

and handler_op = {
  ho_idx : int;
  ho_params : int array;
  ho_k : (Anf_ir.anf_k_kind * int) option;  (** continuation register *)
  ho_block : int;
}

and handler = {
  h_eff_sym : int;
  h_tier : Anf_ir.anf_handler_tier;
  h_ops : handler_op array;
}

and handler_bundle = {
  hb_body : int;
  hb_ret : int;
  hb_ret_var : int;
  hb_handlers : handler array;
}

and ext_stub = {
  es_digest : string;  (** MD5 of [es_source]; the cache key *)
  es_source : string;
}

and fn_value =
  | Fn_global of Symbol.t * Digest.t
      (** Callable through [CALL_SYM (cell, expected_abi_hash, args)]. *)
  | Fn_closure of chunk * Obj.t array  (** Captured values, prepended to params *)
  | Fn_host of (Obj.t array -> Obj.t)  (** Runtime-provided callable (e.g. `k`) *)

and vm_callable =
  | Vm_chunk of chunk
  | Vm_host of (Obj.t array -> Obj.t)
  | Vm_value of Obj.t  (** Top-level value definition, evaluated once *)
  | Vm_state_slot of Symbol.t
  | Vm_stale of Diagnostic.t

let is_terminal = function
  | RET _ | TAIL_CALL _ | JOIN_JUMP _ | MATCH_FAIL _ -> true
  | LOAD_LIT _ | LOAD_GLOBAL _ | MOVE _ | CALL _ | MAKE_CLOSURE _
  | MAKE_TUPLE _ | TUPLE_PROJ _ | MAKE_STRUCT _ | MAKE_CTOR _ | FIELD _
  | CTOR_FIELD _ | SWITCH_TAG _ | SWITCH_LIT _ | SWITCH_NAT _ | PERFORM _
  | HANDLE _ | MASK _ | INTRINSIC _ | EXT_OCAML _ | NAT_SUCC _ ->
      false

(* ------------------------------------------------------------------ *)
(* Runtime value constructors                                          *)
(* ------------------------------------------------------------------ *)

let make_tuple (args : Obj.t array) : Obj.t = Obj.repr args

let as_fields (v : Obj.t) : Obj.t array = Obj.obj v

let tuple_proj (v : Obj.t) (idx : int) : Obj.t = Array.unsafe_get (as_fields v) idx

let make_struct (args : Obj.t array) : Obj.t = Obj.repr args

let field (v : Obj.t) (idx : int) : Obj.t = Array.unsafe_get (as_fields v) idx

let make_ctor ~(tag : int) ~(unboxed : bool) (args : Obj.t array) : Obj.t =
  if unboxed then (
    if Array.length args <> 1 then
      invalid_arg "Bytecode.make_ctor: unboxed constructor arity";
    args.(0))
  else
    let n = Array.length args in
    let block = Array.make (n + 1) (Obj.repr 0) in
    block.(0) <- Obj.repr tag;
    Array.blit args 0 block 1 n;
    Obj.repr block

let ctor_tag (v : Obj.t) : int = Obj.obj (Array.unsafe_get (as_fields v) 0)

let ctor_field (v : Obj.t) (idx : int) : Obj.t =
  Array.unsafe_get (as_fields v) (idx + 1)

(* `Bool = False | True`, so the canonical tag is 0 for [false], 1 for [true]. *)
let make_bool (b : bool) : Obj.t =
  make_ctor ~tag:(if b then 1 else 0) ~unboxed:false [||]

let make_none () : Obj.t = make_ctor ~tag:0 ~unboxed:false [||]

let make_some (v : Obj.t) : Obj.t = make_ctor ~tag:1 ~unboxed:false [| v |]

let value_of_literal (l : Literal.t) : Obj.t =
  match l with
  | Literal.LUnit -> Obj.repr ()
  | Literal.LBool b -> make_bool b
  | Literal.LNat z -> Obj.repr z
  | Literal.LInt i -> Obj.repr (Int64.to_int i)
  | Literal.LFloat f -> Obj.repr f
  | Literal.LChar c -> Obj.repr c
  | Literal.LString s -> Obj.repr s

let literal_matches (l : Literal.t) (v : Obj.t) : bool =
  match l with
  | Literal.LUnit -> true
  | Literal.LBool b -> ctor_tag v = if b then 1 else 0
  | Literal.LNat z -> Z.equal z (Obj.obj v)
  | Literal.LInt i -> Int.equal (Int64.to_int i) (Obj.obj v)
  | Literal.LFloat f ->
      Int64.equal (Int64.bits_of_float f) (Int64.bits_of_float (Obj.obj v))
  | Literal.LChar c -> Uchar.equal c (Obj.obj v)
  | Literal.LString s -> String.equal s (Obj.obj v)

(* ------------------------------------------------------------------ *)
(* Compiler                                                            *)
(* ------------------------------------------------------------------ *)

type emitter = { mutable data : instr array; mutable len : int }

let emitter_create () : emitter =
  { data = Array.make 32 (MATCH_FAIL "empty"); len = 0 }

let emitter_push (e : emitter) (i : instr) : unit =
  if e.len = Array.length e.data then begin
    let next = Array.make (max 16 (2 * e.len)) (MATCH_FAIL "empty") in
    Array.blit e.data 0 next 0 e.len;
    e.data <- next
  end;
  e.data.(e.len) <- i;
  e.len <- e.len + 1

let emitter_contents (e : emitter) : instr array = Array.sub e.data 0 e.len

type cstate = {
  st_sym : Symbol.t;
  st_abi_hash : Digest.t;
  st_num_params : int;
  st_unboxed : Symbol.t -> bool;
  mutable st_num_regs : int;
  mutable st_num_labels : int;
  st_label_pc : (int, int) Hashtbl.t;
  mutable st_blocks : block option array;
  mutable st_num_blocks : int;
  mutable st_joins : (int * int array) Symbol.Map.t;
  mutable st_emit : emitter;
}

let fresh_reg (st : cstate) : int =
  let r = st.st_num_regs in
  st.st_num_regs <- r + 1;
  r

let fresh_label (st : cstate) : int =
  let l = st.st_num_labels in
  st.st_num_labels <- l + 1;
  l

let place_label (st : cstate) (l : int) : unit =
  Hashtbl.replace st.st_label_pc l st.st_emit.len

let new_block (st : cstate) : int =
  let b = st.st_num_blocks in
  st.st_num_blocks <- b + 1;
  if b >= Array.length st.st_blocks then begin
    let next = Array.make (max 8 (2 * Array.length st.st_blocks)) None in
    Array.blit st.st_blocks 0 next 0 (Array.length st.st_blocks);
    st.st_blocks <- next
  end;
  b

let set_block (st : cstate) (b : int) (blk : block) : unit =
  st.st_blocks.(b) <- Some blk

let emit (st : cstate) (i : instr) : unit = emitter_push st.st_emit i

let var_reg (env : int Symbol.Map.t) (v : Symbol.t) : int =
  match Symbol.Map.find_opt v env with
  | Some r -> r
  | None -> failwith ("bytecode: unbound runtime variable " ^ Symbol.qualified v)

let atom_reg (st : cstate) (env : int Symbol.Map.t) (a : Anf_ir.anf_atom) : int =
  match a with
  | Anf_ir.AVar v -> var_reg env v
  | Anf_ir.ALit l ->
      let r = fresh_reg st in
      emit st (LOAD_LIT (r, l));
      r
  | Anf_ir.AGlobal (sym, abi) ->
      let r = fresh_reg st in
      emit st (LOAD_GLOBAL (r, sym, abi));
      r

let atom_regs (st : cstate) (env : int Symbol.Map.t) (atoms : Anf_ir.anf_atom list) :
    int array =
  Array.of_list (List.map (atom_reg st env) atoms)

let finish_block (st : cstate) (params : int array) : block =
  (match if st.st_emit.len = 0 then None else Some st.st_emit.data.(st.st_emit.len - 1) with
  | Some i when is_terminal i -> ()
  | _ -> emitter_push st.st_emit (MATCH_FAIL "unterminated block"));
  let code = emitter_contents st.st_emit in
  {
    bl_code = code;
    bl_params = params;
    bl_spans = Array.make (Array.length code) Span.dummy;
  }

let rec compile_expr (st : cstate) (env : int Symbol.Map.t) (e : Anf_ir.anf_expr) :
    unit =
  match e with
  | Anf_ir.AReturn a -> emit st (RET (atom_reg st env a))
  | Anf_ir.ALet (v, comp, rest) -> compile_let st env v comp rest
  | Anf_ir.AJoin { label; params; join_body; rest } ->
      compile_join st env label params join_body rest
  | Anf_ir.AJump (label, atoms) -> compile_jump st env label atoms
  | Anf_ir.ASwitch { scrut; cases; default } ->
      compile_switch st env scrut cases default
  | Anf_ir.ASwitchNat { scrut; zero_case; succ_var; succ_case } ->
      compile_switch_nat st env scrut zero_case succ_var succ_case
  | Anf_ir.ASwitchLit { scrut; cases; default } ->
      compile_switch_lit st env scrut cases default

and compile_let (st : cstate) (env : int Symbol.Map.t) (v : Symbol.t)
    (comp : Anf_ir.anf_comp) (rest : Anf_ir.anf_expr) : unit =
  match (comp, rest) with
  | Anf_ir.CCall { fn; args; is_tail = true }, Anf_ir.AReturn (Anf_ir.AVar v')
    when Symbol.equal v v' ->
      let f = atom_reg st env fn in
      emit st (TAIL_CALL (f, atom_regs st env args))
  | _ ->
      let dst = fresh_reg st in
      compile_comp st env dst comp;
      compile_expr st (Symbol.Map.add v dst env) rest

and compile_comp (st : cstate) (env : int Symbol.Map.t) (dst : int)
    (comp : Anf_ir.anf_comp) : unit =
  match comp with
  | Anf_ir.CAtom (Anf_ir.AVar v) -> emit st (MOVE (dst, var_reg env v))
  | Anf_ir.CAtom (Anf_ir.ALit l) -> emit st (LOAD_LIT (dst, l))
  | Anf_ir.CAtom (Anf_ir.AGlobal (sym, abi)) ->
      emit st (LOAD_GLOBAL (dst, sym, abi))
  | Anf_ir.CCall { fn; args; is_tail = _ } ->
      let f = atom_reg st env fn in
      emit st (CALL (dst, f, atom_regs st env args))
  | Anf_ir.CMakeClosure { fn; captures } ->
      emit st (MAKE_CLOSURE (dst, fn, atom_regs st env captures))
  | Anf_ir.CMakeTuple atoms -> emit st (MAKE_TUPLE (dst, atom_regs st env atoms))
  | Anf_ir.CTupleProj { target; idx } ->
      emit st (TUPLE_PROJ (dst, atom_reg st env target, idx))
  | Anf_ir.CMakeStruct (sym, atoms) ->
      emit st
        (MAKE_STRUCT (dst, sym, st.st_unboxed sym, atom_regs st env atoms))
  | Anf_ir.CMakeCtor { ctor; tag; unboxed; args } ->
      emit st (MAKE_CTOR (dst, ctor, tag, unboxed, atom_regs st env args))
  | Anf_ir.CField { target; idx; unboxed } ->
      let t = atom_reg st env target in
      if unboxed then emit st (MOVE (dst, t)) else emit st (FIELD (dst, t, idx))
  | Anf_ir.CCtorField { target; idx; unboxed; ctor_tag = _ } ->
      let t = atom_reg st env target in
      if unboxed then emit st (MOVE (dst, t))
      else emit st (CTOR_FIELD (dst, t, idx))
  | Anf_ir.CPerform { eff_sym; op_idx; args } ->
      emit st
        (PERFORM (dst, eff_sym.Symbol.id, op_idx, atom_regs st env args))
  | Anf_ir.CHandle bundle ->
      emit st (HANDLE (dst, compile_handle st env bundle))
  | Anf_ir.CMask { skip; eff_sym; body_fn; captures } ->
      emit st
        (MASK (dst, skip, eff_sym.Symbol.id, body_fn, atom_regs st env captures))
  | Anf_ir.CIntrinsic (id, atoms) ->
      emit st (INTRINSIC (dst, id, atom_regs st env atoms))
  | Anf_ir.CExtOcaml { raw_code; args } ->
      emit st
        ( EXT_OCAML
            ( dst,
              { es_digest = Digest.to_hex (Digest.string raw_code);
                es_source = raw_code },
              atom_regs st env args ) )
  | Anf_ir.CNatSucc a -> emit st (NAT_SUCC (dst, atom_reg st env a))

and compile_handle (st : cstate) (env : int Symbol.Map.t)
    (bundle : Anf_ir.anf_handler_bundle) : handler_bundle =
  let body_block = new_block st in
  set_block st body_block (compile_sub_block st env bundle.body_expr [||]);
  let ret_reg = fresh_reg st in
  let ret_block = new_block st in
  set_block st ret_block
    (compile_sub_block st (Symbol.Map.add bundle.ret_var ret_reg env)
       bundle.ret_expr [||]);
  let handlers =
    List.map
      (fun (h : Anf_ir.anf_eff_handler) ->
        let ops =
          List.map
            (fun (op : Anf_ir.anf_handler_op) ->
              let params =
                Array.of_list (List.map (fun _ -> fresh_reg st) op.params)
              in
              let k =
                match op.k_kind with
                | Anf_ir.Anf_k_unused -> None
                | (Anf_ir.Anf_k_tail v | Anf_ir.Anf_k_scoped v
                  | Anf_ir.Anf_k_detached v) as kind ->
                    Some (kind, v, fresh_reg st)
              in
              let op_env =
                List.fold_left2
                  (fun m p r -> Symbol.Map.add p r m)
                  env op.params (Array.to_list params)
              in
              let op_env =
                match k with
                | None -> op_env
                | Some (_, kv, kr) -> Symbol.Map.add kv kr op_env
              in
              let block = new_block st in
              set_block st block (compile_sub_block st op_env op.op_body [||]);
              {
                ho_idx = op.op_idx;
                ho_params = params;
                ho_k = Option.map (fun (kind, _, r) -> (kind, r)) k;
                ho_block = block;
              })
            h.ops
        in
        {
          h_eff_sym = h.eff_sym.Symbol.id;
          h_tier = h.tier;
          h_ops = Array.of_list ops;
        })
      bundle.handlers
  in
  {
    hb_body = body_block;
    hb_ret = ret_block;
    hb_ret_var = ret_reg;
    hb_handlers = Array.of_list handlers;
  }

and compile_sub_block (st : cstate) (env : int Symbol.Map.t) (e : Anf_ir.anf_expr)
    (params : int array) : block =
  let saved = st.st_emit in
  st.st_emit <- emitter_create ();
  compile_expr st env e;
  let blk = finish_block st params in
  st.st_emit <- saved;
  blk

and compile_join (st : cstate) (env : int Symbol.Map.t) (label : Symbol.t)
    (params : Symbol.t list) (join_body : Anf_ir.anf_expr)
    (rest : Anf_ir.anf_expr) : unit =
  let block_id = new_block st in
  let param_regs = Array.of_list (List.map (fun _ -> fresh_reg st) params) in
  let saved_joins = st.st_joins in
  st.st_joins <- Symbol.Map.add label (block_id, param_regs) saved_joins;
  let join_env =
    List.fold_left2
      (fun m p r -> Symbol.Map.add p r m)
      env params (Array.to_list param_regs)
  in
  set_block st block_id (compile_sub_block st join_env join_body param_regs);
  compile_expr st env rest;
  st.st_joins <- saved_joins

and compile_jump (st : cstate) (env : int Symbol.Map.t) (label : Symbol.t)
    (atoms : Anf_ir.anf_atom list) : unit =
  match Symbol.Map.find_opt label st.st_joins with
  | None -> failwith ("bytecode: unbound join label " ^ Symbol.qualified label)
  | Some (block_id, param_regs) ->
      let args = atom_regs st env atoms in
      if Array.length args <> Array.length param_regs then
        failwith ("bytecode: join arity mismatch at " ^ Symbol.qualified label);
      emit st (JOIN_JUMP (block_id, args))

and compile_switch (st : cstate) (env : int Symbol.Map.t)
    (scrut : Anf_ir.anf_atom) (cases : (int * Anf_ir.anf_expr) list)
    (default : Anf_ir.anf_expr option) : unit =
  let scrut_reg = atom_reg st env scrut in
  let labelled =
    List.map (fun (tag, body) -> (tag, body, fresh_label st)) cases
  in
  let default_lbl = fresh_label st in
  emit st
    ( SWITCH_TAG
        ( scrut_reg,
          Array.of_list (List.map (fun (tag, _, l) -> (tag, l)) labelled),
          default_lbl ) );
  List.iter
    (fun (_, body, lbl) ->
      place_label st lbl;
      compile_expr st env body)
    labelled;
  place_label st default_lbl;
  match default with
  | Some body -> compile_expr st env body
  | None ->
      emit st
        (MATCH_FAIL ("no constructor match in " ^ Symbol.qualified st.st_sym))

and compile_switch_nat (st : cstate) (env : int Symbol.Map.t)
    (scrut : Anf_ir.anf_atom) (zero_case : Anf_ir.anf_expr)
    (succ_var : Symbol.t) (succ_case : Anf_ir.anf_expr) : unit =
  let scrut_reg = atom_reg st env scrut in
  let zero_lbl = fresh_label st in
  let succ_lbl = fresh_label st in
  let succ_reg = fresh_reg st in
  emit st (SWITCH_NAT (scrut_reg, zero_lbl, succ_reg, succ_lbl));
  place_label st zero_lbl;
  compile_expr st env zero_case;
  place_label st succ_lbl;
  compile_expr st (Symbol.Map.add succ_var succ_reg env) succ_case

and compile_switch_lit (st : cstate) (env : int Symbol.Map.t)
    (scrut : Anf_ir.anf_atom) (cases : (Literal.t * Anf_ir.anf_expr) list)
    (default : Anf_ir.anf_expr option) : unit =
  let scrut_reg = atom_reg st env scrut in
  let labelled =
    List.map (fun (lit, body) -> (lit, body, fresh_label st)) cases
  in
  let default_lbl = fresh_label st in
  emit st
    ( SWITCH_LIT
        ( scrut_reg,
          Array.of_list (List.map (fun (lit, _, l) -> (lit, l)) labelled),
          default_lbl ) );
  List.iter
    (fun (_, body, lbl) ->
      place_label st lbl;
      compile_expr st env body)
    labelled;
  place_label st default_lbl;
  match default with
  | Some body -> compile_expr st env body
  | None ->
      emit st
        (MATCH_FAIL ("no literal match in " ^ Symbol.qualified st.st_sym))

let make_state (d : Anf_ir.anf_fun_decl) ~(is_unboxed_single : Symbol.t -> bool) :
    cstate =
  {
    st_sym = d.Anf_ir.sym;
    st_abi_hash = d.Anf_ir.abi_hash;
    st_num_params = List.length d.Anf_ir.params;
    st_unboxed = is_unboxed_single;
    st_num_regs = List.length d.Anf_ir.params;
    st_num_labels = 0;
    st_label_pc = Hashtbl.create 16;
    st_blocks = Array.make 8 None;
    st_num_blocks = 0;
    st_joins = Symbol.Map.empty;
    st_emit = emitter_create ();
  }

let finish_chunk (st : cstate) (entry : block) : chunk =
  let labels =
    Array.init st.st_num_labels (fun l ->
        match Hashtbl.find_opt st.st_label_pc l with
        | Some pc -> pc
        | None ->
            failwith (Printf.sprintf "bytecode: label %d was never placed" l))
  in
  let blocks =
    Array.init st.st_num_blocks (fun b ->
        match st.st_blocks.(b) with
        | Some blk -> blk
        | None ->
            failwith (Printf.sprintf "bytecode: block %d was never filled" b))
  in
  {
    ch_sym = st.st_sym;
    ch_abi_hash = st.st_abi_hash;
    ch_num_params = st.st_num_params;
    ch_num_regs = st.st_num_regs;
    ch_code = entry.bl_code;
    ch_pc_spans = entry.bl_spans;
    ch_blocks = blocks;
    ch_labels = labels;
  }

let rec bind_params (env : int Symbol.Map.t) (i : int) (ps : Symbol.t list) :
    int Symbol.Map.t =
  match ps with
  | [] -> env
  | p :: rest -> bind_params (Symbol.Map.add p i env) (i + 1) rest

(* Sub-millisecond: one declaration compiles into one chunk, independent of
   the rest of the module. *)
let compile_fun_decl ?(is_unboxed_single = fun _ -> false)
    (d : Anf_ir.anf_fun_decl) : chunk =
  let st = make_state d ~is_unboxed_single in
  let env = bind_params Symbol.Map.empty 0 d.Anf_ir.params in
  compile_expr st env d.Anf_ir.body;
  finish_chunk st (finish_block st [||])

let compile_expr_chunk ?(is_unboxed_single = fun _ -> false) ~(sym : Symbol.t)
    ~(abi_hash : Digest.t) (e : Anf_ir.anf_expr) : chunk =
  let st =
    make_state
      { Anf_ir.sym; abi_hash; params = []; body = e }
      ~is_unboxed_single
  in
  compile_expr st Symbol.Map.empty e;
  finish_chunk st (finish_block st [||])

