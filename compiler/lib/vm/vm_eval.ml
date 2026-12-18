(* Layer 3 §4.1: live register-frame evaluator.

   The evaluator executes [Bytecode.chunk]s over [Obj.t] register frames:

   - [TAIL_CALL] reuses the current frame array in place and loops, so tail
     recursion runs in constant stack (and allocates no frame when the callee
     needs no more registers than the caller);
   - [CALL]/[TAIL_CALL] to a global symbol dispatch through the definition
     cell implementing Gate 2: a fiber that is unwinding a [Scope] cleanup
     ([unwinding_world = Some world]) resolves the original signed revision
     from the snapshot; otherwise the fiber must be at the current
     [schema_epoch] and the cell must be valid at the expected ABI hash,
     suspending through [Sym_cell] otherwise;
   - [HANDLE] lowers the four flat tiers directly over [Evv], sharing [outer]
     as the [parent_evv] of every bundle entry and running [ret_expr] once
     after the body returns (or skipping it after an abort-tier exit);
   - [MASK] is [Evv.mask]. *)

module Rt = Mafuyu_runtime

open Bytecode

type t = {
  vm_registry : Sym_cell.Registry.t;
  vm_chunks : (int, chunk) Hashtbl.t;
  mutable vm_layouts : (Symbol.t * Anf_ir.type_layout) list;
  vm_states : (int, Obj.t ref) Hashtbl.t;
  vm_state_inits : (int, chunk) Hashtbl.t;
  vm_ffi_env : Ffi_bridge.env;
}

(* Per-Domain stack of active register frames, used to build suspension
   stacks and .mf spans without touching the interpreter hot loop much. *)
type active_frame = {
  mutable af_chunk : chunk;
  mutable af_spans : Span.t array;
  mutable af_pc : int;
}

let frames_key : active_frame list ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref [])

let push_frame (f : active_frame) : unit =
  let cell = Domain.DLS.get frames_key in
  cell := f :: !cell

let pop_frame () : unit =
  let cell = Domain.DLS.get frames_key in
  match !cell with _ :: rest -> cell := rest | [] -> ()

let frame_span (af : active_frame) : Span.t =
  if af.af_pc >= 0 && af.af_pc < Array.length af.af_spans then
    af.af_spans.(af.af_pc)
  else Span.dummy

let current_stack () : Sym_cell.frame_info list =
  let cell = Domain.DLS.get frames_key in
  List.map
    (fun af ->
      {
        Sym_cell.fi_sym = af.af_chunk.ch_sym;
        fi_pc = af.af_pc;
        fi_span = frame_span af;
      })
    !cell

let current_span () : string =
  let cell = Domain.DLS.get frames_key in
  match !cell with
  | af :: _ -> Sym_cell.format_span (frame_span af)
  | [] -> Sym_cell.format_span Span.dummy

let unboxed_lookup (vm : t) (sym : Symbol.t) : bool =
  match List.find_opt (fun (s, _) -> Symbol.equal s sym) vm.vm_layouts with
  | Some (_, Anf_ir.Unboxed_single) -> true
  | Some _ | None -> false

(* ------------------------------------------------------------------ *)
(* State slots                                                         *)
(* ------------------------------------------------------------------ *)

let state_slot (vm : t) (sym : Symbol.t) : Obj.t ref =
  match Hashtbl.find_opt vm.vm_states sym.Symbol.id with
  | Some r -> r
  | None ->
      let r = ref (Obj.repr ()) in
      Hashtbl.add vm.vm_states sym.Symbol.id r;
      r

let get_state (vm : t) (sym : Symbol.t) : Obj.t = !(state_slot vm sym)

let set_state (vm : t) (sym : Symbol.t) (v : Obj.t) : unit =
  (state_slot vm sym) := v

(* ------------------------------------------------------------------ *)
(* Call planning and frame dispatch                                    *)
(* ------------------------------------------------------------------ *)

type call_plan =
  | Plan_chunk of chunk * Obj.t array * Obj.t array * Sym_cell.trace_cfg option
  | Plan_result of Obj.t

let find_chunk (vm : t) (sym : Symbol.t) : chunk =
  match Hashtbl.find_opt vm.vm_chunks sym.Symbol.id with
  | Some ch -> ch
  | None -> failwith ("Vm_eval: chunk not loaded for " ^ Symbol.qualified sym)

let stale_def (sym : Symbol.t) (expected : Digest.t) (actual : Digest.t option)
    (status : Sym_cell.def_status) : Sym_cell.suspension =
  Sym_cell.StaleDef
    {
      sd_sym = sym;
      sd_expected_abi_hash = expected;
      sd_actual_abi_hash = actual;
      sd_status = status;
      sd_stack = current_stack ();
    }

let stale_frame_call (sym : Symbol.t) (expected : Digest.t) (actual : Digest.t)
    : Sym_cell.suspension =
  Sym_cell.StaleFrameCall
    {
      sf_sym = sym;
      sf_expected_abi_hash = expected;
      sf_actual_abi_hash = actual;
      sf_stack = current_stack ();
    }

let tail_identity_args (a : Obj.t array) : Obj.t =
  if Array.length a = 0 then Obj.repr () else a.(0)

let rec plan_chunk_args (vm : t) (ch : chunk) (caps : Obj.t array)
    (args : Obj.t array) (trace : Sym_cell.trace_cfg option) : call_plan =
  let total = Array.length caps + Array.length args in
  if total < ch.ch_num_params then
    Plan_result (Obj.repr (Fn_closure (ch, Array.append caps args)))
  else if total = ch.ch_num_params then Plan_chunk (ch, caps, args, trace)
  else
    let need = ch.ch_num_params - Array.length caps in
    let first = Array.sub args 0 need in
    let rest = Array.sub args need (Array.length args - need) in
    let v = exec_chunk vm ch caps first in
    Plan_result (call_value vm v rest)

and plan_callable (vm : t) (sym : Symbol.t) (code : vm_callable)
    (args : Obj.t array) (trace : Sym_cell.trace_cfg option) : call_plan =
  match code with
  | Vm_chunk ch ->
      if ch.ch_num_params = 0 then Plan_result (eval_value_chunk vm sym ch)
      else plan_chunk_args vm ch [||] args trace
  | Vm_host f -> Plan_result (f args)
  | Vm_value v ->
      if Array.length args <> 0 then
        invalid_arg
          ("Vm_eval: top-level value " ^ Symbol.qualified sym
         ^ " called with arguments");
      Plan_result v
  | Vm_state_slot _ ->
      invalid_arg
        ("Vm_eval: state slot " ^ Symbol.qualified sym ^ " is not callable")
  | Vm_stale diag -> Sym_cell.suspend (stale_def sym (Digest.string "") None (Sym_cell.Def_stale diag))

and plan_global (vm : t) (sym : Symbol.t) (expected : Digest.t)
    (args : Obj.t array) : call_plan =
  let ctx = Rt.Fiber_ctx.current () in
  match ctx.unwinding_world with
  | Some world -> (
      match
        List.find_opt
          (fun (id, abi, _) ->
            id = sym.Symbol.id && Digest.equal abi expected)
          world
      with
      | Some (_, _, fn) -> Plan_result (fn (Obj.repr args))
      | None -> (
          (* The snapshot predates the symbol (or was captured for another
             revision); fall back to an installed revision matching the ABI. *)
          match Sym_cell.Registry.find vm.vm_registry sym with
          | Some cell -> (
              let ver = Atomic.get cell.Sym_cell.version in
              match ver.status with
              | Sym_cell.Def_valid when Digest.equal ver.abi_hash expected ->
                  plan_callable vm sym ver.code args None
              | _ ->
                  Sym_cell.suspend
                    (stale_frame_call sym expected ver.abi_hash))
          | None ->
              Sym_cell.suspend
                (stale_def sym expected None
                   (Sym_cell.Def_stale
                      (Sym_cell.Registry.unbound_diagnostic sym)))))
  | None ->
      if ctx.birth_epoch <> Atomic.get Rt.Kernel_state.schema_epoch then
        raise Rt.Kernel_state.Eff_stale_epoch_unwind;
      (match Sym_cell.Registry.find vm.vm_registry sym with
      | None ->
          Sym_cell.suspend
            (stale_def sym expected None
               (Sym_cell.Def_stale
                  (Sym_cell.Registry.unbound_diagnostic sym)))
      | Some cell -> (
          let ver = Atomic.get cell.Sym_cell.version in
          match ver.status with
          | Sym_cell.Def_stale _ ->
              Sym_cell.suspend
                (stale_def sym expected (Some ver.abi_hash) ver.status)
          | Sym_cell.Def_valid ->
              if not (Digest.equal ver.abi_hash expected) then
                Sym_cell.suspend (stale_frame_call sym expected ver.abi_hash)
              else
                plan_callable vm sym ver.code args
                  (Atomic.get cell.Sym_cell.trace_hook)))

and plan_value (vm : t) (v : Obj.t) (args : Obj.t array) : call_plan =
  match (Obj.obj v : fn_value) with
  | Fn_global (sym, abi) -> plan_global vm sym abi args
  | Fn_closure (ch, caps) -> plan_chunk_args vm ch caps args None
  | Fn_host f -> Plan_result (f args)

and run_plan (vm : t) (plan : call_plan) : Obj.t =
  match plan with
  | Plan_result v -> v
  | Plan_chunk (ch, caps, args, trace) -> execute_plan vm ch caps args trace

and call_value (vm : t) (v : Obj.t) (args : Obj.t array) : Obj.t =
  run_plan vm (plan_value vm v args)

and execute_plan (vm : t) (ch : chunk) (caps : Obj.t array) (args : Obj.t array)
    (trace : Sym_cell.trace_cfg option) : Obj.t =
  let started = match trace with Some _ -> Unix.gettimeofday () | None -> 0.0 in
  (match trace with
  | Some cfg -> cfg.Sym_cell.on_event ch.ch_sym (Sym_cell.Trace_call args)
  | None -> ());
  match exec_chunk vm ch caps args with
  | result ->
      (match trace with
      | Some cfg ->
          cfg.on_event ch.ch_sym
            (Sym_cell.Trace_return
               { result; duration_ms = (Unix.gettimeofday () -. started) *. 1000.0 })
      | None -> ());
      result
  | exception exn ->
      (match trace with
      | Some cfg ->
          cfg.on_event ch.ch_sym
            (Sym_cell.Trace_raise
               { exn; duration_ms = (Unix.gettimeofday () -. started) *. 1000.0 })
      | None -> ());
      raise exn

and exec_chunk (vm : t) (ch : chunk) (caps : Obj.t array) (args : Obj.t array) :
    Obj.t =
  if Array.length caps + Array.length args <> ch.ch_num_params then
    invalid_arg
      (Printf.sprintf "Vm_eval.exec_chunk: %s expects %d args, got %d"
         (Symbol.qualified ch.ch_sym) ch.ch_num_params
         (Array.length caps + Array.length args));
  let regs = Array.make ch.ch_num_regs (Obj.repr ()) in
  Array.blit caps 0 regs 0 (Array.length caps);
  Array.blit args 0 regs (Array.length caps) (Array.length args);
  exec_code vm ch regs ch.ch_code ch.ch_pc_spans

and exec_code (vm : t) (chunk : chunk) (regs : Obj.t array)
    (code : instr array) (spans : Span.t array) : Obj.t =
  let af = { af_chunk = chunk; af_spans = spans; af_pc = 0 } in
  push_frame af;
  Fun.protect
    ~finally:pop_frame
    (fun () ->
      let cur_chunk = ref chunk in
      let cur_regs = ref regs in
      let cur_code = ref code in
      let cur_spans = ref spans in
      let pc = ref 0 in
      let result = ref (Obj.repr ()) in
      let running = ref true in
      let regs_of r = (!cur_regs).(r) in
      let reg_array regs_idx = Array.map regs_of regs_idx in
      while !running do
        af.af_pc <- !pc;
        af.af_spans <- !cur_spans;
        match (!cur_code).(!pc) with
        | RET r ->
            result := regs_of r;
            running := false
        | LOAD_LIT (dst, lit) ->
            (!cur_regs).(dst) <- value_of_literal lit;
            incr pc
        | LOAD_GLOBAL (dst, sym, expected) ->
            (!cur_regs).(dst) <- load_global vm sym expected;
            incr pc
        | MOVE (dst, src) ->
            (!cur_regs).(dst) <- regs_of src;
            incr pc
        | CALL (dst, fn_reg, arg_regs) ->
            let argv = reg_array arg_regs in
            let v = call_value vm (regs_of fn_reg) argv in
            (!cur_regs).(dst) <- v;
            incr pc
        | TAIL_CALL (fn_reg, arg_regs) ->
            let argv = reg_array arg_regs in
            (match plan_value vm (regs_of fn_reg) argv with
            | Plan_result v ->
                result := v;
                running := false
            | Plan_chunk (ch, caps, args, trace) ->
                (match trace with
                | Some cfg ->
                    cfg.Sym_cell.on_event ch.ch_sym
                      (Sym_cell.Trace_tail_call args)
                | None -> ());
                let regs' =
                  if Array.length !cur_regs >= ch.ch_num_regs then !cur_regs
                  else Array.make ch.ch_num_regs (Obj.repr ())
                in
                Array.blit caps 0 regs' 0 (Array.length caps);
                Array.blit args 0 regs' (Array.length caps) (Array.length args);
                cur_chunk := ch;
                cur_regs := regs';
                cur_code := ch.ch_code;
                cur_spans := ch.ch_pc_spans;
                af.af_chunk <- ch;
                pc := 0)
        | MAKE_CLOSURE (dst, fn_sym, cap_regs) ->
            let captured = reg_array cap_regs in
            let ch = find_chunk vm fn_sym in
            (!cur_regs).(dst) <- Obj.repr (Fn_closure (ch, captured));
            incr pc
        | MAKE_TUPLE (dst, arg_regs) ->
            (!cur_regs).(dst) <- make_tuple (reg_array arg_regs);
            incr pc
        | TUPLE_PROJ (dst, target, idx) ->
            (!cur_regs).(dst) <- tuple_proj (regs_of target) idx;
            incr pc
        | MAKE_STRUCT (dst, _sym, unboxed, arg_regs) ->
            let argv = reg_array arg_regs in
            let v =
              if unboxed then (
                if Array.length argv <> 1 then
                  invalid_arg "Vm_eval: unboxed struct arity";
                argv.(0))
              else make_struct argv
            in
            (!cur_regs).(dst) <- v;
            incr pc
        | MAKE_CTOR (dst, _ctor, tag, unboxed, arg_regs) ->
            (!cur_regs).(dst) <-
              make_ctor ~tag ~unboxed (reg_array arg_regs);
            incr pc
        | FIELD (dst, target, idx) ->
            (!cur_regs).(dst) <- field (regs_of target) idx;
            incr pc
        | CTOR_FIELD (dst, target, idx) ->
            (!cur_regs).(dst) <- ctor_field (regs_of target) idx;
            incr pc
        | SWITCH_TAG (r, cases, default) ->
            let tag = ctor_tag (regs_of r) in
            let lbl =
              match Array.find_opt (fun (t, _) -> t = tag) cases with
              | Some (_, l) -> l
              | None -> default
            in
            pc := (!cur_chunk).ch_labels.(lbl)
        | SWITCH_LIT (r, cases, default) ->
            let v = regs_of r in
            let lbl =
              match Array.find_opt (fun (lit, _) -> literal_matches lit v) cases with
              | Some (_, l) -> l
              | None -> default
            in
            pc := (!cur_chunk).ch_labels.(lbl)
        | SWITCH_NAT (r, zero_lbl, succ_reg, succ_lbl) ->
            let n : Z.t = Obj.obj (regs_of r) in
            if Z.equal n Z.zero then pc := (!cur_chunk).ch_labels.(zero_lbl)
            else begin
              (!cur_regs).(succ_reg) <- Obj.repr (Z.pred n);
              pc := (!cur_chunk).ch_labels.(succ_lbl)
            end
        | JOIN_JUMP (block_id, arg_regs) ->
            let blk = (!cur_chunk).ch_blocks.(block_id) in
            let argv = reg_array arg_regs in
            if Array.length argv <> Array.length blk.bl_params then
              invalid_arg "Vm_eval: join arity mismatch";
            Array.iteri
              (fun i r -> (!cur_regs).(r) <- argv.(i))
              blk.bl_params;
            cur_code := blk.bl_code;
            cur_spans := blk.bl_spans;
            pc := 0
        | PERFORM (dst, eff_id, op_idx, arg_regs) ->
            let argv = reg_array arg_regs in
            let v = Rt.Evv.perform ~eff_sym:eff_id ~op_idx ~args:argv in
            (!cur_regs).(dst) <- v;
            incr pc
        | HANDLE (dst, bundle) ->
            let v = run_handle vm !cur_chunk !cur_regs bundle in
            (!cur_regs).(dst) <- v;
            incr pc
        | MASK (dst, skip, eff_id, body_fn, cap_regs) ->
            let captured = reg_array cap_regs in
            let ch = find_chunk vm body_fn in
            let v =
              Rt.Evv.mask ~skip ~eff_sym:eff_id (fun () ->
                  let args = Array.append captured [| Obj.repr () |] in
                  exec_chunk vm ch [||] args)
            in
            (!cur_regs).(dst) <- v;
            incr pc
        | INTRINSIC (dst, id, arg_regs) ->
            let argv = reg_array arg_regs in
            let v = Ffi_bridge.apply vm.vm_ffi_env id argv in
            (!cur_regs).(dst) <- v;
            incr pc
        | EXT_OCAML (dst, stub, arg_regs) ->
            let argv = reg_array arg_regs in
            let v =
              Ffi_bridge.run_ext_ocaml ~digest:stub.es_digest
                ~raw_code:stub.es_source argv
            in
            (!cur_regs).(dst) <- v;
            incr pc
        | NAT_SUCC (dst, src) ->
            let n : Z.t = Obj.obj (regs_of src) in
            (!cur_regs).(dst) <- Obj.repr (Z.succ n);
            incr pc
        | MATCH_FAIL msg -> failwith ("Vm_eval: " ^ msg)
      done;
      !result)

and run_handle (vm : t) (chunk : chunk) (regs : Obj.t array)
    (bundle : handler_bundle) : Obj.t =
  let ctx = Rt.Fiber_ctx.current () in
  let outer = ctx.evv in
  let built =
    Array.map
      (fun (h : handler) ->
        let entry =
          match h.h_tier with
          | Anf_ir.Anf_tier_tail_ops ->
              let max_idx =
                Array.fold_left (fun m op -> max m op.ho_idx) (-1) h.h_ops
              in
              let ops =
                Array.make (max_idx + 1) (fun _ ->
                    failwith "Vm_eval: unknown operation index in Tail_ops")
              in
              let tail_k = Obj.repr (Fn_host tail_identity_args) in
              Array.iter
                (fun (op : handler_op) ->
                  ops.(op.ho_idx) <- fun argv ->
                    let k =
                      match op.ho_k with
                      | None -> None
                      | Some (Anf_ir.Anf_k_tail _, _) -> Some tail_k
                      | Some (Anf_ir.Anf_k_unused, _) -> None
                      | Some
                          ((Anf_ir.Anf_k_scoped _ | Anf_ir.Anf_k_detached _), _)
                        ->
                          invalid_arg
                            "Vm_eval: non-tail continuation in Tail_ops"
                    in
                    run_op vm chunk regs op argv k)
                h.h_ops;
              {
                Rt.Fiber_ctx.eff_sym = h.h_eff_sym;
                handler = Rt.Fiber_ctx.Tail_ops ops;
                parent_evv = outer;
              }
          | Anf_ir.Anf_tier_abort ->
              let pid = Rt.Fiber_ctx.fresh_prompt_id () in
              {
                Rt.Fiber_ctx.eff_sym = h.h_eff_sym;
                handler = Rt.Fiber_ctx.Abort_prompt pid;
                parent_evv = outer;
              }
          | Anf_ir.Anf_tier_ctl_scoped | Anf_ir.Anf_tier_ctl_detached ->
              let pid = Rt.Fiber_ctx.fresh_prompt_id () in
              {
                Rt.Fiber_ctx.eff_sym = h.h_eff_sym;
                handler =
                  Rt.Fiber_ctx.Deep_prompt
                    { prompt_id = pid; fork_depth = ctx.fork_depth };
                parent_evv = outer;
              }
        in
        (h, entry))
      bundle.hb_handlers
  in
  let entries = Array.to_list (Array.map snd built) in
  let wrappers =
    Array.to_list
      (Array.map
         (fun (h, entry) ->
           match h.h_tier with
           | Anf_ir.Anf_tier_tail_ops -> fun (body : unit -> Obj.t) -> body ()
           | Anf_ir.Anf_tier_abort ->
               let pid =
                 match entry.Rt.Fiber_ctx.handler with
                 | Rt.Fiber_ctx.Abort_prompt p -> p
                 | _ -> assert false
               in
               fun body ->
                 Rt.Evv.with_abort_prompt_bt ~prompt_id:pid
                   ~on_abort:(fun op_idx args _bt ->
                     run_op_by_idx vm chunk regs h.h_ops op_idx args None)
                   body
           | Anf_ir.Anf_tier_ctl_scoped | Anf_ir.Anf_tier_ctl_detached ->
               fun body ->
                 Rt.Evv.with_deep_prompt ~entry
                   ~on_op:(fun op_idx args raw ->
                     match
                       Array.find_opt (fun op -> op.ho_idx = op_idx) h.h_ops
                     with
                     | None ->
                         invalid_arg
                           (Printf.sprintf
                              "Vm_eval: handler for effect %d has no operation %d"
                              h.h_eff_sym op_idx)
                     | Some op ->
                         let k =
                           match op.ho_k with
                           | None -> None
                           | Some (Anf_ir.Anf_k_unused, _) -> None
                           | Some
                               ((Anf_ir.Anf_k_tail _ | Anf_ir.Anf_k_scoped _), _) ->
                               Some
                                 (Obj.repr
                                    (Fn_host (fun a ->
                                         let v =
                                           if Array.length a = 0 then
                                             Obj.repr ()
                                           else a.(0)
                                         in
                                         match Rt.Evv.try_resume_raw raw v with
                                         | Some result -> result
                                         | None ->
                                             failwith
                                               "Vm_eval: continuation already consumed")))
                           | Some (Anf_ir.Anf_k_detached _, _) ->
                               Some (Obj.repr raw)
                         in
                         run_op vm chunk regs op args k)
                   ~auto_cancel:true body)
         built)
  in
  let body_blk = chunk.ch_blocks.(bundle.hb_body) in
  let ret_blk = chunk.ch_blocks.(bundle.hb_ret) in
  Rt.Evv.with_bundle entries (fun () ->
      let rec install = function
        | [] ->
            let v = exec_code vm chunk regs body_blk.bl_code body_blk.bl_spans in
            Rt.Evv.with_evv outer (fun () ->
                let ret_regs = Array.copy regs in
                ret_regs.(bundle.hb_ret_var) <- v;
                exec_code vm chunk ret_regs ret_blk.bl_code ret_blk.bl_spans)
        | w :: rest -> w (fun () -> install rest)
      in
      install wrappers)

and run_op (vm : t) (chunk : chunk) (regs : Obj.t array) (op : handler_op)
    (args : Obj.t array) (k_value : Obj.t option) : Obj.t =
  if Array.length op.ho_params <> Array.length args then
    invalid_arg "Vm_eval.run_op: operation arity mismatch";
  let op_regs = Array.copy regs in
  Array.iteri (fun i r -> op_regs.(r) <- args.(i)) op.ho_params;
  (match (op.ho_k, k_value) with
  | Some (_, kr), Some kv -> op_regs.(kr) <- kv
  | Some (Anf_ir.Anf_k_unused, _), None -> ()
  | Some (_, _), None ->
      invalid_arg "Vm_eval.run_op: missing continuation value"
  | None, _ -> ());
  let blk = chunk.ch_blocks.(op.ho_block) in
  exec_code vm chunk op_regs blk.bl_code blk.bl_spans

and run_op_by_idx (vm : t) (chunk : chunk) (regs : Obj.t array)
    (ops : handler_op array) (idx : int) (args : Obj.t array)
    (k_value : Obj.t option) : Obj.t =
  match Array.find_opt (fun op -> op.ho_idx = idx) ops with
  | Some op -> run_op vm chunk regs op args k_value
  | None ->
      invalid_arg
        (Printf.sprintf "Vm_eval: handler has no operation %d" idx)

and eval_value_chunk (vm : t) (sym : Symbol.t) (ch : chunk) : Obj.t =
  let run () = exec_chunk vm ch [||] [||] in
  match Sym_cell.Registry.find vm.vm_registry sym with
  | None -> run ()
  | Some cell -> (
      let ver = Atomic.get cell.Sym_cell.version in
      match ver.code with
      | Vm_value v -> v
      | Vm_chunk ch' when ch' == ch ->
          let v = run () in
          let cur = Atomic.get cell.Sym_cell.version in
          (match cur.code with
          | Vm_chunk ch'' when ch'' == ch ->
              Sym_cell.Registry.publish vm.vm_registry cell
                { cur with code = Vm_value v }
          | _ -> ());
          v
      | Vm_chunk _ | Vm_host _ | Vm_state_slot _ | Vm_stale _ -> run ())

and load_global (vm : t) (sym : Symbol.t) (expected : Digest.t) : Obj.t =
  match Sym_cell.Registry.find vm.vm_registry sym with
  | None -> Obj.repr (Fn_global (sym, expected))
  | Some cell -> (
      let ver = Atomic.get cell.Sym_cell.version in
      match ver.status with
      | Sym_cell.Def_stale _ -> Obj.repr (Fn_global (sym, expected))
      | Sym_cell.Def_valid -> (
          if not (Digest.equal ver.abi_hash expected) then
            Obj.repr (Fn_global (sym, expected))
          else
            match ver.code with
            | Vm_value v -> v
            | Vm_chunk _ | Vm_host _ | Vm_state_slot _ | Vm_stale _ ->
                Obj.repr (Fn_global (sym, expected))))

(* ------------------------------------------------------------------ *)
(* World snapshots                                                     *)
(* ------------------------------------------------------------------ *)

let capture_world_snapshot (vm : t) : Rt.Kernel_state.world_snapshot =
  Sym_cell.Registry.fold vm.vm_registry ~init:[] ~f:(fun cell acc ->
      let ver = Atomic.get cell.Sym_cell.version in
      match ver.status with
      | Sym_cell.Def_stale _ -> acc
      | Sym_cell.Def_valid ->
          let fn (boxed : Obj.t) : Obj.t =
            let args : Obj.t array = Obj.obj boxed in
            match ver.code with
            | Vm_chunk ch -> exec_chunk vm ch [||] args
            | Vm_host f -> f args
            | Vm_value v -> v
            | Vm_state_slot sym ->
                Obj.repr (Fn_global (sym, ver.abi_hash))
            | Vm_stale diag ->
                Sym_cell.suspend
                  (stale_def cell.sym ver.abi_hash None (Sym_cell.Def_stale diag))
          in
          (cell.sym.Symbol.id, ver.abi_hash, fn) :: acc)

let refresh_world (vm : t) : unit =
  Atomic.set Rt.Kernel_state.current_world (capture_world_snapshot vm)

(* ------------------------------------------------------------------ *)
(* Public loading / updating API                                       *)
(* ------------------------------------------------------------------ *)

let publish_version (vm : t) (cell : Sym_cell.sym_cell)
    (abi_hash : Digest.t) (meta : Sym_cell.def_meta)
    (status : Sym_cell.def_status) (code : vm_callable) : unit =
  let version : Sym_cell.def_version =
    {
      abi_hash;
      sig_hash = meta.meta_sig_hash;
      definitional_hash = meta.meta_definitional_hash;
      is_total = meta.meta_is_total;
      status;
      code;
    }
  in
  Sym_cell.Registry.publish vm.vm_registry cell version;
  refresh_world vm

let compile_decl (vm : t) (d : Anf_ir.anf_fun_decl) : chunk =
  let ch = Bytecode.compile_fun_decl ~is_unboxed_single:(unboxed_lookup vm) d in
  Hashtbl.replace vm.vm_chunks d.Anf_ir.sym.Symbol.id ch;
  ch

let update_def (vm : t) (d : Anf_ir.anf_fun_decl) (status : Sym_cell.def_status)
    (meta : Sym_cell.def_meta) : unit =
  let ch = compile_decl vm d in
  let cell = Sym_cell.Registry.ensure vm.vm_registry d.Anf_ir.sym in
  match status with
  | Sym_cell.Def_stale diag ->
      publish_version vm cell d.Anf_ir.abi_hash meta status
        (Bytecode.Vm_stale diag)
  | Sym_cell.Def_valid ->
      publish_version vm cell d.Anf_ir.abi_hash meta status
        (Bytecode.Vm_chunk ch);
      if ch.ch_num_params = 0 then ignore (eval_value_chunk vm d.Anf_ir.sym ch)

let load_module ?(meta = fun (d : Anf_ir.anf_fun_decl) ->
      Sym_cell.meta_of_abi d.Anf_ir.abi_hash)
    (vm : t) (m : Anf_ir.modul) : unit =
  vm.vm_layouts <- m.Anf_ir.layouts;
  let zero_arity = ref [] in
  List.iter
    (fun (d : Anf_ir.anf_fun_decl) ->
      let ch = compile_decl vm d in
      let cell = Sym_cell.Registry.ensure vm.vm_registry d.Anf_ir.sym in
      publish_version vm cell d.Anf_ir.abi_hash (meta d) Sym_cell.Def_valid
        (Bytecode.Vm_chunk ch);
      if ch.ch_num_params = 0 then zero_arity := (d.Anf_ir.sym, ch) :: !zero_arity)
    m.Anf_ir.funs;
  (* Top-level value definitions are evaluated once, in declaration order. *)
  List.iter
    (fun (sym, ch) -> ignore (eval_value_chunk vm sym ch))
    (List.rev !zero_arity);
  List.iter
    (fun ((state_sym, abi, init_expr) : Anf_ir.anf_state_decl) ->
      let cell = Sym_cell.Registry.ensure vm.vm_registry state_sym in
      publish_version vm cell abi (Sym_cell.meta_of_abi abi) Sym_cell.Def_valid
        (Bytecode.Vm_state_slot state_sym);
      let init_chunk =
        Bytecode.compile_expr_chunk ~is_unboxed_single:(unboxed_lookup vm)
          ~sym:state_sym ~abi_hash:abi init_expr
      in
      Hashtbl.replace vm.vm_state_inits state_sym.Symbol.id init_chunk;
      if not (Hashtbl.mem vm.vm_states state_sym.Symbol.id) then begin
        let v = exec_chunk vm init_chunk [||] [||] in
        Hashtbl.replace vm.vm_states state_sym.Symbol.id (ref v)
      end)
    m.Anf_ir.states;
  refresh_world vm

let reset_state (vm : t) (sym : Symbol.t) : unit =
  match Hashtbl.find_opt vm.vm_state_inits sym.Symbol.id with
  | None ->
      invalid_arg ("Vm_eval.reset_state: no state " ^ Symbol.qualified sym)
  | Some init_chunk ->
      let v = exec_chunk vm init_chunk [||] [||] in
      (state_slot vm sym) := v

(* Entry points run in the caller's current fiber/epoch.  A live kernel runs
   each fiber step under [Sym_cell.run_step] to capture/restart suspensions
   (or [Sym_cell.run_default] to surface them as typed exceptions). *)
let eval_fun (vm : t) (sym : Symbol.t) (args : Obj.t array) : Obj.t =
  match Sym_cell.Registry.find vm.vm_registry sym with
  | None -> failwith ("Vm_eval.eval_fun: unknown definition " ^ Symbol.qualified sym)
  | Some cell ->
      let ver = Atomic.get cell.Sym_cell.version in
      run_plan vm (plan_global vm sym ver.abi_hash args)

let eval_expr ?sym (vm : t) (e : Anf_ir.anf_expr) : Obj.t =
  let sym =
    match sym with
    | Some s -> s
    | None ->
        Symbol.fresh ~module_path:[] ~ns:Symbol.Ns_local "eval_expr"
  in
  let abi = Digest.string (Symbol.qualified sym) in
  let ch =
    Bytecode.compile_expr_chunk ~is_unboxed_single:(unboxed_lookup vm) ~sym
      ~abi_hash:abi e
  in
  exec_chunk vm ch [||] [||]

(* ------------------------------------------------------------------ *)
(* Construction                                                        *)
(* ------------------------------------------------------------------ *)

let create_vm ?(registry = Sym_cell.Registry.create ()) () : t =
  let rec vm =
    {
      vm_registry = registry;
      vm_chunks = Hashtbl.create 64;
      vm_layouts = [];
      vm_states = Hashtbl.create 16;
      vm_state_inits = Hashtbl.create 16;
      vm_ffi_env =
        {
          Ffi_bridge.call = (fun f args -> call_value vm f args);
          state_get = (fun sym -> get_state vm sym);
          state_set = (fun sym v -> set_state vm sym v);
          current_span;
          current_stack;
        };
    }
  in
  vm

