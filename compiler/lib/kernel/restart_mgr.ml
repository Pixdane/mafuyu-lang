(* Layer 4 §2: active suspended fibers, restart descriptors, and guarded
   resumption.

   A fiber is captured through [Sym_cell.run_step]; a suspension in
   [Sym_cell.suspension_step] yields a resumable [Effect.Deep.continuation].
   The manager assigns a stable [suspension_id], records the birth epoch,
   reason, stack and enabled restart descriptors, and invokes the
   [on_suspended] notification callback.

   Restart enablement:
   - RetryDef: birth_epoch == schema_epoch, reason is StaleDef /
     StaleFrameCall / TodoReached, and the target definition is currently
     Def_valid with matching abi_hash;
   - SupplyValue: birth_epoch == schema_epoch and the suspension's return
     type is closed concrete (or carries a TypeRep);
   - AbortTask: always enabled; discontinues the continuation with
     [Eff_aborted_unwind], running every Scope On_abort / Always cleanup in
     LIFO order. *)

type restart_kind = RetryDef | SupplyValue | AbortTask

let kind_string = function
  | RetryDef -> "RetryDef"
  | SupplyValue -> "SupplyValue"
  | AbortTask -> "AbortTask"

type reason = StaleDef | StaleFrameCall | TodoReached

let reason_string = function
  | StaleDef -> "StaleDef"
  | StaleFrameCall -> "StaleFrameCall"
  | TodoReached -> "TodoReached"

type restart_desc = {
  id : string;
  kind : restart_kind;
  enabled : bool;
  expected_type : string option;
}

type continuation = (Obj.t, Obj.t Sym_cell.suspension_step) Effect.Deep.continuation

type retry_thunk = unit -> Obj.t Sym_cell.suspension_step

type record = {
  r_id : int;
  r_birth_epoch : int;
  r_schema_epoch : int;
  r_reason : reason;
  r_detail : string;
  r_stack : Sym_cell.frame_info list;
  r_target_sym : Symbol.t option;
  r_expected_abi : Digest.t option;
  r_expected_type : string option;
  r_supply_enabled : bool;
  r_cont : continuation;
  r_retry : retry_thunk option;
  r_fiber_ctx : Mafuyu_runtime.Fiber_ctx.fiber_ctx option;
  mutable r_active : bool;
}

type view = {
  suspension_id : int;
  birth_epoch : int;
  schema_epoch : int;
  reason : string;
  detail : string;
  stack : Sym_cell.frame_info list;
  restarts : restart_desc list;
}

type t = {
  records : (int, record) Hashtbl.t;
  mutable on_suspended : view -> unit;
  mutable lookup : Symbol.t -> Sym_cell.def_version option;
}

let default_lookup (sym : Symbol.t) : Sym_cell.def_version option =
  match Sym_cell.Registry.find Sym_cell.vm_registry sym with
  | None -> None
  | Some cell -> Some (Atomic.get cell.Sym_cell.version)

let create ?(on_suspended = fun _ -> ()) ?(lookup = default_lookup) () : t =
  { records = Hashtbl.create 16; on_suspended; lookup }

let set_on_suspended (t : t) (f : view -> unit) = t.on_suspended <- f

let set_lookup (t : t) (f : Symbol.t -> Sym_cell.def_version option) = t.lookup <- f

let status_valid = function Sym_cell.Def_valid -> true | Sym_cell.Def_stale _ -> false

let retry_enabled (t : t) (r : record) : bool =
  let current = Mafuyu_runtime.Kernel_state.current_epoch () in
  if r.r_birth_epoch <> current then false
  else
    match r.r_retry with
    | None -> false
    | Some _ -> (
        match (r.r_reason, r.r_target_sym, r.r_expected_abi) with
        | (StaleDef | StaleFrameCall), Some sym, Some expected -> (
            match t.lookup sym with
            | Some ver ->
                status_valid ver.Sym_cell.status
                && Digest.equal ver.Sym_cell.abi_hash expected
            | None -> false)
        | (StaleDef | StaleFrameCall), _, _ -> false
        | TodoReached, Some sym, expected -> (
            match t.lookup sym with
            | Some ver ->
                status_valid ver.Sym_cell.status
                && (match expected with
                   | None -> true
                   | Some e -> Digest.equal ver.Sym_cell.abi_hash e)
            | None -> false)
        | TodoReached, None, _ -> true)

let supply_enabled (r : record) : bool =
  let current = Mafuyu_runtime.Kernel_state.current_epoch () in
  r.r_birth_epoch = current && r.r_supply_enabled

let descriptors (t : t) (r : record) : restart_desc list =
  [
    {
      id = kind_string RetryDef;
      kind = RetryDef;
      enabled = retry_enabled t r;
      expected_type = r.r_expected_type;
    };
    {
      id = kind_string SupplyValue;
      kind = SupplyValue;
      enabled = supply_enabled r;
      expected_type = r.r_expected_type;
    };
    {
      id = kind_string AbortTask;
      kind = AbortTask;
      enabled = true;
      expected_type = None;
    };
  ]

let view (t : t) (r : record) : view =
  {
    suspension_id = r.r_id;
    birth_epoch = r.r_birth_epoch;
    schema_epoch = Mafuyu_runtime.Kernel_state.current_epoch ();
    reason = reason_string r.r_reason;
    detail = r.r_detail;
    stack = r.r_stack;
    restarts = descriptors t r;
  }

let fresh_id = Atomic.make 0

let capture (t : t) ~(birth_epoch : int)
    ?(schema_epoch = Mafuyu_runtime.Kernel_state.current_epoch ()) ~(reason : reason)
    ~(stack : Sym_cell.frame_info list) ?(detail = "") ?(target_sym : Symbol.t option)
    ?(expected_abi : Digest.t option) ?(expected_type : string option)
    ?(supply_enabled = false) ?(retry : retry_thunk option)
    ?(fiber_ctx : Mafuyu_runtime.Fiber_ctx.fiber_ctx option)
    ~(cont : continuation) () : record =
  let id = Atomic.fetch_and_add fresh_id 1 in
  let record =
    {
      r_id = id;
      r_birth_epoch = birth_epoch;
      r_schema_epoch = schema_epoch;
      r_reason = reason;
      r_detail = detail;
      r_stack = stack;
      r_target_sym = target_sym;
      r_expected_abi = expected_abi;
      r_expected_type = expected_type;
      r_supply_enabled = supply_enabled;
      r_cont = cont;
      r_retry = retry;
      r_fiber_ctx = fiber_ctx;
      r_active = true;
    }
  in
  Hashtbl.replace t.records id record;
  t.on_suspended (view t record);
  record

let reason_of_suspension = function
  | Sym_cell.StaleDef _ -> StaleDef
  | Sym_cell.StaleFrameCall _ -> StaleFrameCall
  | Sym_cell.TodoReached _ -> TodoReached

let stack_of_suspension = function
  | Sym_cell.StaleDef d -> d.Sym_cell.sd_stack
  | Sym_cell.StaleFrameCall c -> c.Sym_cell.sf_stack
  | Sym_cell.TodoReached t -> t.Sym_cell.tr_stack

let target_of_suspension = function
  | Sym_cell.StaleDef d -> Some d.Sym_cell.sd_sym
  | Sym_cell.StaleFrameCall c -> Some c.Sym_cell.sf_sym
  | Sym_cell.TodoReached _ -> None

let expected_abi_of_suspension = function
  | Sym_cell.StaleDef d -> Some d.Sym_cell.sd_expected_abi_hash
  | Sym_cell.StaleFrameCall c -> Some c.Sym_cell.sf_expected_abi_hash
  | Sym_cell.TodoReached _ -> None

let detail_of_suspension = function
  | Sym_cell.StaleDef d ->
      Printf.sprintf "stale definition %s" (Symbol.qualified d.Sym_cell.sd_sym)
  | Sym_cell.StaleFrameCall c ->
      Printf.sprintf "stale frame call to %s" (Symbol.qualified c.Sym_cell.sf_sym)
  | Sym_cell.TodoReached t -> "todo reached: " ^ t.Sym_cell.tr_msg

let capture_step (t : t) ~(birth_epoch : int) ?(schema_epoch = Mafuyu_runtime.Kernel_state.current_epoch ())
    ?detail ?target_sym ?expected_abi ?expected_type ?(supply_enabled = false) ?retry
    ?fiber_ctx (step : Obj.t Sym_cell.suspension_step) : record option =
  match step with
  | Sym_cell.Step_return _ | Sym_cell.Step_exn _ -> None
  | Sym_cell.Step_suspend (cont, suspension) ->
      let reason = reason_of_suspension suspension in
      let stack = stack_of_suspension suspension in
      let target =
        match target_sym with
        | Some _ -> target_sym
        | None -> (
            match target_of_suspension suspension with
            | Some _ as s -> s
            | None -> (
                match stack with
                | fi :: _ -> Some fi.Sym_cell.fi_sym
                | [] -> None))
      in
      let expected_abi =
        match expected_abi with
        | Some _ -> expected_abi
        | None -> expected_abi_of_suspension suspension
      in
      let detail =
        match detail with Some d -> d | None -> detail_of_suspension suspension
      in
      Some
        (capture t ~birth_epoch ~schema_epoch ~reason ~stack ~detail
           ?target_sym:target ?expected_abi:expected_abi ?expected_type
           ~supply_enabled ?retry:retry ?fiber_ctx:fiber_ctx ~cont ())

let find (t : t) (id : int) : record option =
  match Hashtbl.find_opt t.records id with
  | Some r when r.r_active -> Some r
  | _ -> None

let forget (t : t) (id : int) : unit =
  (match Hashtbl.find_opt t.records id with
  | Some r -> r.r_active <- false
  | None -> ());
  Hashtbl.remove t.records id

let active_suspensions (t : t) : record list =
  Hashtbl.fold (fun _ r acc -> if r.r_active then r :: acc else acc) t.records []

type invoke_result =
  | Invoked_done of Obj.t
  | Invoked_aborted
  | Invoked_suspended of Obj.t Sym_cell.suspension_step
  | Invoked_failed of exn * Printexc.raw_backtrace
  | Invoked_rejected of string

let classify_step (step : Obj.t Sym_cell.suspension_step) : invoke_result =
  match step with
  | Sym_cell.Step_return v -> Invoked_done v
  | Sym_cell.Step_exn (exn, _bt)
    when exn == Mafuyu_runtime.Kernel_state.Eff_aborted_unwind ->
      Invoked_aborted
  | Sym_cell.Step_exn (exn, bt) -> Invoked_failed (exn, bt)
  | Sym_cell.Step_suspend _ as st -> Invoked_suspended st

let parse_restart_kind (s : string) : restart_kind option =
  match s with
  | "RetryDef" | "retry_def" | "retry" -> Some RetryDef
  | "SupplyValue" | "supply_value" | "supply" -> Some SupplyValue
  | "AbortTask" | "abort_task" | "abort" -> Some AbortTask
  | _ -> None

let run_continuation (record : record) (f : unit -> Obj.t Sym_cell.suspension_step) =
  let run () =
    try classify_step (f ()) with exn ->
      Invoked_failed (exn, Printexc.get_raw_backtrace ())
  in
  match record.r_fiber_ctx with
  | Some ctx -> Mafuyu_runtime.Fiber_ctx.with_current ctx run
  | None -> run ()

let abandon (record : record) : unit =
  let run () =
    try
      ignore
        (Effect.Deep.discontinue record.r_cont
           Mafuyu_runtime.Kernel_state.Eff_aborted_unwind)
    with _ -> ()
  in
  match record.r_fiber_ctx with
  | Some ctx -> Mafuyu_runtime.Fiber_ctx.with_current ctx run
  | None -> run ()

let invoke (t : t) ~(suspension_id : int) ~(restart_id : string) ?(value : Obj.t option)
    () : invoke_result =
  match find t suspension_id with
  | None -> Invoked_rejected ("unknown suspension " ^ string_of_int suspension_id)
  | Some record -> (
      let descs = descriptors t record in
      let desc =
        List.find_opt
          (fun d -> String.equal d.id restart_id || String.equal (kind_string d.kind) restart_id)
          descs
      in
      match desc with
      | None -> Invoked_rejected ("unknown restart " ^ restart_id)
      | Some desc when not desc.enabled ->
          let current = Mafuyu_runtime.Kernel_state.current_epoch () in
          if record.r_birth_epoch <> current then
            Invoked_rejected
              ("cross-epoch suspension only allows AbortTask (birth_epoch="
              ^ string_of_int record.r_birth_epoch ^ ", schema_epoch="
              ^ string_of_int current ^ ")")
          else Invoked_rejected ("restart " ^ restart_id ^ " is not enabled")
      | Some desc -> (
          match desc.kind with
          | AbortTask ->
              forget t suspension_id;
              run_continuation record (fun () ->
                  Effect.Deep.discontinue record.r_cont
                    Mafuyu_runtime.Kernel_state.Eff_aborted_unwind)
          | SupplyValue -> (
              match value with
              | None -> Invoked_rejected "SupplyValue requires a value"
              | Some v ->
                  forget t suspension_id;
                  run_continuation record (fun () ->
                      Effect.Deep.continue record.r_cont v))
          | RetryDef -> (
              match record.r_retry with
              | None -> Invoked_rejected "RetryDef requires a retry handle"
              | Some retry ->
                  forget t suspension_id;
                  (* Unwind the abandoned stack first so Scope cleanups run;
                     then start the retry attempt. *)
                  abandon record;
                  run_continuation record retry)))
