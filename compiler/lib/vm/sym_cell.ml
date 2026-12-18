(* Layer 4 §1.1: contract-versioned definition cells, plus the suspension
   protocol used between the live bytecode VM and [Restart_mgr].

   A [sym_cell] carries one atomically-read [def_version] snapshot, so a
   caller never observes a mismatched (abi_hash, code) pair across Domains.
   A [registry] keeps an immutable index snapshot for [world_snapshot]
   capture; [Registry.fold] is a single atomic read of that snapshot. *)

type frame_info = {
  fi_sym : Symbol.t;
  fi_pc : int;
  fi_span : Span.t;
}

let format_span (s : Span.t) : string =
  let col (p : Lexing.position) = p.pos_cnum - p.pos_bol + 1 in
  Printf.sprintf "%s:%d:%d-%d:%d" s.start_pos.pos_fname s.start_pos.pos_lnum
    (col s.start_pos) s.end_pos.pos_lnum (col s.end_pos)

type def_status = Def_valid | Def_stale of Diagnostic.t

type def_version = {
  abi_hash : Digest.t;
  sig_hash : Digest.t;
  definitional_hash : Digest.t;
  is_total : bool;
  status : def_status;
  code : Bytecode.vm_callable;
}

type trace_event =
  | Trace_call of Obj.t array
  | Trace_tail_call of Obj.t array
  | Trace_return of { result : Obj.t; duration_ms : float }
  | Trace_raise of { exn : exn; duration_ms : float }

type trace_cfg = { on_event : Symbol.t -> trace_event -> unit }

type sym_cell = {
  sym : Symbol.t;
  version : def_version Atomic.t;
  trace_hook : trace_cfg option Atomic.t;
}

type def_meta = {
  meta_sig_hash : Digest.t;
  meta_definitional_hash : Digest.t;
  meta_is_total : bool;
}

let meta_of_abi (abi : Digest.t) : def_meta =
  {
    meta_sig_hash = abi;
    meta_definitional_hash = abi;
    meta_is_total = false;
  }

(* ------------------------------------------------------------------ *)
(* Suspensions                                                         *)
(* ------------------------------------------------------------------ *)

type stale_def = {
  sd_sym : Symbol.t;
  sd_expected_abi_hash : Digest.t;
  sd_actual_abi_hash : Digest.t option;
  sd_status : def_status;
  sd_stack : frame_info list;
}

type stale_frame_call = {
  sf_sym : Symbol.t;
  sf_expected_abi_hash : Digest.t;
  sf_actual_abi_hash : Digest.t;
  sf_stack : frame_info list;
}

type todo_reached = {
  tr_msg : string;
  tr_span : string;
  tr_stack : frame_info list;
}

type suspension =
  | StaleDef of stale_def
  | StaleFrameCall of stale_frame_call
  | TodoReached of todo_reached

exception Stale_def of stale_def
exception Stale_frame_call of stale_frame_call
exception Todo_reached of todo_reached

let exn_of_suspension = function
  | StaleDef d -> Stale_def d
  | StaleFrameCall c -> Stale_frame_call c
  | TodoReached t -> Todo_reached t

let suspension_of_exn = function
  | Stale_def d -> Some (StaleDef d)
  | Stale_frame_call c -> Some (StaleFrameCall c)
  | Todo_reached t -> Some (TodoReached t)
  | _ -> None

type _ Effect.t += Suspend : suspension -> Obj.t Effect.t

let suspend (s : suspension) : 'a = Obj.obj (Effect.perform (Suspend s))

type 'a suspension_step =
  | Step_return of 'a
  | Step_exn of exn * Printexc.raw_backtrace
  | Step_suspend of
      ((Obj.t, 'a suspension_step) Effect.Deep.continuation * suspension)

(* Layer 4 installs this around a fiber step to obtain a resumable handle on
   the suspension ([Effect.Deep.continue k v] for [SupplyValue] or
   [Effect.Deep.discontinue k exn] for [AbortTask]). *)
let run_step (f : unit -> 'a) : 'a suspension_step =
  let handler : ('a, 'a suspension_step) Effect.Deep.handler =
    {
      retc = (fun v -> Step_return v);
      exnc = (fun exn -> Step_exn (exn, Printexc.get_raw_backtrace ()));
      effc =
        (fun (type a) (eff : a Effect.t) ->
          match eff with
          | Suspend s ->
              Some
                (fun (k : (a, 'a suspension_step) Effect.Deep.continuation) ->
                  Step_suspend (k, s))
          | _ -> None);
    }
  in
  Effect.Deep.match_with f () handler

let rec unwind_step (step : 'a suspension_step) : 'a =
  match step with
  | Step_return v -> v
  | Step_exn (exn, bt) -> Printexc.raise_with_backtrace exn bt
  | Step_suspend (k, s) ->
      unwind_step (Effect.Deep.discontinue k (exn_of_suspension s))

(* Default driver for callers without a [Restart_mgr]: discontinue the
   captured computation so [Fun.protect] cleanups run, then surface the
   suspension as one of the typed exceptions above. *)
let run_default (f : unit -> 'a) : 'a = unwind_step (run_step f)

(* ------------------------------------------------------------------ *)
(* Registry                                                            *)
(* ------------------------------------------------------------------ *)

module IdMap = Map.Make (Int)

(* Immutable index snapshot: [find]/[fold] are one [Atomic.get] each, so a
   [world_snapshot] capture never interleaves with an update. *)
module Registry = struct
  type t = {
    mutable cells : sym_cell IdMap.t;
    snapshot : sym_cell IdMap.t Atomic.t;
    mu : Stdlib.Mutex.t;
  }

  let create () : t =
    {
      cells = IdMap.empty;
      snapshot = Atomic.make IdMap.empty;
      mu = Stdlib.Mutex.create ();
    }

  let unbound_diagnostic (sym : Symbol.t) : Diagnostic.t =
    {
      Diagnostic.stage = Core_lint;
      span = Span.dummy;
      message = "unbound definition " ^ Symbol.qualified sym;
    }

  let create_cell (sym : Symbol.t) : sym_cell =
    let diag = unbound_diagnostic sym in
    let abi = Digest.string ("unbound:" ^ Symbol.qualified sym) in
    {
      sym;
      version =
        Atomic.make
          {
            abi_hash = abi;
            sig_hash = abi;
            definitional_hash = abi;
            is_total = false;
            status = Def_stale diag;
            code = Bytecode.Vm_stale diag;
          };
      trace_hook = Atomic.make None;
    }

  let rebuild (t : t) : unit = Atomic.set t.snapshot t.cells

  let find_id (t : t) (id : int) : sym_cell option =
    IdMap.find_opt id (Atomic.get t.snapshot)

  let find (t : t) (sym : Symbol.t) : sym_cell option =
    find_id t sym.Symbol.id

  let fold (t : t) ~init ~f =
    IdMap.fold (fun _ cell acc -> f cell acc) (Atomic.get t.snapshot) init

  let ensure (t : t) (sym : Symbol.t) : sym_cell =
    match find t sym with
    | Some cell -> cell
    | None ->
        Stdlib.Mutex.lock t.mu;
        Fun.protect
          ~finally:(fun () -> Stdlib.Mutex.unlock t.mu)
          (fun () ->
            match IdMap.find_opt sym.Symbol.id t.cells with
            | Some cell -> cell
            | None ->
                let cell = create_cell sym in
                t.cells <- IdMap.add sym.Symbol.id cell t.cells;
                rebuild t;
                cell)

  let publish (t : t) (cell : sym_cell) (version : def_version) : unit =
    Atomic.set cell.version version;
    Stdlib.Mutex.lock t.mu;
    Fun.protect
      ~finally:(fun () -> Stdlib.Mutex.unlock t.mu)
      (fun () ->
        t.cells <- IdMap.add cell.sym.Symbol.id cell t.cells;
        rebuild t)
end

(* Process-wide registry used by the live kernel. *)
let vm_registry : Registry.t = Registry.create ()

