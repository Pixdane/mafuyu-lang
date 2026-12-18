(* Lexical effect-vector (evv) operations and four-tier handle runtime. *)

open Fiber_ctx
open Kernel_state

exception Unhandled_effect of int

exception Cross_fork_ctl of {
  prompt_id : int;
  prompt_fork_depth : int;
  fiber_fork_depth : int;
}

exception Eff_abort of int * int * Obj.t array

type deep_op = {
  op_prompt_id : int;
  op_eff_sym : int;
  op_idx : int;
  op_args : Obj.t array;
}

type _ Effect.t += Deep_perform : deep_op -> Obj.t Effect.t

type raw_cont = {
  prompt_id : int;
  fork_depth : int;
  birth_epoch : int;
  eff_sym : int;
  op_idx : int;
  evv_slice : ev_entry list;
  k : (Obj.t, Obj.t) Effect.Deep.continuation;
  consumed : bool Atomic.t;
  mutable adopted : bool;
}

type continuation = { raw : raw_cont }

let () = Printexc.record_backtrace true

let rec lookup_in (evv : ev_entry list) (eff_sym : int) : ev_entry option =
  match evv with
  | [] -> None
  | entry :: rest ->
      if entry.eff_sym = eff_sym then Some entry else lookup_in rest eff_sym

let lookup (eff_sym : int) : ev_entry option =
  lookup_in (Fiber_ctx.current ()).evv eff_sym

let lookup_exn (eff_sym : int) : ev_entry =
  match lookup eff_sym with
  | Some entry -> entry
  | None -> raise (Unhandled_effect eff_sym)

let rec strip_nth (skip : int) (eff_sym : int) (acc : ev_entry list)
    (evv : ev_entry list) : ev_entry list option =
  match evv with
  | [] -> None
  | (entry : ev_entry) :: rest ->
      if entry.eff_sym = eff_sym then
        if skip = 0 then Some (List.rev_append acc rest)
        else strip_nth (skip - 1) eff_sym (entry :: acc) rest
      else strip_nth skip eff_sym (entry :: acc) rest

let mask ~(skip : int) ~(eff_sym : int) (f : unit -> 'a) : 'a =
  if skip < 0 then invalid_arg "Evv.mask: negative skip";
  let ctx = Fiber_ctx.current () in
  let saved = ctx.evv in
  match strip_nth skip eff_sym [] saved with
  | None -> invalid_arg "Evv.mask: no matching effect handler"
  | Some evv ->
      ctx.evv <- evv;
      Fun.protect ~finally:(fun () -> ctx.evv <- saved) f

let with_bundle (entries : ev_entry list) (body : unit -> 'a) : 'a =
  let ctx = Fiber_ctx.current () in
  let outer = ctx.evv in
  let entries = List.map (fun entry -> { entry with parent_evv = outer }) entries in
  ctx.evv <- entries @ outer;
  Fun.protect ~finally:(fun () -> ctx.evv <- outer) body

let with_evv (evv : ev_entry list) (f : unit -> 'a) : 'a =
  let ctx = Fiber_ctx.current () in
  let saved = ctx.evv in
  ctx.evv <- evv;
  Fun.protect ~finally:(fun () -> ctx.evv <- saved) f

let perform_tail_ops (entry : ev_entry) (op_idx : int) (args : Obj.t array) :
    Obj.t =
  match entry.handler with
  | Tail_ops ops ->
      if op_idx < 0 || op_idx >= Array.length ops then
        invalid_arg "Evv.perform_tail_ops: operation index out of range";
      let ctx = Fiber_ctx.current () in
      let saved = ctx.evv in
      ctx.evv <- entry.parent_evv;
      Fun.protect
        ~finally:(fun () -> ctx.evv <- saved)
        (fun () -> ops.(op_idx) args)
  | _ -> invalid_arg "Evv.perform_tail_ops: handler is not Tail_ops"

let abort_backtrace_key : Printexc.raw_backtrace option ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref None)

let last_abort_backtrace () : Printexc.raw_backtrace option =
  !(Domain.DLS.get abort_backtrace_key)

let perform_abort ~prompt_id ~op_idx ~args : 'a =
  raise (Eff_abort (prompt_id, op_idx, args))

let perform_abort_bt ~backtrace ~prompt_id ~op_idx ~args : 'a =
  Printexc.raise_with_backtrace
    (Eff_abort (prompt_id, op_idx, args))
    backtrace

let find_abort_outer prompt_id evv fallback =
  let rec loop = function
    | [] -> fallback
    | entry :: rest ->
        (match entry.handler with
         | Abort_prompt pid when pid = prompt_id -> entry.parent_evv
         | _ -> loop rest)
  in
  loop evv

let with_abort_prompt_bt ~(prompt_id : int)
    ~(on_abort : int -> Obj.t array -> Printexc.raw_backtrace -> 'a)
    (body : unit -> 'a) : 'a =
  try body ()
  with Eff_abort (pid, op_idx, args) when pid = prompt_id ->
    let bt = Printexc.get_raw_backtrace () in
    let slot = Domain.DLS.get abort_backtrace_key in
    slot := Some bt;
    let ctx = Fiber_ctx.current () in
    ctx.evv <- find_abort_outer prompt_id ctx.evv ctx.evv;
    on_abort op_idx args bt

let with_abort_prompt ~(prompt_id : int)
    ~(on_abort : int -> Obj.t array -> 'a) (body : unit -> 'a) : 'a =
  with_abort_prompt_bt ~prompt_id
    ~on_abort:(fun op_idx args _bt -> on_abort op_idx args)
    body

let cancel_raw_k (evv_slice : ev_entry list)
    (k : (Obj.t, Obj.t) Effect.Deep.continuation) (exn : exn) : unit =
  with_evv evv_slice (fun () ->
      try ignore (Effect.Deep.discontinue k exn)
      with
      | Eff_aborted_unwind -> ()
      | Eff_stale_epoch_unwind -> ()
      | raised when raised == exn -> ())

let try_resume_raw (raw : raw_cont) (v : Obj.t) : Obj.t option =
  let ctx = Fiber_ctx.current () in
  if raw.fork_depth <> ctx.fork_depth then
    raise
      (Cross_fork_ctl
         {
           prompt_id = raw.prompt_id;
           prompt_fork_depth = raw.fork_depth;
           fiber_fork_depth = ctx.fork_depth;
         });
  if Atomic.compare_and_set raw.consumed false true then
    if raw.birth_epoch <> Atomic.get Kernel_state.schema_epoch then (
      cancel_raw_k raw.evv_slice raw.k Kernel_state.Eff_stale_epoch_unwind;
      None)
    else
      Some
        (with_evv raw.evv_slice (fun () -> Effect.Deep.continue raw.k v))
  else None

let cancel_raw (raw : raw_cont) ?(exn = Kernel_state.Eff_aborted_unwind) () :
    unit =
  if Atomic.compare_and_set raw.consumed false true then
    cancel_raw_k raw.evv_slice raw.k exn

module Raw_cont = struct
  type t = raw_cont

  let is_consumed (t : t) = Atomic.get t.consumed

  let cancel (t : t) ?(exn = Kernel_state.Eff_aborted_unwind) () =
    cancel_raw t ~exn ()

  let try_resume (t : t) (v : Obj.t) = try_resume_raw t v

  let resume (t : t) (v : Obj.t) =
    match try_resume_raw t v with
    | Some result -> result
    | None -> failwith "Raw_cont.resume: continuation already consumed or stale"
end

module Continuation = struct
  type t = continuation

  let cancel (t : t) ?(exn = Kernel_state.Eff_aborted_unwind) () =
    Raw_cont.cancel t.raw ~exn ()
end

let make_deep_entry ?prompt_id ?parent_evv ~(eff_sym : int) () : ev_entry =
  let ctx = Fiber_ctx.current () in
  let prompt_id =
    match prompt_id with
    | Some pid -> pid
    | None -> Fiber_ctx.fresh_prompt_id ()
  in
  let parent_evv =
    match parent_evv with Some evv -> evv | None -> ctx.evv
  in
  {
    eff_sym;
    handler = Deep_prompt { prompt_id; fork_depth = ctx.fork_depth };
    parent_evv;
  }

let with_deep_prompt ~(entry : ev_entry)
    ~(on_op : int -> Obj.t array -> raw_cont -> Obj.t) ?(auto_cancel = true)
    (body : unit -> Obj.t) : Obj.t =
  match entry.handler with
  | Deep_prompt { prompt_id; fork_depth } ->
      let outer = entry.parent_evv in
      let handler : (Obj.t, Obj.t) Effect.Deep.handler =
        {
          retc = (fun v -> v);
          exnc = (fun exn -> raise exn);
          effc =
            (fun (type a) (todo : a Effect.t) ->
              match todo with
              | Deep_perform op
                when op.op_prompt_id = prompt_id
                     && op.op_eff_sym = entry.eff_sym ->
                  Some
                    (fun (k : (a, Obj.t) Effect.Deep.continuation) ->
                      let ctx = Fiber_ctx.current () in
                      let evv_slice = ctx.evv in
                      let raw : raw_cont =
                        {
                          prompt_id;
                          fork_depth;
                          birth_epoch = ctx.birth_epoch;
                          eff_sym = entry.eff_sym;
                          op_idx = op.op_idx;
                          evv_slice;
                          k = (k : (Obj.t, Obj.t) Effect.Deep.continuation);
                          consumed = Atomic.make false;
                          adopted = false;
                        }
                      in
                      ctx.evv <- outer;
                      Fun.protect
                        ~finally:(fun () ->
                          if
                            auto_cancel
                            && not raw.adopted
                            && Atomic.compare_and_set raw.consumed false true
                          then
                            cancel_raw_k raw.evv_slice raw.k
                              Kernel_state.Eff_aborted_unwind)
                        (fun () -> on_op op.op_idx op.op_args raw))
              | _ -> None);
        }
      in
      Effect.Deep.match_with (fun () -> body ()) () handler
  | _ -> invalid_arg "Evv.with_deep_prompt: entry is not a Deep_prompt"

let perform ~(eff_sym : int) ~(op_idx : int) ~(args : Obj.t array) : Obj.t =
  let ctx = Fiber_ctx.current () in
  match lookup_in ctx.evv eff_sym with
  | None -> raise (Unhandled_effect eff_sym)
  | Some entry -> (
      match entry.handler with
      | Tail_ops _ -> perform_tail_ops entry op_idx args
      | Abort_prompt prompt_id -> perform_abort ~prompt_id ~op_idx ~args
      | Deep_prompt { prompt_id; fork_depth } ->
          if fork_depth <> ctx.fork_depth then
            raise
              (Cross_fork_ctl
                 {
                   prompt_id;
                   prompt_fork_depth = fork_depth;
                   fiber_fork_depth = ctx.fork_depth;
                 });
          Effect.perform
            (Deep_perform
               {
                 op_prompt_id = prompt_id;
                 op_eff_sym = eff_sym;
                 op_idx;
                 op_args = args;
               }))
