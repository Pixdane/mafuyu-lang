(* Scope s e runtime resource manager: LIFO cleanup chain, cancellation
   shield, and affine detached continuation adoption. *)

type cleanup_kind = Always | On_abort

type cleanup_item = {
  kind : cleanup_kind;
  world : Fiber_ctx.world_snapshot;
  fn : unit -> unit;
}

type scope = {
  mutable active : bool;
  scope_evv : Fiber_ctx.ev_entry list;
  mutable cleanups : cleanup_item list;
}

let create () : scope =
  let ctx = Fiber_ctx.current () in
  { active = true; scope_evv = ctx.evv; cleanups = [] }

let require_active sc op =
  if not sc.active then invalid_arg (op ^ ": scope is not active")

let register sc kind fn =
  let world = Atomic.get Kernel_state.current_world in
  sc.cleanups <- { kind; world; fn } :: sc.cleanups

let on_exit (sc : scope) (fn : unit -> unit) : unit =
  require_active sc "Scope.on_exit";
  register sc Always fn

let on_abort (sc : scope) (fn : unit -> unit) : unit =
  require_active sc "Scope.on_abort";
  register sc On_abort fn

let uncancelable (f : unit -> 'a) : 'a =
  let ctx = Fiber_ctx.current () in
  let previous = ctx.uncancelable in
  ctx.uncancelable <- previous + 1;
  Fun.protect ~finally:(fun () -> ctx.uncancelable <- previous) f

let run (body : scope -> 'a) : 'a =
  let ctx = Fiber_ctx.current () in
  let outer_evv = ctx.evv in
  let outer_world = ctx.unwinding_world in
  let sc : scope = { active = true; scope_evv = outer_evv; cleanups = [] } in
  let outcome, primary_bt =
    try (Ok (body sc), None) with exn ->
      let bt = Printexc.get_raw_backtrace () in
      (Error exn, Some bt)
  in
  sc.active <- false;
  let faults : (exn * Printexc.raw_backtrace) list ref = ref [] in
  let previous_uncancelable = ctx.uncancelable in
  ctx.uncancelable <- previous_uncancelable + 1;
  Fun.protect
    ~finally:(fun () ->
      ctx.uncancelable <- previous_uncancelable;
      ctx.evv <- outer_evv;
      ctx.unwinding_world <- outer_world)
    (fun () ->
      List.iter
        (fun (item : cleanup_item) ->
          let skip =
            match (outcome, item.kind) with
            | Ok _, On_abort -> true
            | _ -> false
          in
          if not skip then begin
            let previous = ctx.evv in
            let previous_world = ctx.unwinding_world in
            ctx.evv <- sc.scope_evv;
            ctx.unwinding_world <- Some item.world;
            Fun.protect
              ~finally:(fun () ->
                ctx.evv <- previous;
                ctx.unwinding_world <- previous_world)
              (fun () ->
                try item.fn () with exn ->
                  let bt = Printexc.get_raw_backtrace () in
                  faults := (exn, bt) :: !faults)
          end)
        sc.cleanups);
  let faults = List.rev !faults in
  match outcome with
  | Error exn ->
      List.iter (fun (fault, _) -> Kernel_state.log_cleanup_fault fault) faults;
      (match primary_bt with
       | Some bt -> Printexc.raise_with_backtrace exn bt
       | None -> raise exn)
  | Ok value -> (
      match faults with
      | (exn, bt) :: _ -> Printexc.raise_with_backtrace exn bt
      | [] -> value)

let adopt (sc : scope) (raw : Evv.raw_cont) : Evv.continuation =
  raw.adopted <- true;
  let cont = { Evv.raw = raw } in
  on_exit sc (fun () ->
      if Atomic.compare_and_set raw.consumed false true then
        Evv.cancel_raw_k raw.evv_slice raw.k Kernel_state.Eff_aborted_unwind);
  cont

let try_resume_cps (none_branch : 'r) (some_branch : Obj.t -> 'r)
    (cont : Evv.continuation) (v : Obj.t) : 'r =
  let raw = cont.Evv.raw in
  let ctx = Fiber_ctx.current () in
  if raw.fork_depth <> ctx.fork_depth then
    raise
      (Evv.Cross_fork_ctl
         {
           prompt_id = raw.prompt_id;
           prompt_fork_depth = raw.fork_depth;
           fiber_fork_depth = ctx.fork_depth;
         });
  if Atomic.compare_and_set raw.consumed false true then
    if raw.birth_epoch <> Atomic.get Kernel_state.schema_epoch then (
      Evv.cancel_raw_k raw.evv_slice raw.k Kernel_state.Eff_stale_epoch_unwind;
      none_branch)
    else
      let result =
        Evv.with_evv raw.evv_slice (fun () -> Effect.Deep.continue raw.k v)
      in
      some_branch result
  else none_branch

let try_resume (cont : Evv.continuation) (v : Obj.t) : Obj.t option =
  try_resume_cps None (fun result -> Some result) cont v

module Continuation = struct
  type t = Evv.continuation

  let try_resume_cps = try_resume_cps

  let try_resume = try_resume
end

let is_active (sc : scope) = sc.active

let scope_evv (sc : scope) = sc.scope_evv

let cleanups (sc : scope) = sc.cleanups
