(* Per-Domain current fiber context and lexical effect handler entries. *)

type handler_repr =
  | Tail_ops of (Obj.t array -> Obj.t) array
  | Abort_prompt of int
  | Deep_prompt of { prompt_id : int; fork_depth : int }

and ev_entry = {
  eff_sym : int;
  handler : handler_repr;
  parent_evv : ev_entry list;
}

type world_snapshot = Kernel_state.world_snapshot

type fiber_ctx = {
  birth_epoch : int;
  fork_depth : int;
  mutable uncancelable : int;
  mutable cancel_hook : (unit -> unit) option;
  mutable unwinding_world : world_snapshot option;
  mutable evv : ev_entry list;
}

let make ?(birth_epoch = Atomic.get Kernel_state.schema_epoch) ?(fork_depth = 0)
    ?(evv = []) () =
  {
    birth_epoch;
    fork_depth;
    uncancelable = 0;
    cancel_hook = None;
    unwinding_world = None;
    evv;
  }

let create = make

let current_fiber_key : fiber_ctx ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref (make ()))

let current_fiber () : fiber_ctx ref = Domain.DLS.get current_fiber_key

let current () : fiber_ctx = !(current_fiber ())

let get_current = current

let set_current (ctx : fiber_ctx) : unit = current_fiber () := ctx

let with_current (ctx : fiber_ctx) (f : unit -> 'a) : 'a =
  let cell = current_fiber () in
  let previous = !cell in
  cell := ctx;
  Fun.protect ~finally:(fun () -> cell := previous) f

let is_uncancelable () = (current ()).uncancelable > 0

let set_cancel_hook (hook : (unit -> unit) option) : unit =
  (current ()).cancel_hook <- hook

let clear_cancel_hook () : unit = (current ()).cancel_hook <- None

let run_cancel_hook () : unit =
  let ctx = current () in
  match ctx.cancel_hook with
  | None -> ()
  | Some hook ->
      ctx.cancel_hook <- None;
      hook ()

let fresh_prompt_key : int Atomic.t = Atomic.make 0

let fresh_prompt_id () : int = Atomic.fetch_and_add fresh_prompt_key 1
