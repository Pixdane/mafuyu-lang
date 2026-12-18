(* Global live-kernel epoch state and runtime unwind sentinels. *)

type world_snapshot = (int * Digest.t * (Obj.t -> Obj.t)) list

let schema_epoch : int Atomic.t = Atomic.make 0

let current_world : world_snapshot Atomic.t = Atomic.make []

(* Hook invoked by Scope.run when a cleanup raises while the primary outcome
   is already a failure (or is a secondary cleanup failure). *)
let cleanup_fault_log : (exn -> unit) ref = ref (fun _ -> ())

let log_cleanup_fault exn = !cleanup_fault_log exn

exception Eff_stale_epoch_unwind

exception Eff_aborted_unwind

exception Eff_todo_reached of { msg : string; span : string }

let current_epoch () = Atomic.get schema_epoch

let set_epoch epoch = Atomic.set schema_epoch epoch

let bump_epoch () = Atomic.fetch_and_add schema_epoch 1 + 1
