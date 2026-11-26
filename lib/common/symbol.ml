(** Interned UTF-8 symbols.

    Interning makes name comparison a small integer comparison while preserving the
    original byte sequence for diagnostics and printing. *)

type t = { id : int; name : (string[@equal fun _ _ -> true]) } [@@deriving show, eq]

let table : (string, t) Hashtbl.t = Hashtbl.create 256
let next_id = ref 0

let intern name =
  match Hashtbl.find_opt table name with
  | Some symbol -> symbol
  | None ->
      let symbol = { id = !next_id; name } in
      incr next_id;
      Hashtbl.add table name symbol;
      symbol

let text t = t.name
let to_string t = t.name
let of_string = intern
let id t = t.id

(** Total order by interned identifier; stable for one process. *)
let compare a b = Int.compare a.id b.id
