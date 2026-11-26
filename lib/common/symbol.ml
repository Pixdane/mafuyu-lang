(** Interned UTF-8 symbols.

    Interning makes name comparison a small integer comparison while preserving the
    original byte sequence for diagnostics and printing. *)

type t = { id : int; name : (string[@equal fun _ _ -> true]) } [@@deriving show, eq]

let table : (string, t) Hashtbl.t = Hashtbl.create 256
let names = ref (Array.make 256 "")
let next_id = ref 0

let intern name =
  match Hashtbl.find_opt table name with
  | Some symbol -> symbol
  | None ->
      let symbol = { id = !next_id; name } in
      incr next_id;
      Hashtbl.add table name symbol;
      let count = Array.length !names in
      if symbol.id = count then begin
        let expanded = Array.make (count * 2) "" in
        Array.blit !names 0 expanded 0 count;
        names := expanded
      end;
      !names.(symbol.id) <- name;
      symbol

let text t = t.name
let to_string t = t.name
let of_string = intern
let id t = t.id

(** Reverse lookup used by runtime value rendering. The placeholder keeps the function
    total for synthetic identifiers (for example dense constructor tags). *)
let name_of_id id =
  if 0 <= id && id < !next_id then !names.(id) else Printf.sprintf "<symbol:%d>" id

(** Total order by interned identifier; stable for one process. *)
let compare a b = Int.compare a.id b.id
