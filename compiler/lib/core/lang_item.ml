(* Layer 5 §1.2: closed [Lang_item] hook table.

   `#[lang("...")]` annotations exist so the compiler can reach a library
   definition without hardcoding module or symbol names. *)

type t =
  | Bool_type
  | Nat_type
  | Nat_zero
  | Nat_succ
  | List_type
  | Array_type
  | From_array_lit
  | From_nat
  | Deref
  | Num_neg
  | String_concat
  | Display_to_string
  | Fail_effect
  | Rebuildable_trait
  | Cli_run_main
  | Eq_derive
  | Ord_derive
  | Show_derive
  | Json_derive
  | Cli_input_derive

let to_string = function
  | Bool_type -> "bool_type"
  | Nat_type -> "nat_type"
  | Nat_zero -> "nat_zero"
  | Nat_succ -> "nat_succ"
  | List_type -> "list_type"
  | Array_type -> "array_type"
  | From_array_lit -> "from_array_lit"
  | From_nat -> "from_nat"
  | Deref -> "deref"
  | Num_neg -> "num_neg"
  | String_concat -> "string_concat"
  | Display_to_string -> "display_to_string"
  | Fail_effect -> "fail_effect"
  | Rebuildable_trait -> "rebuildable_trait"
  | Cli_run_main -> "cli_run_main"
  | Eq_derive -> "eq_derive"
  | Ord_derive -> "ord_derive"
  | Show_derive -> "show_derive"
  | Json_derive -> "json_derive"
  | Cli_input_derive -> "cli_input_derive"

let of_string s =
  match s with
  | "bool_type" -> Some Bool_type
  | "nat_type" -> Some Nat_type
  | "nat_zero" -> Some Nat_zero
  | "nat_succ" -> Some Nat_succ
  | "list_type" -> Some List_type
  | "array_type" -> Some Array_type
  | "from_array_lit" -> Some From_array_lit
  | "from_nat" -> Some From_nat
  | "deref" -> Some Deref
  | "num_neg" -> Some Num_neg
  | "string_concat" -> Some String_concat
  | "display_to_string" -> Some Display_to_string
  | "fail_effect" -> Some Fail_effect
  | "rebuildable_trait" -> Some Rebuildable_trait
  | "cli_run_main" -> Some Cli_run_main
  | "eq_derive" -> Some Eq_derive
  | "ord_derive" -> Some Ord_derive
  | "show_derive" -> Some Show_derive
  | "json_derive" -> Some Json_derive
  | "cli_input_derive" -> Some Cli_input_derive
  | _ -> None

let pp formatter t = Format.pp_print_string formatter (to_string t)

module Ordered = struct
  type nonrec t = t
  let compare = Stdlib.compare
end

module Map = Map.Make (Ordered)
module Set = Set.Make (Ordered)
