# Mafuyu

A statically typed functional programming language hosted on **OCaml 5**, designed for compilers, rule engines, reliable services, and live-updatable systems.

## Highlights

- **Bidirectional Type System & Dual-Engine Row Polymorphism**
  - Hindley–Milner inference with predicative Rank-N types, GADTs, polymorphic recursion, and monomorphic inductive kinds (`kind Nat = Zero | Succ Nat`).
  - Scoped-label row records (`Rec r`) and polymorphic variants (`Variant r`) with explicit variant peel (`` -`Tag ``) and inject (`` +`Tag ``).
  - Exhaustiveness and redundancy checking (LYG) with single-evaluation total views (`view`) and ordered partial views (`view?`).
- **100% Globally Coherent Contracts & Zero-Cost Newtypes**
  - Globally coherent `trait` / `impl` with functional dependencies, quantified constraints, and a confluent four-stage solver.
  - Lock-free `once_cell` dictionary construction (`O(1)`, multi-Domain safe) and `RowFields`-based derivation for records and variants.
  - Four-point Variance × two-point Role inference, terminating `Coercible` (`Core.coerce`), and Generalized Newtype Deriving (`newtype ... deriving (...)`).
- **Injective Reflection, Persistent `Any`, and Open Multiple Dispatch**
  - Four-node injective `TypeRep` / `TypeId` (`type τ`) with exhaustive matching on closed user kinds.
  - Persistable heterogeneous containers (`Any { Show, Eq | r }`) backed by Gaster–Jones protocol rows (`Traits`).
  - Extensible multiple dispatch (`open` / `extend` / `override`) with Robinson MGU intersection closure, per-node LYG exhaustiveness, and two-level runtime caching.
- **Dual-Layer OCaml 5 Runtime & Safepoint Hot Reload**
  - **Layer 1**: Defunctionalized trampoline interpreter with constant-stack direct and mutual tail-call elimination.
  - **Layer 2**: Zero-`Obj.magic` OCaml native codegen (`ocamlopt -shared` + `Dynlink.loadfile_private`) with source-version CAS protection.
  - **Hot Reload**: Task-local `World` snapshots, stateless dictionary method stubs, and atomic safepoint state migration with lazy `uid` memoization.

## Quick Start

Requires Nix (with flakes) or an OCaml 5 + Dune 3.20 environment.

```bash
# Enter dev shell (or use direnv)
nix develop

# Build and run all tests
dune build
dune runtest

# Type-check and run an example (Layer 1 interpreter)
dune exec mafuyu -- check examples/01_typed_expr_gadt.mf
dune exec mafuyu -- run examples/01_typed_expr_gadt.mf

# Run via Layer 2 native backend (ocamlopt -shared)
dune exec mafuyu -- run --native examples/01_typed_expr_gadt.mf

# Run multi-module open dispatch example
dune exec mafuyu -- run \
  examples/06_open_dispatch_game/entities.mf \
  examples/06_open_dispatch_game/physics.mf \
  examples/06_open_dispatch_game/plugin_comet.mf \
  examples/06_open_dispatch_game/main.mf

# Start interactive REPL
dune exec mafuyu -- repl
```

## Repository Layout

```text
.
├── compiler/
│   ├── lib/         # Syntax, type checker, solver, decision IR, ANF, runtime, native backend, REPL
│   ├── bin/         # `mafuyu` CLI (parse, fmt, desugar, check, run [--native], repl)
│   └── test/        # Subsystem test suites
├── stdlib/          # Core standard library (`core.mf`)
├── examples/        # Runnable examples verified on both Layer 1 and Layer 2
├── editors/vscode/  # TextMate syntax highlighting for VS Code / Cursor / Antigravity
├── dune-project
├── dune-workspace
└── flake.nix
```

## Editor Support

See [editors/vscode/README.md](editors/vscode/README.md) for `.mf` syntax highlighting installation.

## License

Licensed under the [MIT License](LICENSE).
