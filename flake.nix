{
  description = "mafuyu-lang";

  inputs = {
    nixpkgs.url = "github:nix-ocaml/nix-overlays";
  };

  outputs =
    { self, nixpkgs }:
    let
      systems = [
        "aarch64-darwin"
        "x86_64-darwin"
        "aarch64-linux"
        "x86_64-linux"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in
    {
      devShells = forAllSystems (
        pkgs:
        let
          ocamlPackages = pkgs.ocamlPackages.overrideScope (
            _: osuper: {
              lwt = osuper.lwt.overrideAttrs (_: {
                version = "6.1.2";
                src = pkgs.fetchurl {
                  url = "https://github.com/ocsigen/lwt/archive/refs/tags/6.1.2.tar.gz";
                  hash = "sha256-jRcVb0pd6UVgp/nt1ES+5Y9+tEcnCyotPkSD2BnGsKs=";
                };
              });
            }
          );
        in
        {
          default = pkgs.mkShell {
            packages = with ocamlPackages; [
              ocaml
              dune_3
              findlib
              ocaml-lsp
              ocamlformat
              utop
              menhir
              menhirLib
              sedlex
              zarith
              alcotest
              containers
              ppx_deriving
              qcheck
              qcheck-alcotest
              pprint
              cmdliner
              grace
              linenoise
            ];
          };
        }
      );
    };
}
