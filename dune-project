(lang dune 3.20)
(using menhir 3.0)
(name mafuyu-lang)
(license MIT)

(generate_opam_files true)

(package
 (name mafuyu-lang)
 (depends
  (ocaml (>= 5.0))
  dune
  containers
  (sedlex (>= 3.8.1))
  menhir
  menhirLib
  zarith
  ppx_deriving
  pprint
  grace
  cmdliner
  linenoise
  (alcotest :with-test)
  (qcheck :with-test)
  (qcheck-alcotest :with-test)))
