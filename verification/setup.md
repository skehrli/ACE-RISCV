# ACE Verification Setup

We aim to verify parts of the ACE Security Monitor using the [RefinedRust toolchain](https://gitlab.mpi-sws.org/lgaeher/refinedrust-dev) and the [Coq proof assistant](https://coq.inria.fr/).
This file documents the basic verification setup.


## Architecture


## Installation
For using the RefinedRust toolchain and checking the verified parts of the code, you need to install both the Coq proof assistant and RefinedRust Coq libraries as well as the RefinedRust frontend.

First of all, open a terminal and navigate to the directory containing this file.
Make sure that there is a subdirectory called `refinedrust` that is up-to-date.

### Rocq dependencies and local RefinedRust libraries

Opam provides Rocq and external dependencies such as Iris and stdpp. Dune builds
RefinedRust, Radium, Lithium, and the RefinedRust standard-library specifications
directly from `verification/refinedrust`, in the same workspace as ACE.
You are going to need [opam](https://opam.ocaml.org/) installed.
If you have not installed opam yet, refer to the instructions at https://opam.ocaml.org/doc/Install.html.
After the first installation, run `opam init`.

The development switch used here is named `refinedrust` (Rocq 9.2). If setting
up a new machine, create it first:

```sh
opam switch create refinedrust --packages=ocaml-variants.4.14.2+options,ocaml-option-flambda
```

From `verification`, install the external dependencies and initialize the local
Dune project:

```sh
OPAMSWITCH=refinedrust REFINEDRUST_ROOT="$PWD/refinedrust" ./refinedrust/scripts/setup-coq.sh
make -C refinedrust setup-dune
```

Keep `refinedrust` included in `verification/dune`. Use explicit Dune targets
without `--only-packages ace`, which would exclude the local RefinedRust packages.
For example:

```sh
opam exec --switch=refinedrust -- dune build theories/heap_allocator/range.vo
opam exec --switch=refinedrust -- dune build rust_proofs/ace/proofs/proof_core_heap_allocator_segregated_allocator_SizeClassHeap_block_at.vo
```

#### Updating RefinedRust's Rocq libraries

After editing a typing rule or updating the checkout, run the desired Dune target
again. Dune recompiles its affected dependencies incrementally in
`verification/_build`; no opam reinstall of `refinedrust` or `refinedrust-stdlib`
is needed. The first local build populates this cache. Typing-rule-only changes
do not require rebuilding the Rust frontend or regenerating the Rust translation.

### Installing the RefinedRust frontend

In the next step, we setup the RefinedRust frontend used for translating Rust code into Coq.
For that, you are going to need a working installation of Rust and [rustup](https://rustup.rs/).
If you do not have rustup installed yet, follow the instructions at https://rustup.rs/.  If you already have rustup installed, but it is old, you may want/need to run `rustup update`

Now, run the following commands in the shell opened previously:
```
REFINEDRUST_ROOT=$PWD/refinedrust ./refinedrust/scripts/setup-rust.sh
pushd $PWD/refinedrust/rr_frontend && rustup target add riscv64gc-unknown-none-elf && popd
REFINEDRUST_ROOT=$PWD/refinedrust ./refinedrust/scripts/install-frontend.sh
```

This will install binaries `refinedrust-rustc` and `cargo-refinedrust` in your cargo path.
This allows us to run `cargo refinedrust` in Rust projects.

#### Updating RefinedRust's frontend
To update for a new version of RefinedRust, update your checkout and then re-run the last command above from the verification subfolder of this repository:
```
REFINEDRUST_ROOT=$PWD/refinedrust ./refinedrust/scripts/install-frontend.sh
```

### Interactive proofs
Use Dune-generated `_RocqProject` files for interactive checking, including Ben's
Rocq MCP server:

```sh
opam exec --switch=refinedrust -- dune build rust_proofs/ace/proofs/_RocqProject rust_proofs/pointers_utility/proofs/_RocqProject
```

The RefinedRust and `rrstd` load paths should point to this checkout and its
`_build/default/refinedrust` directories. External dependencies still come from
the opam switch. Restart cached interactive sessions after changing library
resolution or rebuilding dependencies.

## Verifying the code

Now, we are ready to run the verification.
To that end, run (from the root of the repository)
```
make verify
```
