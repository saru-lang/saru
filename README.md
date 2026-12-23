# attest

A programming language for code written by agents. A person approves a specification, an agent writes the implementation and the hints its proof needs, and the compiler builds an executable only when it has proved that the two agree on every input.

`attest` is a working name. The project is an experiment and is not fit for production use.

## How it works

A package is a directory with two kinds of file.

- `.spec` files hold the specification, in a small language close to Python. It has unbounded integers, no side effects, and only functions that are proved to end. A spec computes the answer with `return`, or judges one with `check` when several answers are right. Reading a list out of range gives 0.
- `.impl` files hold the implementation, in a small language close to Rust, with `i64`, `bool`, `&[i64]` and `&mut [i64]`. Loop invariants and `proof fn` lemmas guide the prover and produce no machine code.

The compiler turns both into one core language and derives what must hold: the result meets the spec, indexes are in range, arithmetic fits in `i64`, and loops and recursion end. An automatic prover searches for each proof, and a separate kernel checks every one. When a proof fails, the compiler also searches for an input that shows the code is wrong.

It uses no external solver, assembler, compiler backend or linker.

## Use

Building the compiler needs Go. The programs it produces run on macOS on ARM64.

```sh
go build -o bin/attest ./cmd/attest
bin/attest check examples/basics
bin/attest build -o bin/sort examples/basics sort
bin/sort 3 1 2
```

`check --json` prints the result for an agent, with the goal, the known facts and the counterexample of each failure. `approve` records the current specs in `spec.lock`, and from then on `check` and `build` refuse a package whose specs differ from it. Anyone who can write the file can approve, so its changes need review.

A program exits with 2 when its arguments cannot be read and 3 when they break the precondition of its spec.

## What is trusted

A proof is worth as much as the parts below, because nothing checks them except tests.

- The approved spec. A spec that asks for too little, or whose `require` no input meets, is still provable.
- `pkg/kernel`, which checks proofs.
- `pkg/frontend` and `pkg/verify`, which turn source into the claims that are proved.
- `pkg/arm64` and `pkg/macho`, which write the executable, including the code that reads arguments and prints results.
- The Go toolchain, the operating system and the processor.

The prover in `pkg/prover` and the proofs cached in `.attest/` are not trusted. The proofs do not cover stack overflow.

## Development

```sh
go vet ./... && go test ./...
```
