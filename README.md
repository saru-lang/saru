# attest

A programming language for code written by agents. A person approves a specification, an agent writes the implementation and the hints its proof needs, and the compiler builds an executable only when it has proved that the two agree on every input.

`attest` is a working name. The project is an experiment and is not fit for production use.

## How it works

A package is a directory with two kinds of file.

- `.spec` files hold the specification, in a small language close to Python. It has unbounded integers, no side effects, and only functions that are proved to end. A `spec` computes the answer, or judges one when several answers are right. A `law` states what holds for all inputs, such as "a transfer never changes the total".
- `.impl` files hold the implementation, in a small language close to Rust. Values have one owner and are freed without a garbage collector, and there are no lifetime annotations. Loop invariants and `proof fn` lemmas guide the prover and produce no machine code.

The compiler turns both into one core language and derives what must hold: the result meets the spec, indexes are in range, arithmetic fits in `i64`, and loops and recursion end. An automatic prover searches for each proof, and a separate kernel checks every one. When a proof fails, the compiler also searches for an input that shows the code is wrong.

It uses no external solver, assembler, compiler backend or linker.

[LANGUAGE.md](LANGUAGE.md) describes the language. The standard library in `std/` has `std.text` (numbers, splitting and joining bytes) and `std.map` (a hash table from bytes to integers).

| Example | What is proved |
| --- | --- |
| `basics` | Largest element, counting, and an in-place sort |
| `search` | Binary search |
| `ledger` | Accounts and transfers read from text; transfers keep the total and never overdraw |
| `json` | A JSON reader and compact writer |
| `words` | Word counts on the hash table |
| `rooms` | Room bookings read from text; accepted bookings never overlap |
| `rle` | Run-length coding; decoding an encoding gives back the input |
| `compiler` | Compiling arithmetic for a stack machine keeps its value |

## Use

Building the compiler needs Go. The programs it produces run on macOS on ARM64.

```sh
go build -o bin/attest ./cmd/attest
bin/attest check examples/basics
bin/attest build -o bin/sort examples/basics sort
bin/sort 3 1 2
```

`check --json` prints the result for an agent, with the goal, the known facts and the counterexample of each failure. `approve` records the current specs in `spec.lock`, and from then on `check` and `build` refuse a package whose specs differ from it. Anyone who can write the file can approve, so its changes need review.

A program exits with 2 when its arguments cannot be read, 3 when they break the precondition of its spec, 4 when memory runs out and 5 when the stack does. `build --check-memory` makes a program that also overwrites freed memory and exits with 9 if any is left at the end.

## What is trusted

A proof is worth as much as the parts below, because nothing checks them except tests.

- The approved spec. A spec that asks for too little, or whose `require` no input meets, is still provable.
- `pkg/kernel`, which checks proofs.
- `pkg/frontend` and `pkg/verify`, which turn source into the claims that are proved.
- `pkg/arm64` and `pkg/macho`, which write the executable, including the code that reads arguments and prints results.
- The Go toolchain, the operating system and the processor.

A test evaluates the kernel's rules about numbers and lists on random values, and another runs the built examples against their specs.

The prover in `pkg/prover` and the proofs cached in `.attest/` are not trusted.

## Limits

- There are no generic types, modules share one namespace, and a type holds itself only through a `Vec`.
- Programs read numbers and files and print a result. There is no network, no clock and no concurrency.
- The backend does not optimise, and macOS on ARM64 is the only target.
- Nothing stops an agent from running `approve`, so review `spec.lock` changes.

## Development

```sh
go vet ./... && go test ./...
MUTANTS=1000 go test -timeout 0 -run Mutants ./pkg/toolchain   # slow: every small change to every package
```
