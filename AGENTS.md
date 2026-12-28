# Saru

This repository holds the language Saru: its compiler and prover in Go, and its standard library in Saru under `std/`. Read [the guide](guide/guide.md) before you write Saru, because it looks like Python and means something else.

Before 1.0 names and forms may change without a transition, and no tool rewrites code for it, because one that changes what people wrote gets it wrong sometimes.

## What makes the library right

The spec does. Saru exists so that code needs no tests: whoever reads `spec.sa` knows what the code does, because an implementation that does anything else is not proved. The standard library has to show that this holds, so its behavior is held by promises alone, and nobody adds a test in Go or Saru for it. The Go tests are for the compiler, the prover and the runtime, which no spec covers. Where one of them still checks what the library does, it goes when a promise says the same.

A proof shows only what the spec says. So a mistake in code that is proved is a mistake in its spec, and is repaired there first: the spec changes until the wrong code is refused, and then the code changes until it is proved. The pull request names the promise that refuses the mistake from now on.

A spec is written before the code, from what is wanted and not from what the code happens to do:

- It says when there is a result and when there is none. `result is None or …` alone lets a function give `None` always.
- Where a standard such as an RFC has the rules, each rule is a promise. One that cannot be promised yet is named in a comment.
- A definition that promises rest on gets laws of its own, since nothing else checks it. That ignoring case works the same in both directions is such a law.
- The model of the world outside, such as `effects` and `std::fs::disk`, says what other programs may do between two steps. A promise that needs them to keep still is none.

Saru is written without comments. What one would say belongs in the spec, as a promise or as a name that needs no explanation, because a comment is not proved and goes wrong unnoticed. There are two reasons for a comment in `spec.sa`, and code beside it has none. "What cannot be promised yet" begins one that says what the spec cannot express, so that a promise can take its place, and goes when that is written. "Taken for granted" begins one that says what a call to the system, the processor or a dynamic library does, which no program can prove; only the modules that [docs/trust.md](docs/trust.md) names for that have any. [library_test.go](pkg/style/library_test.go) holds `std` to that: besides these only a license or the name of the program that writes a file stands at its head.

How much time and memory something takes cannot be promised yet. A mistake of that kind is repaired in the code, and [#269](https://github.com/saru-lang/saru/issues/269) lists it.

## Which checks to run

CI is the gate, and a pull request is merged when all of it has passed. On your machine, run what your change can break: `go vet ./...`, the tests of the packages that you changed, those tests of `pkg/toolchain` that have to do with it, by `-run`, and `go run ./cmd/provestd` with the names of the modules. All of `go test ./pkg/toolchain` takes minutes and most of the processors, and CI repeats what matters. A pull request runs the tests of the language, those of the library that name a changed module, and proves the examples and benchmarks that it changes, or all of them if it changes the library or what proves, `main` runs all tests on every system, those on macOS in [a workflow of their own](.github/workflows/macos.yml) that can be run again alone and that a release needs, and the night has `TestMutants`, which changes programs and expects a refusal, and thousands of random programs. [groups_test.go](pkg/toolchain/groups_test.go) says which test is of which group, and a new one belongs to the language until it is put elsewhere. Making the programs of the tests for systems other than the one at hand happens only in CI. After a change to how code is made for a processor, `CI=1` in front of a test makes its programs for all systems.

A test of `pkg/toolchain` begins with `t.Parallel()`, unless it sets the environment or a variable of a package, such as `interp.Budget` and `arm64.Reach`, or fails when something takes too long.

The files of `std` have the layout and the order of `saru fmt`, and a test holds them to it, so run it over a module that you change.

`go run ./cmd/provestd` proves the standard library, which `saru` carries inside and does not prove again for those who use it. [The cache](docs/toolchain.md#the-cache) makes that short: a proof is kept under a digest of the claim and of all that it rests on. Whatever a change affects is proved anew, and everything else is found there and checked by the kernel again.

Leave `SARU_CACHE` unset. With an empty cache, a check takes the processors from everything else on the machine for minutes and shows nothing that the usual cache would hide. A proof is kept for the search that found it, so after a change to `pkg/prover`, `pkg/kernel` or `pkg/verify` each claim is searched again, here as in CI. To measure how long the prover takes, use an empty cache for the single modules that you compare.

## The guide

`saru doc guide` prints the pages of [guide/](guide/guide.md), which agents learn the language from. They have nothing else, so a change to the syntax, the commands or a message that the guide shows changes the guide in the same pull request. CI asks for a line `Guide: WHY` in the description where it does not.

- The first page is read whole each time, so it has only what nearly every program needs. The rest goes to the page for its subject, and what `saru doc` shows of a module is not repeated.
- Tests check every program, every name of the library and every command in it. [guide_test.go](pkg/toolchain/guide_test.go) says how a block names its file and what it lacks.
- What a module of the library is for stands in [std/modules.txt](std/modules.txt) and nowhere else.

## Values that give something back

A type of the standard library can have a `drop`, which runs when its value is given up. When a coroutine runs out of memory in the middle of a `mut` method, the invariants of that value may not hold. If its `drop` reads what an invariant speaks of, it does not run then, and only the fields are given up. So what has to happen in any case belongs to a field with a small type of its own, as `Seat` in [std/sql/pool.sa](std/sql/pool.sa) does for the place of a connection. For the same reason a handle from the system goes to its owner before anything else is allocated.
