# Saru

This repository holds the language Saru: its compiler and prover in Go, and its standard library in Saru under `std/`. Read [skills/saru/SKILL.md](skills/saru/SKILL.md) before you write Saru, because it looks like Python and means something else.

## Which checks to run

CI is the gate, and a pull request is merged when all of it has passed. On your machine, run what your change can break: `go vet ./...`, the tests of the packages that you changed, those tests of `pkg/toolchain` that have to do with it, by `-run`, and `go run ./cmd/provestd` with the names of the modules. All of `go test ./pkg/toolchain` takes minutes and most of the processors, and CI repeats what matters. A pull request runs the tests of the language, those of the library that name a changed module, and proves the examples that it changes, `main` runs all tests on every system, and the night has `TestMutants`, which changes programs and expects a refusal, and thousands of random programs. [groups_test.go](pkg/toolchain/groups_test.go) says which test is of which group, and a new one belongs to the language until it is put elsewhere. Making the programs of the tests for systems other than the one at hand happens only in CI. After a change to how code is made for a processor, `CI=1` in front of a test makes its programs for all systems.

A test of `pkg/toolchain` begins with `t.Parallel()`, unless it sets the environment or a variable of a package, such as `interp.Budget` and `arm64.Reach`, or fails when something takes too long.

`go run ./cmd/provestd` proves the standard library, which `saru` carries inside and does not prove again for those who use it. [The cache](docs/toolchain.md#the-cache) makes that short: a proof is kept under a digest of the claim and of all that it rests on. Whatever a change affects is proved anew, and everything else is found there and checked by the kernel again.

Leave `SARU_CACHE` unset. With an empty cache, a check takes the processors from everything else on the machine for minutes and shows nothing that the usual cache would hide, with one exception. After a change to how `pkg/prover` searches, a kept proof can hide that the prover no longer finds it. CI covers that case: it starts without proofs when `pkg/prover`, `pkg/kernel` or `pkg/verify` have changed. To measure the prover on your machine, use an empty cache for the single modules that you compare.

## Values that give something back

A type of the standard library can have a `drop`, which runs when its value is given up. When a coroutine runs out of memory in the middle of a `mut` method, the invariants of that value may not hold. If its `drop` reads what an invariant speaks of, it does not run then, and only the fields are given up. So what has to happen in any case belongs to a field with a small type of its own, as `Seat` in [std/sql/pool.sa](std/sql/pool.sa) does for the place of a connection. For the same reason a handle from the system goes to its owner before anything else is allocated.
