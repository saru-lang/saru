# Saru

This repository holds the language Saru: its compiler and prover in Go, and its standard library in Saru under `std/`. Read [skills/saru/SKILL.md](skills/saru/SKILL.md) before you write Saru, because it looks like Python and means something else.

## Which checks to run

`go test ./...` and `go run ./cmd/provestd` are the gate. The first tests the compiler and the prover, and the second proves the standard library, which `saru` carries inside and does not prove again for those who use it. [The cache](README.md#the-cache) makes that short: a proof is kept under a digest of the claim and of all that it rests on. Whatever a change affects is proved anew, and everything else is found there and checked by the kernel again.

Leave `SARU_CACHE` unset, also for a last check before a commit. With an empty cache, a check takes the processors from everything else on the machine for minutes and shows nothing that the usual cache would hide, with one exception. After a change to how `pkg/prover` searches, a kept proof can hide that the prover no longer finds it. CI covers that case: it starts without proofs when `pkg/prover`, `pkg/kernel` or `pkg/verify` have changed. To measure the prover on your machine, use an empty cache for the single modules that you compare.

## Values that give something back

A struct of the standard library can have a `drop`, which runs when its value is given up. When a guarded task runs out of memory in the middle of a `mut` method, the invariants of that value may not hold. If its `drop` reads what an invariant speaks of, it does not run then, and only the fields are given up. So what has to happen in any case belongs to a field with a small struct of its own, as `Seat` in [std/database/sql/pool.sa](std/database/sql/pool.sa) does for the place of a connection. For the same reason a handle from the system goes to its owner before anything else is allocated.
