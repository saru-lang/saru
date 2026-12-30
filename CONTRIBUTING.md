# Contributing

Most of Saru is written by agents, and so are most changes to it. A person decides what the language should do, which happens in [issues](https://github.com/saru-lang/saru/issues). Describe the problem there first, with a program that shows it. [AGENTS.md](AGENTS.md) has what an agent needs to know before it changes this repository, such as which checks to run when.

The spec is what decides. In Saru, code is right because its spec is right and the code is proved, not because tests pass. So a change to the library begins in `spec.sa`, and a mistake in proved code is repaired there first. [What makes the library right](AGENTS.md#what-makes-the-library-right) says how.

## Building

Building the compiler takes Go:

```sh
git clone https://github.com/saru-lang/saru.git
cd saru
go build -o bin/saru ./cmd/saru
```

## Checking a change

CI runs these on every pull request:

```sh
go vet ./... && go test ./... && go run ./cmd/provestd
```

`go test` tests the compiler and the prover, and `cmd/provestd` proves the standard library as a step of building `saru`. The compiler contains the standard library. `SARU_STD=std bin/saru check std::net::url` checks a module as it is on disk, without a new build. It takes the other modules by their promises, and a build proves the code of all that it uses.

A check spends at most 150,000 steps of the prover on a claim and 700,000 on a function. Functions of the library from before these limits that need more are in [over.txt](std/over.txt), each with the steps it may take. `saru` carries that list with the library, and it counts for no other package. No function is added, and `provestd` fails when an entry is no longer needed or allows more than twice of what its function takes. `go run ./cmd/provestd -less` then takes out or lowers what it can. After a conflict in the list, keep the lines of both sides and run it.

`SARU_TEST_TARGET=linux-x86-64 go test ./pkg/toolchain` tests programs for another target, on a machine where an emulator runs them. An emulator hides races and says nothing about speed, so `sh bench/hardware.sh` checks both on a Linux machine with an x86-64 processor.

`PROGRAMS=1000 SEED=1 go test -run RandomPrograms ./pkg/toolchain` compares the machine code of 1000 random programs with the interpreter. With `RandomAnswers` in its place, each program is written in two ways that mean the same, and Go works out by itself what they give, so that a mistake shows which the interpreter makes too. CI does so every night with other ones. A failure shows a short program and the optimization that spoils it, and `saru run --without thread` runs a program of your own without the optimization `thread`, or without any with `all`.

`go run ./cmd/advice` measures how far what `check` says helps: it takes one line at a time out of packages that are proved, makes the edits that `check --json` proposes, and checks again. It says how often that was enough, and how long the checks took that failed. `-saru FILE` asks another build of `saru`, to compare the two.

The slowest test makes every small change to every package and expects each to be refused:

```sh
MUTANTS=1000 go test -timeout 0 -run Mutants ./pkg/toolchain
```

## Releasing

[docs/releasing.md](docs/releasing.md) has the steps, from the trial of the language to the site.
