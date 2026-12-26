# Saru

Saru is a programming language for code that agents write and people rely on. A person reads what a program promises. An agent writes the code. The compiler builds the program only when it has proved that the code keeps every promise, for every input.

It aims to be a language for any kind of software, from services and command-line tools to systems programming and applications with a user interface, that is as fast as C++ and Rust and as easy to read as Python. It is in early development; [ROADMAP.md](ROADMAP.md) says where it is going.

## What it looks like

A module is a directory. Its file `spec.sa` holds the promises:

```python
fn largest(xs: List[int]) -> int:
    require len(xs) > 0
    ensure all(x <= result for x in xs) and result in xs
```

The other files hold the code and the proofs:

```python
impl largest(xs: List[int]) -> int:
    mut m = xs[0]
    for i in range(1, len(xs)):
        invariant all(x <= m for x in xs[:i]) and m in xs
        if xs[i] > m:
            m = xs[i]
    return m
```

A directory with a file `main.sa` is a program, which begins at the `main` of that file.

Someone who reviews the module reads `spec.sa` only. If the code were wrong for a single list, it would not compile, and the compiler would look for a list that shows the mistake.

A promise can also be about several functions at once. This `law` is from [examples/rle](examples/rle), which packs runs of equal bytes:

```python
law decodeUndoesEncode(xs: bytes):
    ensure decode(encode(xs)) == xs
```

## What sets it apart

- **Proofs in place of tests.** A proof covers all inputs, so there is no test command. The compiler also proves that no index is out of range, no arithmetic overflows and no recursion goes on for ever.
- **Memory without a garbage collector or lifetime annotations.** Every value has one owner and is freed when that owner is gone. The compiler finds out by itself how long a reference is good for.
- **Coroutines without data races.** Any function can run beside the others with `spawn`, at less cost than a goroutine, and coroutines share nothing that can change. None outlives the function that started it, so a library cannot leave one running that its user does not see. They talk through channels, whose messages keep the promises of their type, and can own a large value together while another one takes its place. [skills/saru/references/coroutines.md](skills/saru/references/coroutines.md) describes them.
- **Nothing is paid for at run time.** Invariants and proofs produce no machine code. [The benchmarks](bench/README.md) compare its speed with that of C, C++, Rust and Go, and show where it is still behind.
- **Object-oriented and generic.** Types have methods, invariants and fields that only their module knows. Interfaces carry laws that every type behind them has to keep.
- **One toolchain, with nothing below it.** The prover, the proof checker, the code generator and the writer of executables are its own. There is no LLVM, no external solver and no linker.
- **A standard library written in Saru** and proved like any other code. It has the scope of Go's, and [std/README.md](std/README.md) lists the modules.

## Getting started

```sh
brew install saru-lang/tap/saru
```

The [releases](https://github.com/saru-lang/saru/releases) have the same for a download: one file, `saru`, which needs nothing else to prove and build programs, and the skill that teaches the language to an agent. This writes a first program and runs it:

```sh
mkdir hello
cat > hello/main.sa <<'END'
use std::os

fn main(args: List[bytes]) -> int:
    return 0 if os.output().write("Hello from Saru\n") is Ok else 1
END
saru run hello
```

`saru` produces programs for macOS on ARM64 and for Linux on ARM64 and x86-64. Those for x86-64 need AVX2, FMA and BMI, the level x86-64-v3, which Intel's servers have had since 2013 and AMD's since 2017.

| Command | What it does |
| --- | --- |
| `saru check DIR` | Proves a package |
| `saru doc DIR [MODULE]` | Lists what others can use of it, or of a module such as `std::strings` |
| `saru fmt DIR` | Gives its files the one order and layout that all Saru code has |
| `saru run DIR [ARGUMENTS]` | Proves a program, then runs it |
| `saru build -o FILE DIR` | Proves it, then writes an executable |
| `saru perf DIR [ARGUMENTS]` | Proves it, then shows which lines take the time |
| `saru add PACKAGE` | Lets the package in the current directory use another one, such as `github.com/owner/name` |
| `saru remove PACKAGE` | Undoes that |
| `saru update [PACKAGE]` | Gives one package or all their newest versions |
| `saru pkg deps [PACKAGE]` | Shows the tree of packages, or who needs this one |

Where there is no `main.sa`, `run`, `build` and `perf` take the name of a function after `DIR`, as in `saru run examples/basics sort 3 1 2` in a clone of this repository. `saru` without arguments lists the flags. [docs/examples.md](docs/examples.md) lists complete programs, among them a shop that serves HTTP and never oversells.

An agent learns the language from the skill in [skills/saru](skills/saru/SKILL.md). Copy or link that directory, which a release has as well, into the skills of the agent, such as `~/.claude/skills/saru`. It is also the reference of the language for people.

## Packages

A package is a git repository, and a version of it is a tag such as `v1.2.0`. `saru.toml` names the packages that are used, and `saru.lock` holds a digest of the content of each. `add` and `update` check the package with the new versions first, and change nothing if that fails.

A package from elsewhere is proved again on the machine that uses it. It is held to what holds for all code in Saru: it reaches files, the network and other programs through the standard library only. It cannot call the system by itself, and cannot bring code in C.

## What a proof is worth

A proof shows that the code does what `spec.sa` says. Whether `spec.sa` says the right thing is for a person to judge. [docs/trust.md](docs/trust.md) lists what else has to be right for a proof to hold.

## The cache

Proofs and the programs of `saru run` are kept in one place for all packages and worktrees, so a second worktree proves only what differs and takes no room of its own. That place is `saru` in the cache directory of the user, such as `~/Library/Caches` or `~/.cache`, or what `SARU_CACHE` names. What nobody has used for 30 days is removed. All of it can be deleted at any time, and costs only the time to prove again.

## The processors

A check proves on half of the processors. `GOMAXPROCS=2 saru check DIR` keeps it to two in all, which helps when several checks run at once.

## Development

Building the compiler takes Go:

```sh
git clone https://github.com/saru-lang/saru.git
cd saru
go build -o bin/saru ./cmd/saru
```

These are the checks of a change:

```sh
go vet ./... && go test ./... && go run ./cmd/provestd
```

`go test` tests the compiler and the prover, and `cmd/provestd` proves the standard library as a step of building `saru`. The compiler contains the standard library. `SARU_STD=std bin/saru check std::net::url` checks a module as it is on disk, without a new build. It takes the other modules by their promises, and a build proves the code of all that it uses.

`SARU_TEST_TARGET=linux-x86-64 go test ./pkg/toolchain` tests programs for another target, on a machine where an emulator runs them. An emulator hides races and says nothing about speed, so `sh bench/hardware.sh` checks both on a Linux machine with an x86-64 processor.

`PROGRAMS=1000 SEED=1 go test -run RandomPrograms ./pkg/toolchain` compares the machine code of 1000 random programs with the interpreter. CI does so every night with other ones. A failure shows a short program and the optimization that spoils it, and `saru run --without thread` runs a program of your own without the optimization `thread`, or without any with `all`.

The slowest test makes every small change to every package and expects each to be refused:

```sh
MUTANTS=1000 go test -timeout 0 -run Mutants ./pkg/toolchain
```
