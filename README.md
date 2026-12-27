# Saru

**You can read it. You can't write it. Your agent can.**

Saru is a programming language for code that agents write and people rely on. You read what a program promises. Your agent writes the code, and a proof that the code keeps every promise for every input. Without that proof, there is no program.

## What you read

Run-length coding packs runs of equal bytes. This is what matters about it, from [examples/rle/spec.sa](examples/rle/spec.sa):

```python
law decodeUndoesEncode(xs: bytes):
    ensure decode(encode(xs)) == xs
```

Whatever is packed comes back the same. That is no test with a few samples: it is proved for every `xs` there can be.

## What you don't

This is a small part of what it took, from [examples/rle/rle.sa](examples/rle/rle.sa):

```python
lemma decodeEncodeFrom(xs: bytes, i: int):
    require 0 <= i <= len(xs)
    ensure decode(encodeFrom(xs, i)) == xs[i:len(xs)]
    decreases len(xs) - i
    if i < len(xs):
        k = run(xs, i, 1)
        assert 1 <= k <= 255 and i + k <= len(xs)
        assert encodeFrom(xs, i) == [k, xs[i]] + encodeFrom(xs, i + k)
        runIsEqual(xs, i, 1)
        repeatIsSlice(xs, i, run(xs, i, 1))
        decodeEncodeFrom(xs, i + run(xs, i, 1))
```

You could write a short function in Saru by hand. A whole program is another matter: every index, every sum, every loop and every promise needs a proof, and one gap is enough for the compiler to refuse all of it. The standard library has about ten lines of code and proof for each line of promises. That is too much work for a person, and an agent does not mind.

So Saru does not try to be pleasant to write. It is made to be easy to read where a person decides, and impossible to get past where an agent works.

| | Does | Never has to |
| --- | --- | --- |
| **You** | say what the program must do, and approve `spec.sa` | read the code |
| **Your agent** | writes `spec.sa` with you, then the code and the proofs | be trusted |
| **The compiler** | checks every proof, and builds the program | guess |

## When the agent is wrong

Say it treats the second byte as part of the first run, whatever it is. Tests may miss that. `saru check` does not:

```text
rle.sa:44:19: unproved: cannot prove that the invariant holds after an iteration
  counterexample: encode("7b") returns [2, 55], but the spec says [1, 55, 1, 98]
```

The agent reads this and tries again. It cannot weaken the promise from within its code, or prove something about other code than what runs. [How the compiler holds an agent to a promise](docs/proving.md) goes through its ways out, one by one.

## Getting started

Install the compiler. It is one file, and needs nothing else to prove and build programs:

```sh
brew install saru-lang/tap/saru
```

The [releases](https://github.com/saru-lang/saru/releases) have it as a download. Then tell your agent what you want:

```text
Write a program in Saru that <what it should do>.

Learn the language first, from skills/saru/SKILL.md in github.com/saru-lang/saru,
at the tag of the version that `saru version` prints. It looks like Python and is not.

Begin with spec.sa and show it to me. Write the code when I have approved it, and
do not change spec.sa after that without asking me. You are done when `saru check`
says "0 failed".
```

While it works, read [how to read a `spec.sa`](docs/reading.md). It is the only part of the language you need, and there is no tutorial for the rest on purpose.

Programs run on macOS on ARM64, and on Linux on ARM64 and x86-64 (x86-64-v3, which Intel's servers have had since 2013 and AMD's since 2017).

## If you are an agent

- Read [skills/saru/SKILL.md](skills/saru/SKILL.md) before you write a line, at the version of `saru` that you have. What you know of Python will mislead you.
- `saru doc std::net::http` shows what a module of the library offers, and `saru doc bytes` what a type of the language can do, as it is in your version. [std/README.md](std/README.md) lists the modules.
- `spec.sa` belongs to the person. If a promise is wrong or cannot be kept, say so, and leave it as it is.
- To work on Saru itself, begin with [AGENTS.md](AGENTS.md).

## What you get

- **Proofs in place of tests.** No index is out of range, no arithmetic overflows, no recursion goes on for ever, and every promise holds. There is no test command: a `law` says more than a test.
- **Speed without a price for safety.** Proofs produce no machine code. There is no garbage collector, and no lifetimes are annotated. [The benchmarks](bench/README.md) compare it with C, C++, Rust and Go, and show where it is still behind.
- **Coroutines without data races.** Any function can run beside the others with `spawn`. Coroutines share nothing that can change, and none outlives the function that started it.
- **A standard library with the scope of Go's**, from JSON to HTTP and TLS, written in Saru and proved like any other code.
- **One toolchain with nothing below it.** The prover, the proof checker and the code generator are its own. There is no LLVM, no external solver and no linker.

Saru is in early development, and each release still changes the language. [The roadmap](ROADMAP.md) says where it is going and what is left out on purpose.

## What a proof is not

A proof shows that the code does what `spec.sa` says. It cannot tell whether `spec.sa` says what you meant, so that part stays with you. [What a proof rests on](docs/trust.md) lists everything else that has to be right.

## Documentation

| For people | |
| --- | --- |
| [Reading a spec.sa](docs/reading.md) | The promises, and how to find what is missing from them |
| [Holding an agent to a promise](docs/proving.md) | How a proof comes about, and why there is no way around it |
| [What a proof rests on](docs/trust.md) | What has to be trusted |
| [Examples](examples/README.md) | Complete programs, among them a shop that never oversells |
| [The toolchain](docs/toolchain.md) | Commands, packages and the cache |
| [Release notes](docs/releases) | What changed in each version |

| For agents | |
| --- | --- |
| [The skill](skills/saru/SKILL.md) | The language, with [its grammar](skills/saru/references/grammar.md) |
| [The standard library](std/README.md) | Each module, beside its counterpart in Go |

| For contributors | |
| --- | --- |
| [Contributing](CONTRIBUTING.md) | Building and testing the compiler |
| [Decisions](docs/adr) | Choices that the design rests on |

## License

[Apache 2.0](LICENSE)
