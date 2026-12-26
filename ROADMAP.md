# Roadmap

Saru is meant for every kind of software, so what it cannot do is work to be done and not a boundary, unless this page or [std/README.md](std/README.md) says that it is left out on purpose.

## The language

In this order:

1. **Large values that tasks share.** Many tasks read one value while another task puts a new one in its place, as a server does with its settings and certificates.
2. **Windows, graphics, sound and cameras**, as modules of the standard library. Systems and vendors offer these only as dynamic libraries, so the library calls those, and a program sees a module with promises like any other. This takes a task that runs on the main thread, as windows on macOS need.
3. **Direct access to memory and devices**, for drivers, kernels and data structures that a single owner cannot express.

To be placed in that order when their turn comes:

- a limit for the memory of a whole program, as a container sets one, at which a guarded task fails before the system ends the program; this takes a heap that gives small blocks back
- a promise about the messages of a channel that depends on a value at hand, such as that all jobs are less than the length of a list which the workers share
- functions kept in variables, fields and lists
- interfaces whose methods call themselves on the values inside, as a group of shapes does
- signed numbers of 8, 16 and 32 bits, and `f32`
- proofs of how exact a result in floats is
- proofs that code on secrets takes the same time for each of them

## A compiler written in Saru

The compiler is written in Go for as long as the language still changes, because each change to the language would otherwise have to be made in the compiler's own source too. The move starts when these hold:

- The syntax has settled.
- The standard library has what a compiler needs: files, text, tables, and tasks to prove on all processors.

It then goes part by part, each compared with its Go counterpart on every package in this repository:

1. The kernel, which is small and which every proof rests on. Written in Saru, it is proved itself.
2. The writers of machine code and executables.
3. The frontend, the prover and the commands.

It is done when the compiler builds itself and the result, building it once more, gives the same bytes. The last version in Go stays available, so that anyone can repeat the first step from source.

## Platforms

Programs run on macOS with ARM64, and on Linux with ARM64 and x86-64. Windows, phones and WebAssembly are to follow.

## The standard library

It covers what Go's does, as [std/README.md](std/README.md) shows package by package. `bench/library` measures each module against Go's, and every one is to be faster. Signing with P-521 still checks its signature with `verify`, until a certificate shows that the order of the curve is prime.

## The toolchain

- `check` points out functions and proofs that nothing uses, and code that is there twice
- a public record of the digests of packages, so that the first `saru add` is protected as well

## Left out on purpose

- **Inheritance.** Interfaces and composition do its work, and a proof can rest on them.
- **Exceptions and panics.** A mistake in the program is ruled out by proof, and a failure from outside is a value.
- **`async` and `await`.** A function is the same whether or not a task runs it.
- **A garbage collector.**
- **Calling C libraries.** Code that no proof covers could break every promise of a program, and would bring a C compiler into its build. Protocols, formats and databases are written in Saru, and what only a system or a vendor can offer comes through the standard library.
- **Locks.** Tasks share nothing that can change. A task that owns a value, or a channel that holds it, does the work of a lock and cannot deadlock on one.
- **A test command.** A `law` says more than a test, and it is proved.
- **Approval of promises by the compiler.** The repository decides who may change `spec.sa`.
