# Roadmap

Saru is meant for every kind of software, so what it cannot do is work to be done and not a boundary, unless this page or [std/README.md](std/README.md) says that it is left out on purpose.

## The language

In this order:

1. **Tasks.** `t = start f(x)` runs a function beside the others, and `t.wait()` gives its result. A task is as light as a goroutine, waiting for the network does not hold up a processor, and a task shares no data that can change. A task can also have a thread of the system to itself, as windows and sound need.
2. **System calls declared in Saru.** The compiler knows one general way to call the system. Which calls there are, with their numbers, arguments and contracts for each system, is written in `std/syscall`, and what goes around them, such as the layout of an address, is ordinary code that is proved. A new call or a new system then needs no change to the compiler.
3. **Errors.** `Result[T, E]` and `Option[T]` belong to the language, and `try` hands a failure to the caller. The standard library uses them throughout.
4. **`saru fmt`.** One layout and one order of declarations for every file.
5. **Channels** between tasks, with promises about the messages.
6. **Calling C libraries**, declared in the same way as system calls, which opens the way to the interfaces of each system, databases and graphics.
7. **Direct access to memory and devices**, for drivers, kernels and data structures that a single owner cannot express.

To be placed in that order when their turn comes:

- a task that runs out of memory or stack ends alone, without the program
- functions kept in variables, fields and lists
- interfaces whose methods call themselves on the values inside, as a group of shapes does
- signed numbers of 8, 16 and 32 bits, and `f32`
- proofs of how exact a result in floats is
- proofs that code on secrets takes the same time for each of them

## A compiler written in Saru

The compiler is written in Go for as long as the language still changes, because each change to the language would otherwise have to be made in the compiler's own source too. The move starts when these hold:

- Steps 1 to 5 above are done, and the syntax has settled.
- Programs run on x86-64 as well as on ARM64.
- The standard library has what a compiler needs: files, text, tables, and tasks to prove on all processors.

It then goes part by part, each compared with its Go counterpart on every package in this repository:

1. The kernel, which is small and which every proof rests on. Written in Saru, it is proved itself.
2. The writers of machine code and executables.
3. The frontend, the prover and the commands.

It is done when the compiler builds itself and the result, building it once more, gives the same bytes. The last version in Go stays available, so that anyone can repeat the first step from source.

## Platforms

ARM64 on macOS and Linux comes first. x86-64 on Linux follows as soon as channels are done, because tasks and channels still change the runtime, which each processor has its own version of. It comes before the compiler moves to Saru, since most servers need it. Windows, phones and WebAssembly come after that.

## The standard library

It is to cover what Go's does. [std/README.md](std/README.md) compares the two and says what comes next. After that come windows, drawing and input.

## The toolchain

- `check` points out functions and proofs that nothing uses, and code that is there twice
- a public record of the digests of packages, so that the first `saru add` is protected as well

## Left out on purpose

- **Inheritance.** Interfaces and composition do its work, and a proof can rest on them.
- **Exceptions and panics.** A mistake in the program is ruled out by proof, and a failure from outside is a value.
- **`async` and `await`.** A function is the same whether or not a task runs it.
- **A garbage collector.**
- **A test command.** A `law` says more than a test, and it is proved.
- **Approval of promises by the compiler.** The repository decides who may change `spec.sa`.
