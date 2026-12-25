# What a proof rests on

The prover in `pkg/prover` need not be trusted, and neither do the proofs that are kept between runs: a separate kernel checks each one again. What follows does have to be right, because only tests and readers check it.

- `spec.sa`. A promise that asks for too little can be proved. The compiler refuses three kinds that say nothing at all: a `require` that no input meets, a function that never returns and does not say so with `ensure false`, and a field that exists only in proofs where the type does not mark it with `proof`. It finds the first two by a short search for a contradiction, so one that is hard to see can escape it. A promise about a field marked `proof` binds no code by itself, and a function that `check` lists as one that may wait for ever may never give what it promises. A rule in the repository, such as a line in `CODEOWNERS`, can require that a person reviews each change to it.
- `pkg/kernel`, which checks proofs. A test evaluates its rules about numbers and lists on random values.
- `pkg/frontend` and `pkg/verify`, which turn source into the claims that are proved.
- `pkg/ir`, `pkg/native`, `pkg/arm64`, `pkg/x86`, `pkg/macho` and `pkg/elf`, which write the executable, with the code that reads arguments, prints results, runs threads and starts other programs. A test runs the built examples against their promises, another compares random programs with the interpreter, and one more compares the instructions for x86-64 with what a disassembler of LLVM reads in them. Where the processor has an instruction for a function of `std/math/bits`, or instructions for SHA-256, AES or the sums of GCM, the program uses those and not the code that is proved. Tests compare the two on words of every length, and what the hashes and ciphers give with Go's, on processors with the instructions and without.
- `pkg/packages`, which checks that a package has the digest in `saru.sum`.
- `std/syscall/calls.sa`, which declares the calls of the system: for each its number on every target, and a contract that is taken for granted. The contracts say how much the system writes and nothing of what, so to a proof the bytes of a file or a connection are any bytes. A wrong number or layout breaks no proof; a test uses every call on each target. The rest of `std/syscall` is ordinary code that is proved for all of them.
- `std/internal/machine`, which gives the scheduler of tasks atomic words, memory, stacks and threads, and calls the system with addresses that only the scheduler has, and `std/internal/tasks`, the scheduler. Proofs show only that the arithmetic of the scheduler stays in range. That it runs each task once, that each message of a channel arrives once and unchanged, and that its threads never get in each other's way, is not proved. What a receiver knows of a message rests on this. Tests run programs with many tasks and channels thousands of times and compare those without channels with the interpreter.
- That a server with tasks hands each connection to one task, closes it at the end and keeps its limits of time. For one connection of `http.serve` it is proved that what was sent is the answers of the handler to the requests that were read, each once and in their order, and that each answer keeps the handler's `right`. Tests run it with many clients at once, slow and silent ones, those that leave in the middle, too few files and a shutdown under load, on macOS and Linux.
- The build of the toolchain. Its tests prove the standard library, and a check of a package relies on that. `saru check std.net.url` proves a module on the machine at hand.
- The Go toolchain, the operating system and the processor.

## Cryptography

That the modules in `std/crypto` compute what the standards say is proved. That the time they take tells nothing about a secret is not, and nobody but the authors has examined them.

## Floats

A proof about floats says that the code takes the same steps as the promise. It does not say how close the result is to the exact number.
