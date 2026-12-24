# What a proof rests on

The prover in `pkg/prover` need not be trusted, and neither do the proofs that are kept between runs: a separate kernel checks each one again. What follows does have to be right, because only tests and readers check it.

- `spec.sa`. A promise that asks for too little can be proved, and so can one whose `require` no input meets. A rule in the repository, such as a line in `CODEOWNERS`, can require that a person reviews each change to it.
- `pkg/kernel`, which checks proofs. A test evaluates its rules about numbers and lists on random values.
- `pkg/frontend` and `pkg/verify`, which turn source into the claims that are proved.
- `pkg/arm64`, `pkg/macho` and `pkg/elf`, which write the executable, with the code that reads arguments, prints results and runs threads. A test runs the built examples against their promises.
- `pkg/packages`, which checks that a package has the digest in `saru.sum`.
- `std/syscall`, whose contracts say what each system call does. Proofs end there: that the system does as it is asked is taken for granted.
- `std/internal/machine`, which gives the scheduler of tasks atomic words, memory, stacks and threads, and `std/internal/tasks`, the scheduler. Proofs show only that the arithmetic of the scheduler stays in range. That it runs each task once, and that its threads never get in each other's way, is not proved. Tests run programs with many tasks thousands of times and compare them with the interpreter.
- The build of the toolchain. Its tests prove the standard library, and a check of a package relies on that. `saru check std.net.url` proves a module on the machine at hand.
- The Go toolchain, the operating system and the processor.

## Cryptography

That the modules in `std/crypto` compute what the standards say is proved. That the time they take tells nothing about a secret is not, and nobody but the authors has examined them.

## Floats

A proof about floats says that the code takes the same steps as the promise. It does not say how close the result is to the exact number.
