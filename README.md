# attest

A programming language for code written by agents. A person reads what a program promises, an agent writes the code and the hints its proof needs, and the compiler builds an executable only when it has proved that the code keeps the promises on every input.

`attest` is a working name. The project is an experiment and is not fit for production use.

## How it works

A module is a directory of `.pavo` files. Its `spec.pavo` holds the promises and the other files hold the code and the proofs, all in one language with indented blocks:

```python
# spec.pavo
fn largest(xs: List[int]) -> int:
    require len(xs) > 0
    ensure all(x <= result for x in xs) and result in xs
```

```python
# largest.pavo
impl largest(xs: List[int]) -> int:
    mut m = xs[0]
    for i in range(1, len(xs)):
        invariant all(x <= m for x in xs[:i]) and m in xs
        if xs[i] > m:
            m = xs[i]
    return m
```

A promise computes the answer or, as here, judges one when several are right. A `law` states what holds for all inputs, such as "an order and its refund leave the stock as it was". Other modules can use only what `spec.pavo` declares.

The code has structs, methods, interfaces, generics and modules. Values have one owner and are freed without a garbage collector, and there are no lifetime annotations. Invariants and lemmas guide the prover and produce no machine code.

The compiler derives what must hold: the result is as promised, indexes are in range, arithmetic fits in 64 bits, and loops and recursion end. An automatic prover searches for each proof, and a separate kernel checks every one. When a proof fails, the compiler also searches for an input that shows the code is wrong.

It uses no external solver, assembler, compiler backend or linker.

[skills/attest](skills/attest/SKILL.md) describes the language, as a skill that agents load. To install it for an agent, copy or link that directory into its skills, such as `~/.claude/skills/attest`.

## Libraries

The standard library in `std/` is written in the language itself and proved like any other package. Its scope is that of Go's: a common program, such as a network service or a command-line tool, should need little else. That takes in files, networking, HTTP and TLS, text, time, collections and sorting, JSON and other settled formats, compression, hashing and cryptography, and a common interface to databases.

Packages that anyone can publish are for what has many good answers or changes quickly: drivers for single databases, web frameworks, clients for single services, formats such as YAML and TOML, toolkits for user interfaces. When such a package lacks something below it, the standard library gets that part.

Most of that scope is still to be written. There are, under `std`:

- `strings`, `strconv`, `map`, `math.bits`: texts, numbers in text, a hash table, operations on bits
- `os`, `net`, `time`: programs that use files, the terminal, TCP connections and the clock
- `net.http`, `net.url`, `net.netip`: HTTP/1.1, whose server keeps its state in a log, URLs and addresses
- `crypto`: hashes, HMAC, HKDF, key agreement, certificates and checking signatures
- `encoding`: Base64, hexadecimal digits, PEM and ASN.1

[std/README.md](std/README.md) lists every module, and what is still missing.

A package is a git repository, a version of it is a tag such as `v1.2.0`, and there is no registry. `attest add DIR github.com/owner/name` writes the version and a digest of its content to `attest.deps`. A package from elsewhere gets no more trust than the code at hand:

- It is proved again on this machine, whatever its author says.
- It cannot reach the system. It can only compute, and a program does nothing that its own promises do not ask for.

## Examples

| Example | What is proved |
| --- | --- |
| `basics` | Largest element, counting, and an in-place sort |
| `search` | Binary search |
| `ledger` | Accounts and transfers read from text; transfers keep the total and never overdraw |
| `json` | A JSON reader and compact writer |
| `words` | Word counts on the hash table |
| `rooms` | Room bookings read from text; accepted bookings never overlap |
| `rle` | Run-length coding; decoding an encoding gives back the input |
| `shop` | Customers, stock, orders and refunds; nobody goes into debt, nothing is oversold, and the till always agrees with the open orders. `online` serves the same shop over HTTP, and its state after a restart is that of the requests in its log |
| `tasks` | A to-do list in a file, as a command-line program; writing it never loses a task that it had, and a file that cannot be read stays as it is |
| `matrix` | Multiplying matrices of floats, on one processor and on all of them; both give the same bits as the promise |
| `fetch` | A command that prints what an address of the web gives, over HTTP or HTTPS; it shows a reply only when it is whole |
| `compiler` | Compiling arithmetic for a stack machine keeps its value |

## Use

Building the compiler needs Go, and fetching packages needs git. The programs it produces run on ARM64, on macOS or Linux.

```sh
go build -o bin/attest ./cmd/attest
bin/attest run examples/basics sort 3 1 2
```

| Command | What it does |
| --- | --- |
| `check DIR` | Proves the package. Where a proof fails, it looks for an input that shows the mistake. `check std.net.url` proves a module of the standard library |
| `run DIR FUNCTION [ARGUMENTS]` | Proves the package and runs a function, a program or a service of it |
| `build DIR FUNCTION` | Proves the package and writes an executable, to the file that `-o` names |
| `perf DIR FUNCTION [ARGUMENTS]` | Proves the package, measures the time and memory of a function, and shows the lines that take the most time |
| `add DIR PACKAGE` | Lets the package use another one, or gives it the newest version of one that it uses already |

There is no `test` command, because a proof covers every input. What a proof cannot tell is whether the promises ask for the right thing. For that, write a `law`, which is proved as well, or `run` the function on an example.

`build --target linux-arm64` or `--target macos-arm64` builds for the other system.

A program reaches the network as well:

```sh
bin/attest run examples/fetch fetch https://api.github.com/zen
```

A service runs until it is stopped. It takes a port, on which it answers this machine only, and the file of its log. `0.0.0.0:8080` in place of the port lets other machines in. A connection that does nothing for a minute is closed.

```sh
bin/attest run examples/shop online 8080 shop.log
```

`check --json` prints the result for an agent, with the goal, the known facts and the counterexample of each failure. `build` and `perf` take `--json` too, and `check --only FUNCTION` proves one function.

A program exits with 2 when its arguments cannot be read, 3 when they break its `require`, 4 when memory runs out, 5 when the stack does, and 6 when a service cannot use its port or its log. A program declared with `program` chooses its own codes besides these. With `--check-memory`, `run` and `build` make a program that also overwrites freed memory and exits with 9 if any is left at the end.

## Speed

`go run ./bench` builds the same programs in C++ (`clang++ -O3 -mcpu=native`) and Rust (`rustc -C opt-level=3 -C target-cpu=native`), checks that all three give the same output, and prints this table. It needs both compilers. These are the fastest of 7 to 11 runs on an Apple M4 that was also doing other work. Inputs have 64 MB, but for `checksum` (256 MB) and the matrices (2 MB).

| Program | attest | C++ | Rust | Speed against the faster | attest | C++ | Rust |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `checksum` | 33 ms | 143 ms | 158 ms | 4.39x | 257 MB | 257 MB | 257 MB |
| `rle` | 41 ms | 112 ms | 109 ms | 2.65x | 75 MB | 87 MB | 84 MB |
| `words` | 86 ms | 150 ms | 168 ms | 1.76x | 69 MB | 69 MB | 70 MB |
| `json` | 61 ms | 85 ms | 85 ms | 1.41x | 111 MB | 111 MB | 111 MB |
| `matrix` | 103 ms | 136 ms | 136 ms | 1.32x | 19 MB | 19 MB | 19 MB |
| `matrix-all`, on all processors | 32 ms | 36 ms | 38 ms | 1.13x | 20 MB | 19 MB | 20 MB |
| `shop` | 191 ms | 253 ms | 215 ms | 1.12x | 189 MB | 341 MB | 287 MB |
| `ledger` | 74 ms | 77 ms | 98 ms | 1.04x | 66 MB | 67 MB | 67 MB |

`go run ./bench/serve` compares the shop as an HTTP service with C++ and Rust servers of the same design: one thread, and a log that is synced once for all requests that came in together. It counts the processor time for each request.

| Requests | attest | C++ | Rust | Speed against the faster | attest | C++ | Rust |
| --- | --- | --- | --- | --- | --- | --- | --- |
| look, one at a time | 3.88 µs | 4.40 µs | 4.82 µs | 1.14x | 1 MB | 2 MB | 1 MB |
| look, 32 at a time | 0.28 µs | 0.36 µs | 0.52 µs | 1.28x | 1 MB | 2 MB | 1 MB |
| order, one at a time | 6.80 µs | 8.05 µs | 7.74 µs | 1.14x | 3 MB | 5 MB | 3 MB |
| order, 32 at a time | 2.40 µs | 2.75 µs | 2.68 µs | 1.12x | 9 MB | 18 MB | 10 MB |

The other programs use their standard libraries and no hand-written vector code. A specialised library can still win: on a JSON file of 600 MB, the `minify` function of simdjson, which does not check the structure of the file, takes 0.15 s where `json` takes 0.46 s.

## What is trusted

A proof is worth as much as the parts below, because nothing checks them except tests.

- `spec.pavo`. A promise that asks for too little, or whose `require` no input meets, is still provable.
- `pkg/kernel`, which checks proofs.
- `pkg/frontend` and `pkg/verify`, which turn source into the claims that are proved.
- `pkg/arm64`, `pkg/macho` and `pkg/elf`, which write the executable, including the code that reads arguments, prints results and runs threads.
- `pkg/packages`, which checks that a package is the one whose digest `attest.deps` has.
- `std/syscall`, whose contracts say what each system call does.
- The build of the toolchain. Its tests prove the standard library, and a check of a package relies on that. `check std.net.url` proves a module of it on this machine.
- The Go toolchain, the operating system and the processor.

A test evaluates the kernel's rules about numbers and lists on random values, and another runs the built examples against their promises.

The prover in `pkg/prover` and the proofs it stores are not trusted: the kernel checks each again. Those of a package are in its `.attest/`, and those of `check std.NAME` in the cache folder of the user.

## Limits

- A program does one thing at a time and waits for it. It cannot listen for connections, start other programs or react to signals, and its connections are TCP over IPv4, with TLS 1.3 or without.
- Nobody but its authors has examined the cryptography. That it computes what the standards say is proved, on the promises in `std/crypto`. That the time it takes tells nothing about a secret is not.
- TLS reaches servers that have TLS 1.3 with X25519 and ChaCha20-Poly1305. It does not look up whether a certificate was revoked.
- Proved of `std.os` is that a program asks for what its `spec.pavo` says. That the system then does so rests on tests, and so does the search for the address of a host.
- A service runs on one thread, has no TLS, and its log only grows.
- `parallel` runs independent calls and waits for them. There are no threads that talk to each other.
- Nothing is proved about the rounding of floats: a proof can say that code takes the same steps as the promise, not how close the answer is. Programs cannot read or print them, and there is no `f32`, sine or logarithm.
- A function can be given as an argument and kept nowhere.
- A method of an interface cannot call itself on the values that its own value holds, as a group of shapes would to add up its parts.
- There are no signed types smaller than 64 bits.
- ARM64 is the only processor.
- The compiler does not know who wrote a promise or whether anyone read it. A rule on `spec.pavo` in the repository, such as a line in `CODEOWNERS`, can require a review of every change to one.

## Development

```sh
go vet ./... && go test ./...
MUTANTS=1000 go test -timeout 0 -run Mutants ./pkg/toolchain   # slow: every small change to every package
```

The compiler contains the standard library. To check a change to it without a new build, name the directory: `ATTEST_STD=std bin/attest check std.net.url`. Every check then proves the library as well.
