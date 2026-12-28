# Benchmarks

## Programs against those in C, C++, Rust and Go

`go run ./bench [PROGRAM or GROUP...]` builds the same programs in all languages, checks that they give the same output, and prints this table. It needs `clang`, `rustc` and Go.

| Program | Saru | C | C++ | Rust | Go | Against the fastest | Memory | Smallest other |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `nbody` | 247 ms ± 1% | 155 ms ± 1% | 156 ms ± 1% | 190 ms ± 1% | 303 ms ± 2% | 0.63x, behind | 6 MB | 6 MB |
| `spectral` | 142 ms ± 1% | 32 ms ± 4% | 32 ms ± 2% | 32 ms ± 2% | 236 ms ± 2% | 0.22x, behind | 6 MB | 6 MB |
| `fannkuch` | 126 ms ± 1% | 131 ms ± 0% | 131 ms ± 0% | 126 ms ± 2% | 159 ms ± 0% | 1.00x | 6 MB | 6 MB |
| `mandelbrot` | 52 ms ± 2% | 38 ms ± 1% | 38 ms ± 2% | 34 ms ± 0% | 168 ms ± 1% | 0.66x, behind | 6 MB | 6 MB |
| `matrix` | 74 ms ± 1% | 74 ms ± 1% | 76 ms ± 1% | 83 ms ± 1% | 150 ms ± 1% | 1.00x | 11 MB | 20 MB |
| **compute** | | | | | | **0.62x** | | |
| `trees` | 31 ms ± 0% | | 30 ms ± 1% | 28 ms ± 2% | 37 ms ± 1% | 0.91x, behind | 16 MB | 18 MB |
| `table` | 484 ms ± 6% | | 280 ms ± 2% | 236 ms ± 5% | 301 ms ± 3% | 0.49x, behind | 32 MB | 27 MB |
| `sort` | 110 ms ± 1% | | 318 ms ± 1% | 76 ms ± 1% | 393 ms ± 1% | 0.69x, behind | 38 MB | 40 MB |
| `paths` | 101 ms ± 6% | | 108 ms ± 6% | 86 ms ± 1% | 133 ms ± 5% | 0.86x, behind | 21 MB | 23 MB |
| **memory** | | | | | | **0.71x** | | |
| `words` | 146 ms ± 5% | | 145 ms ± 1% | 142 ms ± 1% | 187 ms ± 2% | 0.97x | 68 MB | 69 MB |
| `json` | 71 ms ± 2% | | 69 ms ± 1% | 76 ms ± 0% | 96 ms ± 0% | 0.98x | 110 MB | 112 MB |
| **text** | | | | | | **0.97x** | | |
| `ledger` | 95 ms ± 2% | | 98 ms ± 2% | 106 ms ± 1% | 161 ms ± 1% | 1.04x | 65 MB | 67 MB |
| `shop` | 380 ms ± 9% | | 461 ms ± 4% | 384 ms ± 11% | 582 ms ± 2% | 1.01x | 188 MB | 189 MB |
| **business** | | | | | | **1.02x** | | |
| `matrix-all` | 26 ms ± 3% | | 29 ms ± 7% | 33 ms ± 3% | 49 ms ± 5% | 1.12x | 14 MB | 20 MB |
| `tree` | 27 ms ± 13% | | | | 1570 ms ± 8% | 57.49x | 6 MB | 229 MB |
| `pool` | 125 ms ± 8% | | | | 176 ms ± 4% | 1.41x | 6 MB | 6 MB |
| **concurrency** | | | | | | **4.50x** | | |
| `checksum` | 22 ms ± 7% | | 35 ms ± 8% | 33 ms ± 10% | 92 ms ± 3% | 1.46x | 256 MB | 258 MB |
| `rle` | 28 ms ± 8% | | 27 ms ± 3% | 28 ms ± 1% | 76 ms ± 3% | 0.95x | 74 MB | 76 MB |

These are the medians of 15 runs at commit a959458 on a virtual machine with 4 processors of an AMD EPYC that it shares with others, with clang 19.1, rustc 1.94 and Go 1.27. Its runs differ too much for `-save`, so differences of less than a tenth say nothing.

Saru is behind in computing and in memory. In `spectral` half of the gap is the processor: the others use its AVX-512 instructions, while a program of Saru keeps to those of x86-64-v3, for which the version in C++ takes 68 ms. The rest of it, `mandelbrot` and `nbody` wait for the compiler: a vector loop writes to only one sequence, and straight code computes with one float at a time. In `table`, each lookup of the library's map goes to memory twice, because a list cannot have places without a value, in which a table could keep the entries themselves. `sort` splits a list with more instructions for each element than the others, and starts to put in single elements at 6 where Rust sorts 32 at once.

The aim is that in every group the geometric mean is above 1, that no program is below 0.95x, and that none needs more than 1.1 times the memory of the smallest rival. Programs that miss the aim stay in the table and say so.

The ratio is to the fastest rival for each program, so a mean of 1 is more than to be as fast as any one of the languages. The mean of `concurrency` says little by itself, because `tree` decides it: Saru runs a coroutine that nobody has begun as a plain call. `checksum` and `rle` belong to no group. The compiler was made fast for just such loops, so they are there to notice when they get slower.

### How the programs are compared

- The other languages have the fastest version that we know. All versions of a program do the same steps on data of the same kind, but each may lay out its data and loops as is best for its compiler, and may replace a container of its library by a faster one made for the program. A faster version is welcome, and a version in Saru that loses is improved in the compiler, the library or its own code, never by leaving a rival slow.
- No version uses hand-written vector code or packages. A specialised library can win by more: on a JSON file of 600 MB, the `minify` function of simdjson, which does not check the structure of the file, takes 0.15 s where `json` takes 0.46 s.
- `sort` compares the sorting functions of the libraries, and `tree` and `pool` the coroutines of Saru with goroutines.
- The others are built at their highest optimisation level for the processor at hand. `-cpu x86-64-v3` builds them for that processor, the oldest that programs of Saru for x86-64 run on.
- The languages take turns, and the median of the runs counts. Beside it stands half of the distance between the quartiles. Memory is the most that a program had at once; Linux does not show less than the 6 MB of the process that starts it.
- C is there only for computing, because the other programs need containers that its library does not have.
- The compiler and the standard library may not treat a program here in a special way. An optimisation has to be described without naming the program that it helps.

### When to run them

`go test ./bench` belongs to every change. It counts the instructions of the programs in Saru, which a busy machine does not alter much, and fails when a program needs more than its limit in [main_test.go](main_test.go). A change that makes a program faster lowers the limit.

`go run ./bench -save` is for the end of each round of work on the compiler or the library. It compares the results with the last ones of the same machine and compilers, fails when a program became more than 3% slower beside its rivals than the noise explains, and adds a line to the file of the machine in `bench/results`. It refuses to save when the machine is too busy to measure on. New versions of the other compilers start a new comparison.

`sh bench/hardware.sh` does the same for a release on a Linux machine with an x86-64 processor, and checks for races there.

[speed.yml](../.github/workflows/speed.yml) compares each release with the one before it on x86-64 and on ARM64, and opens an issue if something became clearly slower on both. On one alone it is mostly the place that the code has in the program: `go run ./bench/library -data FILE` and a count of the instructions tell. `gh workflow run speed.yml` does this for `main` before a tag, and `-f new=VERSION -f old=VERSION` for any two versions. It takes the library in three parts, each on a machine of its own, as `-part 0/3` does. The same on your machine, with a checkout of each version:

```sh
git worktree add ../old v0.3.0
go run ./bench -old ../old
go run ./bench/library -old ../old
```

Each version makes the programs from its own sources and with its own compiler. The two run by turns, and a program counts as slower if it takes more than 1.05 times as long in the middle of all pairs, and more than 1.03 times with a certainty of 98%, in two measurements.

### Adding a program

A program is a directory in [programs](programs) with one directory for each language: `saru`, `c`, `cpp`, `rust` and `go`. The last four have a `main` file, and what several programs of a language need is in [programs/shared](programs/shared). The Saru version of `shop` is also an example, in [examples/shop](../examples/shop). Each has a line in [programs.go](programs.go). It reads a file or takes a number, and prints a result that is wrong if any part of the work was left out.

## The shop as a server, against C++ and Rust

`go run ./bench/serve` compares the shop as an HTTP server with C++ and Rust servers of the same design: one thread, and a log that is synced once for all requests that came in together. It counts the processor time for each request. These results are from an Apple M4 that was also doing other work, where they change by a tenth from run to run.

| Requests | Saru | C++ | Rust | Speed against the faster | Saru | C++ | Rust |
| --- | --- | --- | --- | --- | --- | --- | --- |
| look, one at a time | 4.12 µs | 4.17 µs | 5.78 µs | 1.01x | 1 MB | 1 MB | 1 MB |
| look, 32 at a time | 0.37 µs | 0.44 µs | 0.71 µs | 1.19x | 1 MB | 1 MB | 2 MB |
| order, one at a time | 8.38 µs | 7.43 µs | 8.45 µs | 0.89x | 3 MB | 5 MB | 3 MB |
| order, 32 at a time | 2.00 µs | 2.51 µs | 2.48 µs | 1.24x | 11 MB | 18 MB | 9 MB |

## Coroutines and channels against those of Go

`go run ./bench/coroutines` does the same work with [coroutines](coroutines/saru/coroutines.sa) and with [goroutines](coroutines/go/main.go) that answer over a channel, and then sends messages through [channels](coroutines/saru/channels.sa) of [both](coroutines/go/channels.go). These are the best of 9 runs with Go 1.27 on an Apple M4.

| Coroutines | Saru | Go | Processor time in Saru | Go | Memory in Saru | Go |
| --- | --- | --- | --- | --- | --- | --- |
| `single 1000000`, each waited for at once | 15 ms | 222 ms | 26 ms | 326 ms | 1 MB | 10 MB |
| `many 1000000`, all started first | 19 ms | 175 ms | 32 ms | 515 ms | 70 MB | 146 MB |
| `tree 32`, coroutines that start coroutines | 8 ms | 577 ms | 55 ms | 4505 ms | 2 MB | 226 MB |
| `chain 100000`, each waits for the next | 6 ms | 104 ms | 6 ms | 268 ms | 16 MB | 277 MB |
| `naps 100000`, all sleep for 500 ms | 537 ms | 554 ms | 51 ms | 274 ms | 89 MB | 280 MB |
| `pingPong 1000000`, a message there and back | 68 ms | 183 ms | 134 ms | 259 ms | 1 MB | 4 MB |
| `flow 3000000 0`, from one coroutine to another | 104 ms | 265 ms | 207 ms | 370 ms | 1 MB | 4 MB |
| `flow 3000000 1`, with room for one | 77 ms | 209 ms | 151 ms | 290 ms | 1 MB | 4 MB |
| `flow 3000000 128`, with room for 128 | 71 ms | 76 ms | 141 ms | 99 ms | 1 MB | 4 MB |
| `gather 10000 100`, from each of 100 coroutines to one | 120 ms | 245 ms | 354 ms | 802 ms | 1 MB | 4 MB |
| `pipe 1000 1000`, through 1000 coroutines in a row | 25 ms | 41 ms | 118 ms | 385 ms | 3 MB | 7 MB |
| `pool 100000 10`, jobs for 10 workers | 71 ms | 101 ms | 408 ms | 499 ms | 2 MB | 4 MB |

`single` and `tree` gain most from one difference: a coroutine that nobody has begun when it is waited for runs as a plain call. Go needs less memory for `many` when the goroutines write into one list and share a `sync.WaitGroup`: 24 MB. It also takes the processor away from a goroutine that computes for long, which Saru does not. With much room in the channel the two are equally fast, and Saru uses more processor time, because the sender and the receiver work on two processors that pass the channel back and forth.

## Servers against those of Go

`go run ./bench/net` compares servers that have a coroutine for each connection with [those of Go](net/go/main.go), which have a goroutine for each: one that sends back 64 bytes, and one that answers a small HTTP request, with `std::net::http` and `net/http`. The clients keep every connection busy with one request after another. These are the best of 3 runs with Go 1.27 on an Apple M4 that was also doing other work.

| Server | Connections | Saru | Go | Processor time in Saru | Go | Memory in Saru | Go |
| --- | --- | --- | --- | --- | --- | --- | --- |
| echo | 1 | 60000/s | 65000/s | 5.4 µs | 6.0 µs | 1.2 MB | 6.6 MB |
| echo | 100 | 220000/s | 203000/s | 14.4 µs | 18.1 µs | 1.8 MB | 8.4 MB |
| echo | 10000 | 91000/s | 93000/s | 9.1 µs | 18.6 µs | 12 MB | 85 MB |
| HTTP | 1 | 67000/s | 49000/s | 4.8 µs | 21.3 µs | 1.3 MB | 14 MB |
| HTTP | 100 | 212000/s | 173000/s | 17.2 µs | 26.9 µs | 2.0 MB | 19 MB |
| HTTP | 10000 | 74000/s | 67000/s | 14.4 µs | 29.5 µs | 25 MB | 326 MB |

The processor time for a request tells the servers apart better than the rate, because the clients run on the same machine and take most of it. For echo, and with 10000 connections, the rates differ by more from run to run than between the two languages, and either can be ahead.

## The standard library against that of Go

`go run ./bench/library` measures the modules of the library against the packages of Go that do the same, and names say which: `go run ./bench/library crypto compress/flate`. Both sides get the same input and have to come to the same result, except where a format leaves a choice, as compression does; there the table also shows how large the results are. A module that is behind is improved until it is not.
