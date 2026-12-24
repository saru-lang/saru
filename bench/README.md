# Benchmarks

## Programs against those in C, C++, Rust and Go

`go run ./bench [PROGRAM or GROUP...]` builds the same programs in all languages, checks that they give the same output, and prints this table. It needs `clang`, `rustc` and Go.

| Program | Saru | C | C++ | Rust | Go | Against the fastest | Memory | Smallest other |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `nbody` | 289 ms ± 0% | 156 ms ± 1% | 157 ms ± 1% | 192 ms ± 1% | 292 ms ± 3% | 0.54x, behind | 6 MB | 6 MB |
| `spectral` | 686 ms ± 1% | 33 ms ± 2% | 33 ms ± 3% | 32 ms ± 3% | 238 ms ± 1% | 0.05x, behind | 6 MB | 6 MB |
| `fannkuch` | 174 ms ± 1% | 133 ms ± 1% | 133 ms ± 1% | 127 ms ± 1% | 161 ms ± 1% | 0.73x, behind | 6 MB | 6 MB |
| `mandelbrot` | 200 ms ± 2% | 38 ms ± 2% | 38 ms ± 1% | 36 ms ± 4% | 170 ms ± 1% | 0.18x, behind | 6 MB | 6 MB |
| `matrix` | 92 ms ± 7% | 80 ms ± 3% | 80 ms ± 2% | 88 ms ± 3% | 152 ms ± 2% | 0.87x, behind | 18 MB | 20 MB |
| **compute** | | | | | | **0.31x** | | |
| `trees` | 115 ms ± 2% | | 43 ms ± 3% | 30 ms ± 2% | 39 ms ± 3% | 0.26x, behind | 96 MB | 18 MB |
| `table` | 608 ms ± 3% | | 298 ms ± 2% | 271 ms ± 4% | 327 ms ± 3% | 0.45x, behind | 32 MB | 28 MB |
| `sort` | 796 ms ± 1% | | 320 ms ± 1% | 77 ms ± 2% | 400 ms ± 0% | 0.10x, behind | 153 MB | 40 MB |
| `paths` | 256 ms ± 4% | | 190 ms ± 5% | 175 ms ± 6% | 222 ms ± 5% | 0.68x, behind | 39 MB | 25 MB |
| **memory** | | | | | | **0.30x** | | |
| `words` | 189 ms ± 7% | | 168 ms ± 5% | 163 ms ± 7% | 241 ms ± 9% | 0.86x, behind | 68 MB | 69 MB |
| `json` | 122 ms ± 1% | | 76 ms ± 3% | 80 ms ± 3% | 105 ms ± 2% | 0.62x, behind | 110 MB | 112 MB |
| **text** | | | | | | **0.73x** | | |
| `ledger` | 110 ms ± 3% | | 109 ms ± 2% | 112 ms ± 4% | 169 ms ± 2% | 0.99x | 65 MB | 67 MB |
| `shop` | 542 ms ± 7% | | 557 ms ± 4% | 461 ms ± 8% | 668 ms ± 3% | 0.85x, behind | 188 MB | 189 MB |
| **business** | | | | | | **0.92x** | | |
| `matrix-all` | 30 ms ± 3% | | 26 ms ± 6% | 32 ms ± 6% | 50 ms ± 9% | 0.87x, behind | 18 MB | 20 MB |
| `tree` | 27 ms ± 11% | | | | 1629 ms ± 5% | 60.36x | 6 MB | 271 MB |
| `pool` | 122 ms ± 10% | | | | 163 ms ± 6% | 1.34x | 6 MB | 6 MB |
| **concurrency** | | | | | | **4.12x** | | |
| `checksum` | 21 ms ± 4% | | 34 ms ± 4% | 32 ms ± 3% | 91 ms ± 4% | 1.54x | 256 MB | 258 MB |
| `rle` | 29 ms ± 3% | | 27 ms ± 4% | 29 ms ± 4% | 77 ms ± 4% | 0.91x, behind | 74 MB | 76 MB |

These are the medians of 15 runs at commit 8679b14 on a virtual machine with 4 processors of an AMD EPYC that it shares with others, with clang 19.1, rustc 1.94 and Go 1.27. Its runs differ too much for `-save`, so differences of less than a tenth say nothing.

Saru is behind in computing and in memory, by far in `spectral`, `mandelbrot`, `sort` and `trees`. The programs in Saru are written plainly, while those of the others are laid out for speed, so this is the gap between the programs and not only between the compilers.

The aim is that in every group the geometric mean is above 1, that no program is below 0.95x, and that none needs more than 1.1 times the memory of the smallest rival. Programs that miss the aim stay in the table and say so.

The ratio is to the fastest rival for each program, so a mean of 1 is more than to be as fast as any one of the languages. The mean of `concurrency` says little by itself, because `tree` decides it: Saru runs a task that nobody has begun as a plain call. `checksum` and `rle` belong to no group. The compiler was made fast for just such loops, so they are there to notice when they get slower.

### How the programs are compared

- The other languages have the fastest version that we know. All versions of a program do the same steps on data of the same kind, but each may lay out its data and loops as is best for its compiler, and may replace a container of its library by a faster one made for the program. A faster version is welcome, and a version in Saru that loses is improved in the compiler, the library or its own code, never by leaving a rival slow.
- No version uses hand-written vector code or packages. A specialised library can win by more: on a JSON file of 600 MB, the `minify` function of simdjson, which does not check the structure of the file, takes 0.15 s where `json` takes 0.46 s.
- `sort` compares the sorting functions of the libraries, and `tree` and `pool` the tasks of Saru with goroutines.
- The others are built at their highest optimisation level for the processor at hand. `-cpu x86-64-v3` builds them for that processor, the oldest that programs of Saru for x86-64 run on.
- The languages take turns, and the median of the runs counts. Beside it stands half of the distance between the quartiles. Memory is the most that a program had at once; Linux does not show less than the 6 MB of the process that starts it.
- C is there only for computing, because the other programs need containers that its library does not have.
- The compiler and the standard library may not treat a program here in a special way. An optimisation has to be described without naming the program that it helps.

### When to run them

`go test ./bench` belongs to every change. It counts the instructions of the programs in Saru, which a busy machine does not alter much, and fails when a program needs more than its limit in [main_test.go](main_test.go). A change that makes a program faster lowers the limit.

`go run ./bench -save` is for the end of each round of work on the compiler or the library. It compares the results with the last ones of the same machine and compilers, fails when a program became more than 3% slower beside its rivals than the noise explains, and adds a line to the file of the machine in `bench/results`. It refuses to save when the machine is too busy to measure on. New versions of the other compilers start a new comparison.

`sh bench/hardware.sh` does the same for a release on a Linux machine with an x86-64 processor, and checks for races there.

### Adding a program

A program is a directory in [programs](programs) with one directory for each language: `saru`, `c`, `cpp`, `rust` and `go`. The last four have a `main` file, and what several programs of a language need is in [programs/shared](programs/shared). A program without `saru` is also an example, and its Saru version is in [examples](../examples). Each has a line in [programs.go](programs.go). It reads a file or takes a number, and prints a result that is wrong if any part of the work was left out.

## The shop as a service, against C++ and Rust

`go run ./bench/serve` compares the shop as an HTTP service with C++ and Rust servers of the same design: one thread, and a log that is synced once for all requests that came in together. It counts the processor time for each request. These results are from an Apple M4 that was also doing other work, where they change by a tenth from run to run.

| Requests | Saru | C++ | Rust | Speed against the faster | Saru | C++ | Rust |
| --- | --- | --- | --- | --- | --- | --- | --- |
| look, one at a time | 4.12 µs | 4.17 µs | 5.78 µs | 1.01x | 1 MB | 1 MB | 1 MB |
| look, 32 at a time | 0.37 µs | 0.44 µs | 0.71 µs | 1.19x | 1 MB | 1 MB | 2 MB |
| order, one at a time | 8.38 µs | 7.43 µs | 8.45 µs | 0.89x | 3 MB | 5 MB | 3 MB |
| order, 32 at a time | 2.00 µs | 2.51 µs | 2.48 µs | 1.24x | 11 MB | 18 MB | 9 MB |

## Tasks and channels against those of Go

`go run ./bench/tasks` does the same work with [tasks](tasks/saru/tasks.sa) and with [goroutines](tasks/go/main.go) that answer over a channel, and then sends messages through [channels](tasks/saru/channels.sa) of [both](tasks/go/channels.go). These are the best of 9 runs with Go 1.27 on an Apple M4.

| Tasks | Saru | Go | Processor time in Saru | Go | Memory in Saru | Go |
| --- | --- | --- | --- | --- | --- | --- |
| `single 1000000`, each waited for at once | 15 ms | 222 ms | 26 ms | 326 ms | 1 MB | 10 MB |
| `many 1000000`, all started first | 19 ms | 175 ms | 32 ms | 515 ms | 70 MB | 146 MB |
| `tree 32`, tasks that start tasks | 8 ms | 577 ms | 55 ms | 4505 ms | 2 MB | 226 MB |
| `chain 100000`, each waits for the next | 6 ms | 104 ms | 6 ms | 268 ms | 16 MB | 277 MB |
| `naps 100000`, all sleep for 500 ms | 537 ms | 554 ms | 51 ms | 274 ms | 89 MB | 280 MB |
| `pingPong 1000000`, a message there and back | 68 ms | 183 ms | 134 ms | 259 ms | 1 MB | 4 MB |
| `flow 3000000 0`, from one task to another | 104 ms | 265 ms | 207 ms | 370 ms | 1 MB | 4 MB |
| `flow 3000000 1`, with room for one | 77 ms | 209 ms | 151 ms | 290 ms | 1 MB | 4 MB |
| `flow 3000000 128`, with room for 128 | 71 ms | 76 ms | 141 ms | 99 ms | 1 MB | 4 MB |
| `gather 10000 100`, from each of 100 tasks to one | 120 ms | 245 ms | 354 ms | 802 ms | 1 MB | 4 MB |
| `pipe 1000 1000`, through 1000 tasks in a row | 25 ms | 41 ms | 118 ms | 385 ms | 3 MB | 7 MB |
| `pool 100000 10`, jobs for 10 workers | 71 ms | 101 ms | 408 ms | 499 ms | 2 MB | 4 MB |

`single` and `tree` gain most from one difference: a task that nobody has begun when it is waited for runs as a plain call. Go needs less memory for `many` when the goroutines write into one list and share a `sync.WaitGroup`: 24 MB. It also takes the processor away from a goroutine that computes for long, which Saru does not. With much room in the channel the two are equally fast, and Saru uses more processor time, because the sender and the receiver work on two processors that pass the channel back and forth.

## Servers against those of Go

`go run ./bench/net` compares servers that have a task for each connection with [those of Go](net/go/main.go), which have a goroutine for each: one that sends back 64 bytes, and one that answers a small HTTP request, with `std.net.http` and `net/http`. The clients keep every connection busy with one request after another. These are the best of 3 runs with Go 1.27 on an Apple M4 that was also doing other work.

| Server | Connections | Saru | Go | Processor time in Saru | Go | Memory in Saru | Go |
| --- | --- | --- | --- | --- | --- | --- | --- |
| echo | 1 | 60000/s | 65000/s | 5.4 µs | 6.0 µs | 1.2 MB | 6.6 MB |
| echo | 100 | 220000/s | 203000/s | 14.4 µs | 18.1 µs | 1.8 MB | 8.4 MB |
| echo | 10000 | 91000/s | 93000/s | 9.1 µs | 18.6 µs | 12 MB | 85 MB |
| HTTP | 1 | 67000/s | 49000/s | 4.8 µs | 21.3 µs | 1.3 MB | 14 MB |
| HTTP | 100 | 212000/s | 173000/s | 17.2 µs | 26.9 µs | 2.0 MB | 19 MB |
| HTTP | 10000 | 74000/s | 67000/s | 14.4 µs | 29.5 µs | 25 MB | 326 MB |

The processor time for a request tells the servers apart better than the rate, because the clients run on the same machine and take most of it. For echo, and with 10000 connections, the rates differ by more from run to run than between the two languages, and either can be ahead.
