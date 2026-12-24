# Benchmarks

## Speed against C++ and Rust

`go run ./bench` builds the same programs in C++ (`clang++ -O3 -mcpu=native`) and Rust (`rustc -C opt-level=3 -C target-cpu=native`), checks that all three give the same output, and prints this table. It needs both compilers. `-cpu x86-64-v3` compares for that processor, the oldest that programs of Saru for x86-64 run on, in place of the one at hand. These are the fastest of 7 to 11 runs on an Apple M4 that was also doing other work. Inputs have 64 MB, but for `checksum` (256 MB) and the matrices (2 MB).

| Program | Saru | C++ | Rust | Speed against the faster | Saru | C++ | Rust |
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

| Requests | Saru | C++ | Rust | Speed against the faster | Saru | C++ | Rust |
| --- | --- | --- | --- | --- | --- | --- | --- |
| look, one at a time | 3.88 µs | 4.40 µs | 4.82 µs | 1.14x | 1 MB | 2 MB | 1 MB |
| look, 32 at a time | 0.28 µs | 0.36 µs | 0.52 µs | 1.28x | 1 MB | 2 MB | 1 MB |
| order, one at a time | 6.80 µs | 8.05 µs | 7.74 µs | 1.14x | 3 MB | 5 MB | 3 MB |
| order, 32 at a time | 2.40 µs | 2.75 µs | 2.68 µs | 1.12x | 9 MB | 18 MB | 10 MB |

The other programs use their standard libraries and no hand-written vector code. A specialised library can still win: on a JSON file of 600 MB, the `minify` function of simdjson, which does not check the structure of the file, takes 0.15 s where `json` takes 0.46 s.

## Tasks and channels against those of Go

`go run ./bench/tasks` does the same work with [tasks](tasks/tasks.sa) and with [goroutines](tasks/goroutines/main.go) that answer over a channel, and then sends messages through [channels](tasks/channels.sa) of [both](tasks/goroutines/channels.go). These are the best of 9 runs with Go 1.27 on an Apple M4.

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

`go run ./bench/net` compares servers that have a task for each connection with [those of Go](net/goservers/main.go), which have a goroutine for each: one that sends back 64 bytes, and one that answers a small HTTP request, with `std.net.http` and `net/http`. The clients keep every connection busy with one request after another. These are the best of 3 runs with Go 1.27 on an Apple M4 that was also doing other work.

| Server | Connections | Saru | Go | Processor time in Saru | Go | Memory in Saru | Go |
| --- | --- | --- | --- | --- | --- | --- | --- |
| echo | 1 | 60000/s | 65000/s | 5.4 µs | 6.0 µs | 1.2 MB | 6.6 MB |
| echo | 100 | 220000/s | 203000/s | 14.4 µs | 18.1 µs | 1.8 MB | 8.4 MB |
| echo | 10000 | 91000/s | 93000/s | 9.1 µs | 18.6 µs | 12 MB | 85 MB |
| HTTP | 1 | 67000/s | 49000/s | 4.8 µs | 21.3 µs | 1.3 MB | 14 MB |
| HTTP | 100 | 212000/s | 173000/s | 17.2 µs | 26.9 µs | 2.0 MB | 19 MB |
| HTTP | 10000 | 74000/s | 67000/s | 14.4 µs | 29.5 µs | 25 MB | 326 MB |

The processor time for a request tells the servers apart better than the rate, because the clients run on the same machine and take most of it. For echo, and with 10000 connections, the rates differ by more from run to run than between the two languages, and either can be ahead.
