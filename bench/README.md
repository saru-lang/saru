# Speed against C++ and Rust

`go run ./bench` builds the same programs in C++ (`clang++ -O3 -mcpu=native`) and Rust (`rustc -C opt-level=3 -C target-cpu=native`), checks that all three give the same output, and prints this table. It needs both compilers. These are the fastest of 7 to 11 runs on an Apple M4 that was also doing other work. Inputs have 64 MB, but for `checksum` (256 MB) and the matrices (2 MB).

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
