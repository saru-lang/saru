# Benchmarks

## Everyday programs

This section shows how fast programs are that one writes every day with the standard library, and [the next one](#programs-against-those-in-c-c-rust-and-go) shows the best that the compiler can do, against the fastest version that we know in each language.

`go run ./bench/everyday [NAME...]` builds [the programs](everyday), checks that all versions of one give the same output, and prints the tables. It needs Go, and leaves out what else is not installed: `brew install ripgrep jq jaq mawk coreutils nlohmann-json libpng jpeg-turbo pkgconf`, `clang` and Rust. The first run loads JSON files and the Silesia corpus into the cache of the user.

### Against well-known tools

The data of the first table are those of [the command line suite of Blood](https://github.com/anomalyco/blood). Each program in Saru is a small one with the modules of the library, and does only what the task asks, while the tools can do far more.

| Task | What it does | Saru | The tools | Against the fastest | Memory | Smallest other |
| --- | --- | --- | --- | --- | --- | --- |
| `word` | lines with a word, in 50 MB, 4 times | 105 ms ± 2% (0.76 G) | ripgrep 37 ms ± 4% (0.33 G) | 0.35x, behind | 57 MB | 3 MB |
| `expression` | lines that match `svc-(0[0-9]\|1[0-5]).*ms=[89][0-9]{2}`, in 5 MB, a tenth of the log | 1485 ms ± 1% (37.74 G) | ripgrep 7 ms ± 0% (0.06 G) | 0.0045x, behind | 12 MB | 4 MB |
| `files` | lines with a word, in each of 10,000 files | 107 ms ± 2% (1.96 G) | ripgrep 115 ms ± 2% (2.09 G) | 1.08x | 1 MB | 3 MB |
| `levels` | `.level` of 100,000 records, twice | 64 ms ± 2% (1.39 G) | jq 460 ms ± 1% (9.96 G), jaq 378 ms ± 2% (4.18 G) | 5.92x | 33 MB | 2 MB |
| `failures` | `select(.status >= 400) \| {id, level, ms}` of them, twice | 67 ms ± 1% (1.47 G) | jq 532 ms ± 1% (11.52 G), jaq 329 ms ± 0% (5.50 G) | 4.90x | 32 MB | 2 MB |
| `broken` | `.[] \| select(.status >= 500) \| .id` of one array of 15 MB, twice | 90 ms ± 0% (1.41 G) | jq 460 ms ± 1% (9.50 G), jaq 283 ms ± 1% (4.86 G) | 3.14x | 157 MB | 148 MB |
| `tabs` | the sum of a column of 500,000 rows of TSV, 4 times | 104 ms ± 9% (1.08 G) | mawk 348 ms ± 15% (4.15 G), awk 2079 ms ± 23% (25.97 G) | 3.34x | 35 MB | 1 MB |
| `commas` | the same of CSV, twice | 178 ms ± 4% (1.25 G) | mawk 240 ms ± 4% (2.27 G), awk 1299 ms ± 9% (13.10 G) | 1.35x | 141 MB | 1 MB |
| `lines` | `wc -l` of 50 MB, 10 times | 84 ms ± 5% (0.47 G) | GNU wc 140 ms ± 6% (0.86 G), wc 701 ms ± 5% (4.65 G) | 1.67x | 49 MB | 1 MB |
| `words` | `wc -w` of 500,000 rows, 10 times | 134 ms ± 3% (1.01 G) | GNU wc 449 ms ± 4% (2.96 G), wc 495 ms ± 8% (6.35 G) | 3.35x | 58 MB | 1 MB |
| `sort` | 500,000 lines, 50 MB, sorted | 200 ms ± 13% (0.96 G) | GNU sort 306 ms ± 10% (1.31 G), sort 442 ms ± 11% (2.42 G) | 1.53x | 105 MB | 72 MB |
| `numbers` | 2,000,000 numbers, sorted | 117 ms ± 7% (1.08 G) | GNU sort 1347 ms ± 4% (12.43 G), sort 1588 ms ± 3% (13.85 G) | 11.50x | 69 MB | 105 MB |
| `digest` | SHA-256 of 50 MB, 4 times | 95 ms ± 0% (0.53 G) | GNU sha256sum 389 ms ± 0% (6.43 G), sha256sum 93 ms ± 0% (0.72 G) | 0.98x | 97 MB | 1 MB |

### Against Go, Rust and C++

| Task | What it does | Saru | Go | Rust | C++ | Against the fastest | Memory | Smallest other |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `twitter` | twitter.json into types and back, 60 times | 202 ms ± 3% (1.38 G) | 326 ms ± 6% (2.96 G) | 138 ms ± 5% (1.14 G) | 1019 ms ± 4% (7.94 G) | 0.68x, behind | 6 MB | 12 MB |
| `canada` | canada.json, all floats, 10 times | 326 ms ± 10% (3.11 G) | 374 ms ± 6% (4.26 G) | 131 ms ± 8% (1.40 G) | 829 ms ± 11% (9.06 G) | 0.40x, behind | 22 MB | 28 MB |
| `catalog` | citm_catalog.json, 40 times | 144 ms ± 5% (1.74 G) | 292 ms ± 4% (3.58 G) | 115 ms ± 4% (1.50 G) | 927 ms ± 3% (10.04 G) | 0.80x, behind | 8 MB | 15 MB |
| `regions` | 1,000,000 rows of CSV, added up by region | 129 ms ± 4% (1.44 G) | 195 ms ± 3% (2.07 G) | 147 ms ± 3% (1.86 G) | 415 ms ± 3% (4.86 G) | 1.14x | 1 MB | 1 MB |
| `stations` | 10,000,000 of the billion rows | 711 ms ± 3% (5.34 G) | 931 ms ± 4% (8.00 G) | 840 ms ± 3% (7.09 G) | 1541 ms ± 4% (16.04 G) | 1.18x | 1 MB | 1 MB |
| `search` | the task `expression` of above, also in 5 MB | 1485 ms ± 0% (37.74 G) | 20 ms ± 0% (0.50 G) | 7 ms ± 1% (0.09 G) | 570 ms ± 1% (16.89 G) | 0.0048x, behind | 12 MB | 1 MB |
| `deflate` | two files of Silesia, 16 MB, into zlib streams, at the level that comes nearest in size: 4 in Go, 3 in Rust and C++ | 85 ms ± 2% (1.09 G), 4.97 MB | 110 ms ± 1% (1.25 G), 5.03 MB | 117 ms ± 0% (1.54 G), 4.81 MB | 182 ms ± 0% (1.76 G), 5.01 MB | 1.29x | 39 MB | 16 MB |
| `inflate` | zlib streams of four, 47 MB | 177 ms ± 6% (1.18 G) | 319 ms ± 3% (2.17 G) | 221 ms ± 7% (0.96 G) | 160 ms ± 6% (0.84 G) | 0.90x, behind | 45 MB | 15 MB |
| `read-png` | a picture of 6 megapixels from PNG | 110 ms ± 3% (1.50 G) | 160 ms ± 2% (2.27 G) | 52 ms ± 4% (0.57 G) | 82 ms ± 1% (0.77 G) | 0.47x, behind | 95 MB | 51 MB |
| `write-png` | and into PNG, with the setting that comes nearest in size: the default in Go and Rust, level 4 in C++ | 296 ms ± 4% (5.07 G), 9.71 MB | 594 ms ± 2% (5.93 G), 10.41 MB | 36 ms ± 1% (0.58 G), 12.07 MB | 831 ms ± 2% (10.21 G), 11.37 MB | 0.12x, behind | 115 MB | 30 MB |
| `read-jpeg` | the same from JPEG | 35 ms ± 6% (0.78 G) | 48 ms ± 4% (1.10 G) | 16 ms ± 6% (0.15 G) | 17 ms ± 4% (0.14 G) | 0.47x, behind | 35 MB | 26 MB |
| `write-jpeg` | and into JPEG, quality 85; Rust cannot halve the resolution of the colors as the others do | 79 ms ± 1% (1.08 G), 0.46 MB | 128 ms ± 4% (2.45 G), 0.46 MB | 42 ms ± 1% (0.86 G), 0.58 MB | 66 ms ± 1% (0.83 G), 0.46 MB | 0.53x, behind | 49 MB | 44 MB |
| `etl` | 200 pages of JSON and 200,000 rows of CSV, joined, into CSV and JSON | 266 ms ± 6% (2.50 G) | 435 ms ± 8% (4.58 G) | 490 ms ± 7% (5.28 G) | 1215 ms ± 4% (14.33 G) | 1.64x | 177 MB | 87 MB |

### Servers that answer with JSON

| Connections | Server | Processor time of a request | Requests | Memory |
| --- | --- | --- | --- | --- |
| 1 | Saru | 4.9 µs | 77174/s | 1.4 MB |
| 1 | Go | 19.2 µs | 51451/s | 16.3 MB |
| 1 | Rust | 7.1 µs | 63546/s | 2.1 MB |
| 100 | Saru | 17.3 µs | 202345/s | 3.6 MB |
| 100 | Go | 27.4 µs | 166968/s | 19.5 MB |
| 100 | Rust | 18.6 µs | 190825/s | 8.3 MB |

These are the best of 5 runs of 2 seconds by the processor time. The servers may use all processors, and the clients run on the same machine. The server in Rust is made with axum.

### How they are measured

These are the medians of 9 runs by turns on an Apple M4 with macOS 15.8, with ripgrep 15.2, jq 1.8.2, jaq 3.2.0, mawk 1.3.4, GNU coreutils 9.11, Go 1.27.5, rustc 1.94.1 and Apple clang 17. All rows but those of the regular expressions, `files`, the three of jq, `digest`, `inflate`, `deflate` and the pictures are the medians of 15 later runs, after changes to the library. Other work slowed the machine down then, and also when `inflate` was measured, so the times of these rows compare with each other and not with those of the rest, and the instructions say more than they do.

- The number in brackets is that of the instructions, in billions, and behind it stands the size of the output where that differs. A small file is given several times, so that a run is long enough to be measured. The two tasks with a regular expression read only a tenth of the log, because Saru would need 18 seconds for all of it, so there most of the time of ripgrep and Rust is that of starting.
- Each program is written as one writes it in its language: with its library, and with the packages that most people take where it has none. Those are `serde_json`, `csv`, `regex`, `flate2`, `image` and `chrono` in Rust, and nlohmann/json, zlib, libpng and libjpeg-turbo in C++. C++ has no package for CSV that most people take, so its programs cut the lines themselves. All are built at the highest optimisation level for the processor at hand.
- No version is tuned for its task, but the compression levels are chosen so that the outputs come near in size. Where the library of Saru lacks something or is slow, the table shows it.
- All programs use one thread, but the garbage collector of Go may use more.
- Some outputs are not equal to the byte. JSON may have its members in another order, leave out those that are `null`, and differ in the last digit of a float, since `serde_json` reads floats faster and not exactly by default. Compressed files and PNG files have to hold the same data. Pictures from JPEG may differ by 1 of 255 in the mean. ripgrep names the files of a directory in another order.

## Small everyday tasks, against Rust, Go and C++

`go run ./bench/basics [TASK...]` runs the small steps that programs are made of, each written as one writes it every day with the library of its language: `Map`, `HashMap`, `map` and `std::unordered_map`, the `sort` of each, numbers to text and back. They are those of [BVR-41](https://github.com/anomalyco/blood), the suite of the language Blood, whose names and checksums they keep. It takes about two minutes, and the count of instructions needs macOS.

| Task | Saru | Rust | Go | C++ | Against the fastest | Million instructions: Saru | Rust | Go | C++ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `map_insert_u64` | 39 ms ± 5% | 226 ms ± 3% | 316 ms ± 3% | 307 ms ± 4% | 5.85x | 297.1 | 1565.2 | 2527.9 | 4200.0 |
| `bytes_find_any` | 29 ms ± 6% | 118 ms ± 3% | 118 ms ± 3% | 112 ms ± 2% | 3.83x | 240.4 | 478.2 | 566.4 | 477.4 |
| `alloc_churn_mixed` | 33 ms ± 4% | 86 ms ± 8% | 81 ms ± 23% | 109 ms ± 13% | 2.44x | 328.6 | 855.8 | 632.8 | 1006.6 |
| `hashmap` | 9.4 ms ± 32% | 21 ms ± 12% | 29 ms ± 4% | 55 ms ± 5% | 2.21x | 47.3 | 149.5 | 227.3 | 314.7 |
| `vec_push` | 3.2 ms ± 7% | 6.8 ms ± 8% | 19 ms ± 6% | 6.2 ms ± 5% | 1.94x | 16.2 | 52.3 | 152.6 | 51.6 |
| `hex_encode` | 2.3 ms ± 21% | 4.7 ms ± 17% | 4.0 ms ± 10% | 4.4 ms ± 19% | 1.74x | 38.3 | 67.0 | 41.2 | 52.6 |
| `interner_100k` | 1.1 ms ± 56% | 1.8 ms ± 17% | 5.9 ms ± 31% | 14 ms ± 6% | 1.66x | 11.3 | 15.0 | 45.1 | 111.8 |
| `json_parse` | 4.2 ms ± 8% | 15 ms ± 4% | 40 ms ± 8% | 6.9 ms ± 5% | 1.64x | 53.5 | 191.5 | 486.3 | 90.1 |
| `nested_map_vec_mut` | 7.5 ms ± 8% | 11 ms ± 2% | 21 ms ± 3% | 17 ms ± 3% | 1.51x | 53.6 | 70.2 | 110.9 | 60.4 |
| `utf8_validate_16mb` | 10 ms ± 3% | 16 ms ± 4% | 15 ms ± 3% | 15 ms ± 4% | 1.39x | 96.3 | 121.0 | 165.7 | 127.8 |
| `map_count_words` | 26 ms ± 22% | 43 ms ± 13% | 32 ms ± 7% | 41 ms ± 5% | 1.25x | 240.0 | 379.1 | 357.2 | 287.7 |
| `hex_decode` | 2.5 ms ± 11% | 3.5 ms ± 16% | 3.3 ms ± 17% | 3.1 ms ± 17% | 1.24x | 45.0 | 67.5 | 54.6 | 55.1 |
| `str_split_lines` | 2.0 ms ± 6% | 3.3 ms ± 7% | 2.4 ms ± 11% | 2.5 ms ± 11% | 1.20x | 10.9 | 19.6 | 10.5 | 9.0 |
| `str_join` | 26 ms ± 8% | 30 ms ± 7% | 42 ms ± 8% | 57 ms ± 6% | 1.15x | 240.0 | 231.1 | 299.3 | 592.2 |
| `ast_enum_fold` | 4.3 ms ± 7% | 4.9 ms ± 1% | 7.7 ms ± 7% | 5.5 ms ± 6% | 1.15x | 15.7 | 13.3 | 19.0 | 13.8 |
| `vec_push_pop` | 6.0 ms ± 11% | 11 ms ± 18% | 21 ms ± 9% | 6.9 ms ± 14% | 1.15x | 44.3 | 80.7 | 199.5 | 58.7 |
| `diff_10k` | 3.2 ms ± 29% | 5.2 ms ± 15% | 6.0 ms ± 7% | 3.6 ms ± 17% | 1.13x | 34.2 | 57.0 | 50.0 | 35.1 |
| `str_to_u64` | 4.0 ms ± 6% | 4.2 ms ± 3% | 6.6 ms ± 3% | 5.5 ms ± 7% | 1.06x | 25.5 | 23.8 | 63.9 | 45.1 |
| `fails_propagate` | 4.1 ms ± 8% | 4.2 ms ± 25% | 4.7 ms ± 18% | 4.1 ms ± 16% | 1.00x | 55.7 | 64.2 | 57.0 | 80.3 |
| `vec_sort_str` | 2.8 ms ± 12% | 5.9 ms ± 6% | 3.8 ms ± 6% | 2.8 ms ± 11% | 1.00x | 27.2 | 80.5 | 31.0 | 28.0 |
| `service_dispatch` | 10 ms ± 4% | 10 ms ± 2% | 10 ms ± 0% | 10 ms ± 1% | 1.00x | 46.0 | 18.0 | 80.2 | 18.0 |
| `sha256_16mb` | 8.5 ms ± 1% | 68 ms ± 3% | 8.5 ms ± 3% | 66 ms ± 7% | 0.99x | 26.0 | 806.6 | 27.2 | 781.9 |
| `arena_alloc_20k` | 575 µs ± 4% | 596 µs ± 3% | 599 µs ± 6% | 569 µs ± 2% | 0.99x | 1.6 | 1.2 | 2.0 | 1.1 |
| `wire_varint_codec` | 15 ms ± 4% | 15 ms ± 3% | 19 ms ± 3% | 20 ms ± 4% | 0.98x | 87.5 | 63.0 | 99.8 | 94.5 |
| `nbody` | 141 ms ± 5% | 124 ms ± 6% | 142 ms ± 5% | 135 ms ± 5% | 0.88x | 1544.2 | 803.9 | 1585.6 | 861.3 |
| `map_str_insert` | 5.3 ms ± 42% | 4.7 ms ± 19% | 8.1 ms ± 42% | 22 ms ± 17% | 0.88x | 40.8 | 40.7 | 58.5 | 133.5 |
| `f64_parse_and_fmt` | 9.1 ms ± 9% | 11 ms ± 5% | 12 ms ± 5% | 7.9 ms ± 5% | 0.87x | 91.1 | 107.7 | 132.3 | 73.3 |
| `vec_sort_u64` | 5.4 ms ± 8% | 4.3 ms ± 8% | 17 ms ± 2% | 12 ms ± 5% | 0.81x | 46.0 | 30.3 | 63.1 | 25.2 |
| `bytes_push` | 3.4 ms ± 1% | 3.3 ms ± 6% | 5.8 ms ± 10% | 2.5 ms ± 9% | 0.72x | 44.2 | 37.8 | 65.5 | 28.3 |
| `u64_to_str` | 179 ms ± 28% | 305 ms ± 15% | 157 ms ± 5% | 122 ms ± 21% | 0.68x | 1003.0 | 2741.7 | 1710.7 | 967.0 |
| `bytes_eq` | 721 µs ± 10% | 517 µs ± 20% | 499 µs ± 20% | 491 µs ± 22% | 0.68x | 7.4 | 4.3 | 2.0 | 4.3 |
| `heapsort` | 140 ms ± 2% | 105 ms ± 6% | 148 ms ± 3% | 94 ms ± 12% | 0.67x | 424.3 | 531.6 | 563.9 | 380.5 |
| `vec_index_write` | 2.5 ms ± 16% | 1.7 ms ± 7% | 2.4 ms ± 17% | 1.6 ms ± 7% | 0.67x | 32.0 | 24.0 | 40.1 | 24.0 |
| `str_push` | 1.4 ms ± 8% | 894 µs ± 8% | 1.2 ms ± 7% | 6.3 ms ± 2% | 0.62x | 16.0 | 12.0 | 16.2 | 68.1 |
| `particles` | 185 ms ± 17% | 198 ms ± 11% | 138 ms ± 8% | 97 ms ± 4% | 0.52x | 2868.4 | 1312.4 | 2377.8 | 1393.9 |
| `closure_hof_chain` | 2.5 ms ± 2% | 1.3 ms ± 0% | 1.5 ms ± 5% | 1.3 ms ± 3% | 0.51x | 17.6 | 4.5 | 10.5 | 5.3 |
| `bitset_and` | 288 µs ± 16% | 109 µs ± 12% | 325 µs ± 26% | 108 µs ± 23% | 0.38x | 2.9 | 0.9 | 3.6 | 0.9 |
| `vec_sum_i64` | 3.5 ms ± 7% | 1.1 ms ± 11% | 2.2 ms ± 8% | 965 µs ± 25% | 0.28x | 28.3 | 4.3 | 20.3 | 4.2 |
| `map_u64_lookup` | 1.4 ms ± 8% | 2.0 ms ± 25% | 2.4 ms ± 18% | 260 µs ± 11% | 0.19x | 7.8 | 15.6 | 23.0 | 3.8 |

| Saru against | Geometric mean |
| --- | --- |
| Rust | 1.33x |
| Go | 1.64x |
| C++ | 1.40x |
| Rust with -C overflow-checks=yes | 1.35x |
| the fastest for each task | 1.02x |

These are the medians of 5 rounds by turns, in each of which a program runs a task again and again for about 60 ms, with Saru after version 0.7.0 on an Apple M4 that did other work at the same time, so differences of less than a tenth say little and the instructions say more than the times. The compilers are rustc 1.94.1, Go 1.27.5 and Apple clang 17, each at its highest optimisation for this processor.

The suite has two tasks more, `blake3` and `zstd_decompress`, for which the library of Saru has nothing. The program in Rust is the one of Blood, except that `hashmap` has a `HashMap` in place of a table made by hand, and `interner_100k` and `map_count_words` use the `entry` of the map in place of two lookups. All four programs sort by hand in `heapsort` and compare texts by hand in `diff_10k`, because these tasks are about such code.

Some rows compare more than the languages:

- Rust and C++ have no hex, JSON, varints or SHA-256 in their libraries, and C++ does not check UTF-8, so there these are plain code. That code for JSON knows no escapes and notices few errors, while the libraries of Saru and Go read all of JSON. The libraries of both use the instructions of the processor for SHA-256.
- The hashes of `HashMap` and `map` hold against keys that are chosen to collide. `std::unordered_map` takes a number as its own hash, which makes `map_u64_lookup`, where the keys follow each other, a walk through memory.
- `nbody` rounds after each multiplication in all languages, which the checksum asks for. C++ gets a flag for it and Go conversions to `float64`.

Where Saru is behind, the profile shows these causes:

- Loops over numbers of 64 bits take them one at a time, where Rust and C++ take several with one instruction: `vec_sum_i64` and `bitset_and`.
- A record in a list is taken out as a whole and put back, with 35 instructions for each step of a particle, where C++ changes its fields in place with 17: `particles`.
- `filter` and `map` each make a list, where Rust and C++ pass one element on at a time: `closure_hof_chain`.
- Each `append` to a text is a call, which Rust has inline: `str_push`.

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
