// Command go runs the tasks of BVR-41, the suite of the language Blood, with the standard
// library of Go: basics TASK TIMES.
package main

import (
	"fmt"
	"os"
	"strconv"
	"time"
)

func main() {
	times, err := strconv.Atoi(os.Args[2])
	if err != nil {
		panic(err)
	}
	prepare, ok := tasks[os.Args[1]]
	if !ok {
		panic("there is no task " + os.Args[1])
	}
	task := prepare()
	for range times {
		start := time.Now()
		sum := task()
		took := time.Since(start)
		fmt.Printf("%016x %d\n", sum, took.Nanoseconds())
	}
}

// Each task makes its input first, which is not measured.
var tasks = map[string]func() func() uint64{
	"vec_sum_i64": func() func() uint64 { xs := makeWords(4_000_000); return func() uint64 { return total(xs) } },
	"bytes_eq": func() func() uint64 {
		a, b := makeBytes(8<<20), makeBytes(8<<20)
		return func() uint64 { return equal(a, b) }
	},
	"arena_alloc_20k": func() func() uint64 { return func() uint64 { return arena(20_000) } },
	"bitset_and": func() func() uint64 {
		a, b := makeBits(10_000_000, 0), makeBits(10_000_000, 999)
		return func() uint64 { return both(a, b) }
	},
	"vec_sort_str":       func() func() uint64 { return func() uint64 { return sortTexts(200) } },
	"vec_sort_u64":       func() func() uint64 { return func() uint64 { return sortNumbers(64) } },
	"bytes_push":         func() func() uint64 { return func() uint64 { return pushBytes(4_000_000) } },
	"vec_index_write":    func() func() uint64 { return func() uint64 { return replace(4_000_000) } },
	"vec_push_pop":       func() func() uint64 { return func() uint64 { return pushPop(4_000_000) } },
	"vec_push":           func() func() uint64 { return func() uint64 { return push(4_000_000) } },
	"closure_hof_chain":  func() func() uint64 { xs := makeChained(500_000); return func() uint64 { return chain(xs, 16384) } },
	"str_split_lines":    func() func() uint64 { s := makeText(4 << 20); return func() uint64 { return lines(s) } },
	"u64_to_str":         func() func() uint64 { xs := makeWords(4_000_000); return func() uint64 { return written(xs) } },
	"str_to_u64":         func() func() uint64 { xs := makeDecimals(200_000); return func() uint64 { return read(xs) } },
	"str_push":           func() func() uint64 { return func() uint64 { return pushText(1_000_000) } },
	"str_join":           func() func() uint64 { return func() uint64 { return join(200_000) } },
	"bytes_find_any":     func() func() uint64 { s := makeSource(8 << 20); return func() uint64 { return find(s) } },
	"utf8_validate_16mb": func() func() uint64 { s := makeUTF8(16 << 20); return func() uint64 { return valid(s, invalid) } },
	"f64_parse_and_fmt":  func() func() uint64 { xs := makeFloats(100_000); return func() uint64 { return floats(xs) } },
	"interner_100k":      func() func() uint64 { keys := makeKeys(100_000); return func() uint64 { return intern(keys) } },
	"map_u64_lookup":     func() func() uint64 { m := makeMap(200_000); return func() uint64 { return lookUp(m, 200_000) } },
	"map_str_insert":     func() func() uint64 { keys := makeKeys(100_000); return func() uint64 { return insert(keys) } },
	"map_count_words":    func() func() uint64 { return func() uint64 { return countWords(2_000_000) } },
	"map_insert_u64":     func() func() uint64 { return func() uint64 { return fill(1024) } },
	"hashmap":            func() func() uint64 { return func() uint64 { return mixed(262_144) } },
	"nested_map_vec_mut": func() func() uint64 { keys := makeSymbols(2000); return func() uint64 { return group(keys, 200_000) } },
	"hex_encode":         func() func() uint64 { b := makeBytes(2 << 20); return func() uint64 { return encode(b) } },
	"hex_decode": func() func() uint64 {
		s := fmt.Sprintf("%x", makeBytes(2<<20))
		return func() uint64 { return decode(s) }
	},
	"json_parse":        func() func() uint64 { b := makeJSON(20_000); return func() uint64 { return parseJSON(b) } },
	"wire_varint_codec": func() func() uint64 { rs, b := makeBatch(250_000); return func() uint64 { return wire(rs, b) } },
	"sha256_16mb":       func() func() uint64 { b := makeBytes(16 << 20); return func() uint64 { return hash(b) } },
	"heapsort":          func() func() uint64 { return func() uint64 { return heap(1 << 20) } },
	"nbody":             func() func() uint64 { return func() uint64 { return planets(2_000_000) } },
	"particles":         func() func() uint64 { return func() uint64 { return moveParticles(4096, 20_000) } },
	"ast_enum_fold": func() func() uint64 {
		ns, roots := makeForest(1000, 100)
		return func() uint64 { return evaluateAll(ns, roots, 4) }
	},
	"diff_10k":          func() func() uint64 { a, b := makeLines(10_000); return func() uint64 { return compare(a, b) } },
	"fails_propagate":   func() func() uint64 { return func() uint64 { return failing(200_000) } },
	"service_dispatch":  func() func() uint64 { return func() uint64 { return score(2_000_000) } },
	"alloc_churn_mixed": func() func() uint64 { return func() uint64 { return churn(200_000) } },
}

const offset = 0xcbf29ce484222325

func mix(x uint64) uint64 {
	x = (x ^ x>>30) * 0xbf58476d1ce4e5b9
	x = (x ^ x>>27) * 0x94d049bb133111eb
	return x ^ x>>31
}

func fold(sum, x uint64) uint64 { return (sum ^ x) * 0x100000001b3 }

func absorb(sum, x uint64) uint64 { return mix(fold(sum, x)) }

func following(x uint64) uint64 { return x*6364136223846793005 + 1442695040888963407 }

func makeWords(n int) []uint64 {
	out := make([]uint64, n)
	for i := range out {
		out[i] = mix(uint64(i))
	}
	return out
}

func makeBytes(n int) []byte {
	out := make([]byte, n)
	for i := range out {
		out[i] = byte(mix(uint64(i)))
	}
	return out
}

func makeKeys(n int) []string {
	out := make([]string, n)
	for i := range out {
		out[i] = "k" + strconv.Itoa(i)
	}
	return out
}
