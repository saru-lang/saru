package main

import (
	"bytes"
	"fmt"
	"io"
	"math/rand"
	"strconv"
	"strings"
)

// The languages in the order of the table.
const (
	saru = iota
	c
	cpp
	rust
	golang
	languages
)

var names = [languages]string{"Saru", "C", "C++", "Rust", "Go"}

// A program is given an input file or a number, and does the same work in each
// language. Each language has its directory in bench/programs/NAME.
type program struct {
	name    string
	dir, fn string // of the one in Saru
	rivals  []int

	input func(r *rand.Rand, w *bytes.Buffer, size int)

	// n is what the program is given if it reads no input, and few is what it
	// is given where only its instructions are counted.
	n, few int

	// coroutines says that the program in Go is one of bench/coroutines/go,
	// which is told its name first.
	coroutines bool
}

type group struct {
	name     string
	programs []program
	// watched programs do not count for the comparison: they are so small, and so
	// close to what the compiler was made fast for, that they say little about
	// others. They are here to notice when they get slower.
	watched bool
}

var (
	all    = []int{c, cpp, rust, golang}
	most   = []int{cpp, rust, golang}
	onlyGo = []int{golang}
)

var groups = []group{
	{name: "compute", programs: []program{
		{name: "nbody", rivals: all, n: 5000000, few: 100000},
		{name: "spectral", rivals: all, n: 2500, few: 300},
		{name: "fannkuch", rivals: all, n: 10, few: 8},
		{name: "mandelbrot", rivals: all, n: 2000, few: 300},
		{name: "matrix", dir: "examples/matrix", fn: "product", rivals: all, input: matrices},
	}},
	{name: "memory", programs: []program{
		{name: "trees", rivals: most, n: 20, few: 14},
		{name: "table", rivals: most, n: 10000000, few: 500000},
		{name: "sort", rivals: most, n: 5000000, few: 100000},
		{name: "paths", rivals: most, n: 500000, few: 20000},
	}},
	{name: "text", programs: []program{
		{name: "words", dir: "examples/words", rivals: most, input: prose},
		{name: "json", dir: "examples/json", fn: "compact", rivals: most, input: records},
	}},
	{name: "business", programs: []program{
		{name: "ledger", dir: "examples/ledger", rivals: most, input: transfers},
		{name: "shop", dir: "examples/shop", rivals: most, input: requests},
	}},
	{name: "concurrency", programs: []program{
		{name: "matrix-all", dir: "examples/matrix", fn: "productByAll", rivals: most, input: matrices},
		{name: "tree", dir: "bench/coroutines/saru", rivals: onlyGo, n: 32, coroutines: true},
		{name: "pool", dir: "bench/coroutines/saru", rivals: onlyGo, n: 100000, coroutines: true},
	}},
	{name: "watched", watched: true, programs: []program{
		{name: "checksum", rivals: most, input: noise},
		{name: "rle", dir: "examples/rle", fn: "encode", rivals: most, input: runs},
	}},
}

// workers is the second number that pool is given.
const workers = "10"

func (p program) source() (dir, fn string) {
	dir, fn = p.dir, p.fn
	if dir == "" {
		dir = "bench/programs/" + p.name + "/saru"
	}
	if fn == "" {
		fn = p.name
	}
	return dir, fn
}

// arguments are those of the program in the given language.
func (p program) arguments(language int, input string) []string {
	if p.input != nil {
		return []string{input}
	}
	args := []string{strconv.Itoa(p.n)}
	if p.name == "pool" {
		args = append(args, workers)
	}
	if p.coroutines && language == golang {
		args = append([]string{p.name}, args...)
	}
	return args
}

func noise(r *rand.Rand, w *bytes.Buffer, size int) { io.CopyN(w, r, 4*int64(size)) }

func matrices(r *rand.Rand, w *bytes.Buffer, _ int) { io.CopyN(w, r, 2<<20) }

func runs(r *rand.Rand, w *bytes.Buffer, size int) {
	for w.Len() < size {
		w.Write(bytes.Repeat([]byte{byte(r.Intn(256))}, 1+int(r.ExpFloat64()*12)))
	}
}

func prose(r *rand.Rand, w *bytes.Buffer, size int) {
	words := make([]string, 50000)
	for i := range words {
		b := make([]byte, 2+r.Intn(9))
		for k := range b {
			b[k] = byte('a' + r.Intn(26))
		}
		if words[i] = string(b); r.Intn(8) == 0 {
			words[i] = strings.ToUpper(words[i][:1]) + words[i][1:]
		}
	}
	z := rand.NewZipf(r, 1.1, 4, uint64(len(words)-1))
	for w.Len() < size {
		w.WriteString(words[z.Uint64()])
		w.WriteString([]string{" ", " ", " ", " ", ", ", ".\n"}[r.Intn(6)])
	}
}

func transfers(r *rand.Rand, w *bytes.Buffer, size int) {
	const accounts = 20000
	for i := range accounts {
		fmt.Fprintf(w, "%d,%d\n", 7*i+1, r.Intn(1000000))
	}
	for w.Len() < size {
		fmt.Fprintf(w, "%d,%d,%d\n", 7*r.Intn(accounts)+1, 7*r.Intn(accounts)+1, r.Intn(1000))
	}
}

func requests(r *rand.Rand, w *bytes.Buffer, size int) {
	const customers, products = 100000, 10000
	for i := range customers {
		fmt.Fprintf(w, "customer,%d,%d\n", 7*i+1, r.Intn(1000000))
	}
	for i := range products {
		fmt.Fprintf(w, "product,%d,%d,%d\n", 7*i+1, r.Intn(100), r.Intn(1000000))
	}
	for n := 1; w.Len() < size; n++ {
		if r.Intn(5) == 0 {
			fmt.Fprintf(w, "refund,%d\n", r.Intn(n))
			continue
		}
		fmt.Fprintf(w, "order,%d", 7*r.Intn(customers)+1)
		for range 1 + r.Intn(4) {
			fmt.Fprintf(w, ",%d,%d", 7*r.Intn(products)+1, 1+r.Intn(20))
		}
		w.WriteString("\n")
	}
}

func records(r *rand.Rand, w *bytes.Buffer, size int) {
	w.WriteString("[")
	for i := 0; w.Len() < size; i++ {
		if i > 0 {
			w.WriteString(",")
		}
		fmt.Fprintf(w, "\n  {\n    \"id\": %d,\n    \"name\": \"user %d\",\n    \"score\": %.4f,\n    \"active\": %t,\n    \"tags\": [\"a%d\", \"b\\n%d\", null],\n    \"at\": {\"x\": %d, \"y\": -%de3}\n  }",
			i, r.Intn(1e6), r.Float64()*100, r.Intn(2) == 0, r.Intn(100), r.Intn(100), r.Intn(1e6), r.Intn(100))
	}
	w.WriteString("\n]\n")
}
