// Command bench compares programs written in the language with C++ and Rust
// programs that do the same work: go run ./bench [NAME...]
//
// The other programs are written with care and built at the highest optimisation
// level, for this processor or the one that -cpu names. All must give the same
// output.
package main

import (
	"bytes"
	"crypto/sha256"
	"flag"
	"fmt"
	"io"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"syscall"
	"time"

	"github.com/saru-lang/saru/pkg/toolchain"
)

type task struct {
	name, dir, fn string
	input         func(r *rand.Rand, w *bytes.Buffer)
}

var tasks = []task{
	{"checksum", "bench/checksum", "checksum", noise},
	{"rle", "examples/rle", "encode", runs},
	{"words", "examples/words", "words", prose},
	{"ledger", "examples/ledger", "ledger", transfers},
	{"shop", "examples/shop", "shop", requests},
	{"json", "examples/json", "compact", records},
	{"matrix", "examples/matrix", "product", matrices},
	{"matrix-all", "examples/matrix", "productByAll", matrices}, // on all processors
}

var size int

func noise(r *rand.Rand, w *bytes.Buffer) { io.CopyN(w, r, 4*int64(size)) }

func matrices(r *rand.Rand, w *bytes.Buffer) { io.CopyN(w, r, 2<<20) }

func runs(r *rand.Rand, w *bytes.Buffer) {
	for w.Len() < size {
		w.Write(bytes.Repeat([]byte{byte(r.Intn(256))}, 1+int(r.ExpFloat64()*12)))
	}
}

func prose(r *rand.Rand, w *bytes.Buffer) {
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

func transfers(r *rand.Rand, w *bytes.Buffer) {
	const accounts = 20000
	for i := range accounts {
		fmt.Fprintf(w, "%d,%d\n", 7*i+1, r.Intn(1000000))
	}
	for w.Len() < size {
		fmt.Fprintf(w, "%d,%d,%d\n", 7*r.Intn(accounts)+1, 7*r.Intn(accounts)+1, r.Intn(1000))
	}
}

func requests(r *rand.Rand, w *bytes.Buffer) {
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

func records(r *rand.Rand, w *bytes.Buffer) {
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

type result struct {
	took   time.Duration
	memory int64
	sum    [32]byte
}

func run(exe, input string) result {
	h := sha256.New()
	c := exec.Command(exe, input)
	out, err := os.CreateTemp(filepath.Dir(exe), "out")
	must(err)
	defer os.Remove(out.Name())
	c.Stdout, c.Stderr = out, os.Stderr
	start := time.Now()
	if err := c.Run(); err != nil {
		must(fmt.Errorf("%s: %w", exe, err))
	}
	r := result{took: time.Since(start), memory: c.ProcessState.SysUsage().(*syscall.Rusage).Maxrss}
	if runtime.GOOS == "linux" {
		r.memory *= 1024
	}
	_, err = out.Seek(0, 0)
	must(err)
	_, err = io.Copy(h, out)
	must(err)
	h.Sum(r.sum[:0])
	return r
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "bench:", err)
		os.Exit(1)
	}
}

func command(name string, args ...string) {
	if out, err := exec.Command(name, args...).CombinedOutput(); err != nil {
		must(fmt.Errorf("%s: %w\n%s", name, err, out))
	}
}

func main() {
	times := flag.Int("n", 7, "how often each program runs; the fastest run counts")
	cpu := flag.String("cpu", "native", "the processor that the C++ and Rust programs are built for, such as x86-64-v3")
	mega := flag.Int("mb", 64, "how large the inputs are")
	flag.Parse()
	size = *mega << 20
	processor := "-mcpu=" + *cpu
	if runtime.GOARCH == "amd64" {
		processor = "-march=" + *cpu // where the other flag has another meaning
	}
	dir, err := os.MkdirTemp("", "saru-bench")
	must(err)
	defer os.RemoveAll(dir)
	fmt.Println("| program | Saru | C++ | Rust | speed against the faster | Saru | C++ | Rust | memory against the smaller |")
	fmt.Println("|---|---|---|---|---|---|---|---|---|")
	for _, t := range tasks {
		if flag.NArg() > 0 && !slices.Contains(flag.Args(), t.name) {
			continue
		}
		exe := func(kind string) string { return filepath.Join(dir, t.name+"."+kind) }
		r, err := toolchain.Build(t.dir, t.fn, exe("saru"), false, toolchain.Host())
		must(err)
		if !r.OK {
			must(fmt.Errorf("%s: %v", t.name, r.Diagnostics[0]))
		}
		command("clang++", "-std=c++20", "-O3", processor, "-o", exe("cpp"), "bench/cpp/"+t.name+".cpp")
		command("rustc", "--edition=2021", "-Copt-level=3", "-Ctarget-cpu="+*cpu, "-Cpanic=abort", "-Ccodegen-units=1", "-o", exe("rust"), "bench/rust/"+t.name+".rs")
		var w bytes.Buffer
		t.input(rand.New(rand.NewSource(1)), &w)
		must(os.WriteFile(exe("in"), w.Bytes(), 0o644))
		kinds := []string{"saru", "cpp", "rust"}
		best := make([]result, 3)
		for i := range *times {
			for k, kind := range kinds {
				r := run(exe(kind), exe("in"))
				if i == 0 {
					best[k] = r
				}
				best[k].took, best[k].memory = min(best[k].took, r.took), min(best[k].memory, r.memory)
				if r.sum != best[0].sum {
					must(fmt.Errorf("%s: the %s program gives another output", t.name, kind))
				}
			}
		}
		ms := func(k int) float64 { return float64(best[k].took.Microseconds()) / 1000 }
		mb := func(k int) float64 { return float64(best[k].memory) / (1 << 20) }
		fmt.Printf("| %s | %.0f ms | %.0f ms | %.0f ms | %.2fx | %.0f MB | %.0f MB | %.0f MB | %.2fx |\n", t.name,
			ms(0), ms(1), ms(2), math.Min(ms(1), ms(2))/ms(0), mb(0), mb(1), mb(2), mb(0)/math.Min(mb(1), mb(2)))
		os.Remove(exe("in"))
	}
}
