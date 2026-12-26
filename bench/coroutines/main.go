// Command coroutines compares coroutines and channels with those of Go:
// go run ./bench/coroutines [name ...]
package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"syscall"
	"time"

	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/toolchain"
)

type result struct {
	took, busy time.Duration
	memory     int64
	out        string
}

func run(exe string, args ...string) result {
	c := exec.Command(exe, args...)
	c.Stderr = os.Stderr
	start := time.Now()
	out, err := c.Output()
	must(err)
	s := c.ProcessState
	r := result{time.Since(start), s.UserTime() + s.SystemTime(), s.SysUsage().(*syscall.Rusage).Maxrss, string(out)}
	if runtime.GOOS == "linux" {
		r.memory *= 1024
	}
	return r
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "coroutines:", err)
		os.Exit(1)
	}
}

func main() {
	dir, err := os.MkdirTemp("", "saru-coroutines")
	must(err)
	defer os.RemoveAll(dir)
	golang := filepath.Join(dir, "go")
	out, err := exec.Command("go", "build", "-o", golang, "./bench/coroutines/go").CombinedOutput()
	if err != nil {
		must(fmt.Errorf("%w\n%s", err, out))
	}
	fmt.Println("| Coroutines | Saru | Go | Processor time in Saru | Go | Memory in Saru | Go |")
	fmt.Println("| --- | --- | --- | --- | --- | --- | --- |")
	for _, t := range []struct{ name, n string }{
		{"single", "1000000"}, {"many", "1000000"}, {"tree", "32"}, {"chain", "100000"}, {"naps", "100000"},
		{"pingPong", "1000000"}, {"flow", "3000000 0"}, {"flow", "3000000 1"}, {"flow", "3000000 128"},
		{"gather", "10000 100"}, {"pipe", "1000 1000"}, {"pool", "100000 10"},
	} {
		if only := os.Args[1:]; len(only) > 0 && !slices.Contains(only, t.name) {
			continue
		}
		args := strings.Fields(t.n)
		exe := filepath.Join(dir, t.name)
		r, err := toolchain.Build("bench/coroutines/saru", t.name, exe, native.Options{Target: toolchain.Host()})
		must(err)
		if !r.OK {
			must(fmt.Errorf("%s: %v", t.name, r.Diagnostics[0]))
		}
		var best [2]result
		for i := range 9 {
			for k, r := range []result{run(exe, args...), run(golang, append([]string{t.name}, args...)...)} {
				if i == 0 {
					best[k] = r
				}
				b := &best[k]
				b.took, b.busy, b.memory = min(b.took, r.took), min(b.busy, r.busy), min(b.memory, r.memory)
				if r.out != best[0].out {
					must(fmt.Errorf("%s: the programs give different results", t.name))
				}
			}
		}
		fmt.Printf("| `%s %s`", t.name, t.n)
		for _, f := range []func(r result) string{
			func(r result) string { return fmt.Sprintf("%.0f ms", r.took.Seconds()*1000) },
			func(r result) string { return fmt.Sprintf("%.0f ms", r.busy.Seconds()*1000) },
			func(r result) string { return fmt.Sprintf("%.0f MB", float64(r.memory)/(1<<20)) },
		} {
			fmt.Printf(" | %s | %s", f(best[0]), f(best[1]))
		}
		fmt.Println(" |")
	}
}
