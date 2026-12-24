// Command tasks compares tasks with goroutines: go run ./bench/tasks
package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"syscall"
	"time"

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
	return result{time.Since(start), s.UserTime() + s.SystemTime(), s.SysUsage().(*syscall.Rusage).Maxrss, string(out)}
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "tasks:", err)
		os.Exit(1)
	}
}

func main() {
	dir, err := os.MkdirTemp("", "saru-tasks")
	must(err)
	defer os.RemoveAll(dir)
	golang := filepath.Join(dir, "go")
	out, err := exec.Command("go", "build", "-o", golang, "./bench/tasks/goroutines").CombinedOutput()
	if err != nil {
		must(fmt.Errorf("%w\n%s", err, out))
	}
	fmt.Println("| Tasks | Saru | Go | Processor time in Saru | Go | Memory in Saru | Go |")
	fmt.Println("| --- | --- | --- | --- | --- | --- | --- |")
	for _, t := range []struct{ name, n string }{{"single", "1000000"}, {"many", "1000000"}, {"tree", "32"}, {"chain", "100000"}, {"naps", "100000"}} {
		exe := filepath.Join(dir, t.name)
		r, err := toolchain.Build("bench/tasks", t.name, exe, false, toolchain.Host())
		must(err)
		if !r.OK {
			must(fmt.Errorf("%s: %v", t.name, r.Diagnostics[0]))
		}
		var best [2]result
		for i := range 9 {
			for k, r := range []result{run(exe, t.n), run(golang, t.name, t.n)} {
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
