package main

import (
	"bytes"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strconv"
	"testing"

	"github.com/saru-lang/saru/pkg/toolchain"
)

// most is how many instructions a program may take for each byte of its input,
// about 5% above what it took when this was written. A change to the compiler,
// the library or an example that costs more has made programs slower: find out
// why before raising a number. Lower it when a program gets faster.
var most = map[string]float64{
	"checksum": 1.35, "rle": 5, "words": 28.2, "ledger": 23.3, "shop": 36, "json": 21.7, "matrix": 1130,
}

// Instructions are counted instead of time because they hardly vary from run to
// run, whatever else the machine does.
func TestNoSlower(t *testing.T) {
	if runtime.GOOS != "darwin" {
		t.Skip("only the time command of macOS counts instructions")
	}
	t.Chdir("..")
	size = 8 << 20
	for _, task := range tasks {
		limit, ok := most[task.name]
		if !ok {
			continue // how several processors share the work varies
		}
		t.Run(task.name, func(t *testing.T) {
			exe, in := filepath.Join(t.TempDir(), "exe"), filepath.Join(t.TempDir(), "in")
			r, err := toolchain.Build(task.dir, task.fn, exe, false, toolchain.Host())
			if err != nil {
				t.Fatal(err)
			}
			if !r.OK {
				t.Fatal(r.Diagnostics[0])
			}
			var w bytes.Buffer
			task.input(rand.New(rand.NewSource(1)), &w)
			if err := os.WriteFile(in, w.Bytes(), 0o644); err != nil {
				t.Fatal(err)
			}
			var report bytes.Buffer
			c := exec.Command("/usr/bin/time", "-l", exe, in)
			c.Stderr = &report
			if err := c.Run(); err != nil {
				t.Fatal(err)
			}
			m := regexp.MustCompile(`(\d+)\s+instructions retired`).FindSubmatch(report.Bytes())
			if m == nil {
				t.Fatalf("no count of instructions in %s", report.Bytes())
			}
			n, _ := strconv.ParseFloat(string(m[1]), 64)
			if n /= float64(w.Len()); n > limit {
				t.Errorf("%.2f instructions for each byte, but at most %.2f are allowed", n, limit)
			}
		})
	}
}
