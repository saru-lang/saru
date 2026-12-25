package main

import (
	"bytes"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/toolchain"
)

// limits says how many million instructions each program may take here, about 5%
// above what it took when this was written. A change to the compiler, the
// library or an example that costs more has made programs slower: find out why
// before raising a number. Lower it when a program gets faster. How several
// processors share work varies, so programs that use them have no limit.
var limits = map[string]float64{
	"nbody": 62, "spectral": 54, "fannkuch": 19.6, "mandelbrot": 74, "matrix": 2600,
	"trees": 19.5, "table": 55.5, "sort": 37.2, "paths": 22,
	"words": 236.6, "json": 182, "ledger": 195.5, "shop": 302,
	"checksum": 35.2, "rle": 42,
}

// Instructions are counted instead of time because they vary little. A busy
// machine adds some for its interrupts, so the least of a few runs counts.
func TestNoSlower(t *testing.T) {
	if runtime.GOOS != "darwin" {
		t.Skip("only the time command of macOS counts instructions")
	}
	t.Chdir("..")
	for _, g := range groups {
		for _, p := range g.programs {
			if limit, ok := limits[p.name]; ok {
				t.Run(p.name, func(t *testing.T) { countInstructions(t, p, limit) })
			} else if g.name != "concurrency" {
				t.Errorf("%s has no limit", p.name)
			}
		}
	}
}

func countInstructions(t *testing.T, p program, limit float64) {
	exe, in := filepath.Join(t.TempDir(), "exe"), filepath.Join(t.TempDir(), "in")
	dir, fn := p.source()
	r, err := toolchain.Build(dir, fn, exe, native.Options{Target: toolchain.Host()})
	if err != nil {
		t.Fatal(err)
	}
	if !r.OK {
		t.Fatal(r.Diagnostics[0])
	}
	if p.input != nil {
		var w bytes.Buffer
		p.input(rand.New(rand.NewSource(1)), &w, 8<<20)
		if err := os.WriteFile(in, w.Bytes(), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	p.n = p.few
	least := math.Inf(1)
	for range 5 {
		var report bytes.Buffer
		cmd := exec.Command("/usr/bin/time", append([]string{"-l", exe}, p.arguments(saru, in)...)...)
		cmd.Stderr = &report
		if err := cmd.Run(); err != nil {
			t.Fatal(err)
		}
		m := regexp.MustCompile(`(\d+)\s+instructions retired`).FindSubmatch(report.Bytes())
		if m == nil {
			t.Fatalf("no count of instructions in %s", report.Bytes())
		}
		n, err := strconv.ParseFloat(string(m[1]), 64)
		if err != nil {
			t.Fatal(err)
		}
		least = min(least, n/1e6)
	}
	t.Logf("%.1f million instructions", least)
	if least > limit {
		t.Errorf("%.1f million instructions, but at most %.1f are allowed", least, limit)
	}
}

func TestSumUp(t *testing.T) {
	var runs []run
	for _, ms := range []int{50, 10, 20, 40, 30} {
		runs = append(runs, run{took: time.Duration(ms) * time.Millisecond, memory: int64(ms) << 20})
	}
	if f := sumUp(runs); f.Ms != 30 || f.MB != 30 || f.Spread != 20.0/30 {
		t.Error(f)
	}
}

func TestSlower(t *testing.T) {
	of := func(own, other, spread float64) map[string]map[string]figure {
		return map[string]map[string]figure{"p": {"Saru": {Ms: own, Spread: spread}, "C++": {Ms: other}}}
	}
	for _, c := range []struct {
		name      string
		now, then map[string]map[string]figure
		slower    []string
	}{
		{"the same", of(100, 200, 0), of(100, 200, 0), nil},
		{"a machine at half its speed", of(200, 400, 0), of(100, 200, 0), nil},
		{"slower alone", of(125, 200, 0), of(100, 200, 0), []string{"p: 20% slower than at then"}},
		{"within what runs differ", of(110, 200, 0.1), of(100, 200, 0), nil},
		{"new", of(100, 200, 0), nil, nil},
	} {
		if got := (&record{Programs: c.now}).slower(&record{Commit: "then", Programs: c.then}); !slices.Equal(got, c.slower) {
			t.Errorf("%s: %v", c.name, got)
		}
	}
}
