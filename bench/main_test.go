package main

import (
	"bytes"
	"math/rand"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"testing"

	"github.com/saru-lang/saru/bench/measure"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/toolchain"
)

// limits says how many million instructions each program may take here, about 5%
// above what it took when this was written. A change to the compiler, the
// library or an example that costs more has made programs slower: find out why
// before raising a number. Lower it when a program gets faster. How several
// processors share work varies, so programs that use them have no limit.
var limits = map[string]float64{
	"nbody": 55.5, "spectral": 33.5, "fannkuch": 19.6, "mandelbrot": 61, "matrix": 2110,
	"trees": 15.6, "table": 55.5, "sort": 37.2, "paths": 22,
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
	least, err := measure.Instructions(5, exe, p.arguments(saru, in)...)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("%.1f million instructions", least)
	if least > limit {
		t.Errorf("%.1f million instructions, but at most %.1f are allowed", least, limit)
	}
}

func TestSlower(t *testing.T) {
	of := func(own, other, spread float64) map[string]map[string]measure.Figure {
		return map[string]map[string]measure.Figure{"p": {"Saru": {Ms: own, Spread: spread}, "C++": {Ms: other}}}
	}
	for _, c := range []struct {
		name      string
		now, then map[string]map[string]measure.Figure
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
