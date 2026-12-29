package main

import (
	"fmt"
	"os"
	"path/filepath"

	"github.com/saru-lang/saru/bench/measure"
	"github.com/saru-lang/saru/bench/versions"
)

// twoVersions compares the programs in Saru of two checkouts, and adds what has become
// slower to a file.
func twoVersions(old, new, slower string, pairs, size int, only []string) error {
	chosen, err := choose(only)
	if err != nil {
		return err
	}
	dir, err := os.MkdirTemp("", "saru-bench")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	was, err := versions.Open(old, filepath.Join(dir, "old"))
	if err != nil {
		return err
	}
	is, err := versions.Open(new, filepath.Join(dir, "new"))
	if err != nil {
		return err
	}
	r := &versions.Report{W: os.Stdout}
	r.Head("Program")
	for _, g := range chosen {
		for _, p := range g.programs {
			if err := oneProgram(r, dir, p, was, is, pairs, size); err != nil {
				return err
			}
		}
	}
	return r.End(slower)
}

func oneProgram(r *versions.Report, dir string, p program, old, new *versions.Version, pairs, size int) error {
	module, fn := p.source()
	name := "`" + p.name + "`"
	// Up to v0.3.0 some of the programs stood in examples.
	before := filepath.Join("examples", p.name)
	if p.name == "matrix-all" {
		before = "examples/matrix"
	}
	was, err := old.Build(p.name, fn, module, before)
	if err != nil {
		return err
	}
	is, err := new.Build(p.name, fn, module, before)
	if err != nil {
		return err
	}
	if was == "" || is == "" {
		r.Skip(name, "only one of the versions has it")
		return nil
	}
	input, err := p.write(dir, size)
	if err != nil {
		return err
	}
	var sum *[32]byte
	timed := func(exe string) func() (float64, error) {
		return func() (float64, error) {
			one, err := measure.Once(exe, p.arguments(saru, input))
			if err != nil {
				return 0, err
			}
			if sum == nil {
				sum = &one.Sum
			}
			if *sum != one.Sum {
				return 0, versions.ErrOther
			}
			return one.Took.Seconds() * 1000, nil
		}
	}
	return r.Row(name, pairs, func(ms float64) string { return fmt.Sprintf("%.0f ms", ms) }, timed(was), timed(is))
}
