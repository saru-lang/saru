package main

import (
	"os"
	"path/filepath"

	"github.com/saru-lang/saru/bench/versions"
)

// twoVersions compares the library of two checkouts, each used by the program that its own
// checkout has for it. Its functions have had the same numbers since v0.3.0, and read the
// same input.
func twoVersions(old, new, slower string, pairs int, target int64, filters []string) error {
	dir, err := os.MkdirTemp("", "saru-library")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	exes := make([]string, 2)
	for i, checkout := range []string{old, new} {
		v, err := versions.Open(checkout, filepath.Join(dir, []string{"old", "new"}[i]))
		if err != nil {
			return err
		}
		if exes[i], err = v.Build("library", "library", "bench/library/saru"); err != nil {
			return err
		}
	}
	input := filepath.Join(dir, "input.bin")
	writeInput(input, buildSections())
	r := &versions.Report{W: os.Stdout}
	r.Head("Module and what it does")
	for _, b := range benches {
		if !matches(b, filters) {
			continue
		}
		if err := oneItem(r, b, exes[0], exes[1], input, pairs, target); err != nil {
			return err
		}
	}
	return r.End(slower)
}

func oneItem(r *versions.Report, b bench, old, new, input string, pairs int, target int64) error {
	times, err := enough(old, b, input, target)
	if err != nil {
		return err
	}
	checksum := ""
	timed := func(exe string) func() (float64, error) {
		return func() (float64, error) {
			one, err := tryRun(exe, b.which, times, input)
			if err != nil {
				return 0, err
			}
			if checksum == "" {
				checksum = one.checksum
			}
			if checksum != one.checksum {
				return 0, versions.ErrOther
			}
			return float64(one.us) * 1000 / float64(times), nil
		}
	}
	show := func(ns float64) string { return fmtTime(bench{}, 1000000, int64(ns*1000)) }
	return r.Row("`"+b.module+"` "+b.what, pairs, show, timed(old), timed(new))
}

// enough gives how often a function has to run to take about so many milliseconds.
func enough(exe string, b bench, input string, target int64) (int, error) {
	times := 1
	for {
		one, err := tryRun(exe, b.which, times, input)
		if err != nil || one.us*2 >= target*1000 || times >= 1e9 {
			return times, err
		}
		times = int(min(float64(times)*min(1000, float64(target)*1000/float64(max(one.us, 1))+1), 1e9))
	}
}
