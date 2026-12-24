package main

import (
	"crypto/sha256"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"syscall"
	"time"
)

type run struct {
	took   time.Duration
	memory int64
	sum    [32]byte
}

// starter is the argument with which this program starts another one, in place
// of comparing. Linux counts the memory of the process that starts a program as
// the program's own, and the one that compares has built and proved all of them.
const starter = "start"

// start runs a program and tells its parent how long it took and how much
// memory it had.
func start(exe string, args []string) error {
	cmd := exec.Command(exe, args...)
	cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
	from := time.Now()
	if err := cmd.Run(); err != nil {
		return err
	}
	took := time.Since(from)
	memory := cmd.ProcessState.SysUsage().(*syscall.Rusage).Maxrss
	if runtime.GOOS == "linux" {
		memory *= 1024
	}
	_, err := fmt.Fprintln(os.NewFile(3, "parent"), int64(took), memory)
	return err
}

func measure(exe string, args []string) (run, error) {
	self, err := os.Executable()
	if err != nil {
		return run{}, err
	}
	out, err := os.CreateTemp(filepath.Dir(exe), "out")
	if err != nil {
		return run{}, err
	}
	defer os.Remove(out.Name())
	defer out.Close()
	from, to, err := os.Pipe()
	if err != nil {
		return run{}, err
	}
	defer from.Close()
	cmd := exec.Command(self, append([]string{starter, exe}, args...)...)
	cmd.Stdout, cmd.Stderr, cmd.ExtraFiles = out, os.Stderr, []*os.File{to}
	err = cmd.Run()
	to.Close()
	if err != nil {
		return run{}, fmt.Errorf("%s: %w", filepath.Base(exe), err)
	}
	var r run
	if _, err := fmt.Fscan(from, (*int64)(&r.took), &r.memory); err != nil {
		return run{}, err
	}
	h := sha256.New()
	if _, err := out.Seek(0, io.SeekStart); err != nil {
		return run{}, err
	}
	if _, err := io.Copy(h, out); err != nil {
		return run{}, err
	}
	h.Sum(r.sum[:0])
	return r, nil
}

// A figure sums up the runs of one program in one language.
type figure struct {
	Ms float64 `json:"ms"` // the median
	// Spread is how far apart the middle half of the runs is, as a part of the
	// median.
	Spread float64 `json:"spread"`
	MB     float64 `json:"mb"`
}

func sumUp(runs []run) figure {
	var took, memory []float64
	for _, r := range runs {
		took = append(took, float64(r.took.Microseconds())/1000)
		memory = append(memory, float64(r.memory)/(1<<20))
	}
	slices.Sort(took)
	slices.Sort(memory)
	ms := quantile(took, 0.5)
	return figure{Ms: ms, Spread: (quantile(took, 0.75) - quantile(took, 0.25)) / ms, MB: quantile(memory, 0.5)}
}

// quantile reads between the two values that are nearest.
func quantile(sorted []float64, q float64) float64 {
	at := q * float64(len(sorted)-1)
	i := int(at)
	if i+1 == len(sorted) {
		return sorted[i]
	}
	return sorted[i] + (sorted[i+1]-sorted[i])*(at-float64(i))
}

func mean(ratios []float64) float64 {
	sum := 0.0
	for _, r := range ratios {
		sum += math.Log(r)
	}
	return math.Exp(sum / float64(len(ratios)))
}
