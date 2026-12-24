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

func measure(exe string, args []string) (run, error) {
	cmd := exec.Command(exe, args...)
	out, err := os.CreateTemp(filepath.Dir(exe), "out")
	if err != nil {
		return run{}, err
	}
	defer os.Remove(out.Name())
	defer out.Close()
	cmd.Stdout, cmd.Stderr = out, os.Stderr
	start := time.Now()
	if err := cmd.Run(); err != nil {
		return run{}, fmt.Errorf("%s: %w", filepath.Base(exe), err)
	}
	r := run{took: time.Since(start), memory: cmd.ProcessState.SysUsage().(*syscall.Rusage).Maxrss}
	if runtime.GOOS == "linux" {
		r.memory *= 1024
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
