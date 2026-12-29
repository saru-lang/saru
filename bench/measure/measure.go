// Package measure runs programs and says how long they take, for all benchmarks here.
package measure

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"syscall"
	"time"
)

// A Run is what one run of a program took, and the SHA-256 of what it wrote.
type Run struct {
	Took   time.Duration
	Memory int64
	Sum    [32]byte
}

// Starter is the argument with which this program starts another one, in place
// of comparing. Linux counts the memory of the process that starts a program as
// the program's own, and the one that compares has built and proved all of them.
const Starter = "start"

// Start runs a program and tells its parent how long it took and how much
// memory it had.
func Start(exe string, args []string) error {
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

// Once runs a program one time.
func Once(exe string, args []string) (Run, error) {
	self, err := os.Executable()
	if err != nil {
		return Run{}, err
	}
	out, err := os.CreateTemp("", "saru-bench")
	if err != nil {
		return Run{}, err
	}
	defer os.Remove(out.Name())
	defer out.Close()
	from, to, err := os.Pipe()
	if err != nil {
		return Run{}, err
	}
	defer from.Close()
	cmd := exec.Command(self, append([]string{Starter, exe}, args...)...)
	cmd.Stdout, cmd.Stderr, cmd.ExtraFiles = out, os.Stderr, []*os.File{to}
	err = cmd.Run()
	to.Close()
	if err != nil {
		return Run{}, fmt.Errorf("%s: %w", filepath.Base(exe), err)
	}
	var r Run
	if _, err := fmt.Fscan(from, (*int64)(&r.Took), &r.Memory); err != nil {
		return Run{}, err
	}
	h := sha256.New()
	if _, err := out.Seek(0, io.SeekStart); err != nil {
		return Run{}, err
	}
	if _, err := io.Copy(h, out); err != nil {
		return Run{}, err
	}
	h.Sum(r.Sum[:0])
	return r, nil
}

// Behind is the ratio to the fastest rival below which a program has to catch
// up. What is above it may be a draw.
const Behind = 0.95

// A Figure sums up the runs of one program in one language.
type Figure struct {
	Ms float64 `json:"ms"` // the median
	// Spread is how far apart the middle half of the runs is, as a part of the
	// median.
	Spread float64 `json:"spread"`
	MB     float64 `json:"mb"`
}

// SumUp gives the figure for some runs.
func SumUp(runs []Run) Figure {
	var took, memory []float64
	for _, r := range runs {
		took = append(took, float64(r.Took.Microseconds())/1000)
		memory = append(memory, float64(r.Memory)/(1<<20))
	}
	slices.Sort(took)
	slices.Sort(memory)
	ms := Quantile(took, 0.5)
	return Figure{Ms: ms, Spread: (Quantile(took, 0.75) - Quantile(took, 0.25)) / ms, MB: Quantile(memory, 0.5)}
}

// Quantile reads between the two values that are nearest.
func Quantile(sorted []float64, q float64) float64 {
	at := q * float64(len(sorted)-1)
	i := int(at)
	if i+1 == len(sorted) {
		return sorted[i]
	}
	return sorted[i] + (sorted[i+1]-sorted[i])*(at-float64(i))
}

// Mean is the geometric one.
func Mean(ratios []float64) float64 {
	sum := 0.0
	for _, r := range ratios {
		sum += math.Log(r)
	}
	return math.Exp(sum / float64(len(ratios)))
}

var retired = regexp.MustCompile(`(\d+)\s+instructions retired`)

// Instructions counts what a program takes, in millions. They vary little, but a busy machine
// adds some for its interrupts, so the least of the given number of runs counts. Only the time
// command of macOS counts them, and on other systems it gives 0.
func Instructions(times int, exe string, args ...string) (float64, error) {
	if runtime.GOOS != "darwin" {
		return 0, nil
	}
	least := math.Inf(1)
	for range times {
		var report bytes.Buffer
		cmd := exec.Command("/usr/bin/time", append([]string{"-l", exe}, args...)...)
		cmd.Stderr = &report
		if err := cmd.Run(); err != nil {
			return 0, err
		}
		m := retired.FindSubmatch(report.Bytes())
		if m == nil {
			return 0, fmt.Errorf("no count of instructions in %s", report.Bytes())
		}
		n, err := strconv.ParseFloat(string(m[1]), 64)
		if err != nil {
			return 0, err
		}
		least = min(least, n/1e6)
	}
	return least, nil
}
