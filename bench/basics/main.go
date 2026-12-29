// Command basics compares small tasks that programs do every day, such as sorting a list and
// counting words in a map, in Saru, Rust, Go and C++, each with the library of its language:
// go run ./bench/basics [TASK...]
//
// The tasks and their checksums are those of BVR-41, the suite of the language Blood. A program
// gets the name of a task and how often to run it, makes the input, and writes a line with the
// checksum and the nanoseconds for each time. All checksums have to be right before anything is
// timed.
package main

import (
	"bytes"
	"cmp"
	_ "embed"
	"errors"
	"flag"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/saru-lang/saru/bench/measure"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/toolchain"
)

// The languages in the order of the table. The last is Rust that looks for overflow, of which
// the table has only the mean.
const (
	saru = iota
	rust
	golang
	cpp
	checked
	languages
)

var names = [languages]string{"Saru", "Rust", "Go", "C++", "Rust with -C overflow-checks=yes"}

func main() {
	rounds := flag.Int("n", 5, "how often each program is started for a task; the median of all that they do counts")
	flag.Parse()
	if err := bench(*rounds, flag.Args()); err != nil {
		fmt.Fprintln(os.Stderr, "basics:", err)
		os.Exit(1)
	}
}

func bench(rounds int, only []string) error {
	tasks, err := choose(only)
	if err != nil {
		return err
	}
	dir, err := os.MkdirTemp("", "saru-basics")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	if err := build(dir, runtime.NumCPU()); err != nil {
		return err
	}
	for i := range tasks {
		for l := range languages {
			took, err := tasks[i].run(dir, l, 1)
			if err != nil {
				return err
			}
			tasks[i].long = max(tasks[i].long, time.Duration(took[0]))
		}
	}
	for i := range tasks {
		if err := tasks[i].measure(dir, rounds); err != nil {
			return err
		}
	}
	show(tasks)
	return nil
}

type task struct {
	name string
	sum  uint64
	long time.Duration // about how long it takes at most
	runs [languages]figure
}

type figure struct {
	took, spread float64 // nanoseconds, and how far apart the middle half is, as a part of them
	instructions float64 // millions
}

//go:embed sums.tsv
var sums string

// choose gives the tasks with the given names, or all.
func choose(only []string) ([]task, error) {
	var chosen []task
	for line := range strings.Lines(sums) {
		if strings.HasPrefix(line, "#") {
			continue
		}
		var t task
		if _, err := fmt.Sscan(line, &t.name, &t.sum); err != nil {
			return nil, fmt.Errorf("sums.tsv: %q: %w", line, err)
		}
		if len(only) == 0 || slices.Contains(only, t.name) {
			chosen = append(chosen, t)
		}
	}
	for _, name := range only {
		if !slices.ContainsFunc(chosen, func(t task) bool { return t.name == name }) {
			return nil, fmt.Errorf("there is no task %s", name)
		}
	}
	return chosen, nil
}

// executable has no dot in its name: rustc names its own files by what stands ahead of one, and
// two of them work in the directory at the same time.
func executable(dir string, language int) string {
	return filepath.Join(dir, "basics"+strconv.Itoa(language))
}

// build proves the program in Saru and compiles all of them, so many at the same time.
func build(dir string, turns int) error {
	const at = "bench/basics/"
	r, err := toolchain.Build(at+"saru", "main", executable(dir, saru), native.Options{Target: toolchain.Host()})
	if err != nil {
		return err
	}
	if !r.OK {
		return fmt.Errorf("%v", r.Diagnostics[0])
	}
	processor := "-mcpu=native"
	if runtime.GOARCH == "amd64" {
		processor = "-march=native" // where the other flag has another meaning
	}
	rustc := []string{"rustc", "--edition=2024", "-Copt-level=3", "-Ctarget-cpu=native", "-Cpanic=abort", "-Ccodegen-units=1", at + "rust/main.rs", "-o"}
	commands := map[int][]string{
		rust:    append(slices.Clone(rustc), executable(dir, rust)),
		checked: append(slices.Clone(rustc), executable(dir, checked), "-Coverflow-checks=yes"),
		golang:  {"go", "build", "-o", executable(dir, golang), "./" + at + "go"},
		// Without the flag, clang joins * and + to one step that rounds once, and nbody ends elsewhere.
		cpp: {cmp.Or(os.Getenv("CXX"), "clang++"), "-std=c++23", "-O3", processor, "-ffp-contract=off", at + "cpp/main.cpp", "-o", executable(dir, cpp)},
	}
	errs := make([]error, languages)
	var wait sync.WaitGroup
	free := make(chan bool, turns)
	for l, command := range commands {
		wait.Go(func() {
			free <- true
			defer func() { <-free }()
			cmd := exec.Command(command[0], command[1:]...)
			cmd.Env = append(os.Environ(), "GOAMD64=v3") // what programs in Saru need too
			if out, err := cmd.CombinedOutput(); err != nil {
				errs[l] = fmt.Errorf("%s: %w\n%s", strings.Join(command, " "), err, out)
			}
		})
	}
	wait.Wait()
	return errors.Join(errs...)
}

// run runs a task so often, looks at its checksum and gives how long it took each time.
func (t *task) run(dir string, language, times int) ([]float64, error) {
	var why bytes.Buffer
	cmd := exec.Command(executable(dir, language), t.name, strconv.Itoa(times))
	cmd.Stderr = &why
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("%s in %s: %w: %s", t.name, names[language], err, &why)
	}
	var took []float64
	for line := range bytes.Lines(out) {
		var sum uint64
		var nanos float64
		if _, err := fmt.Sscanf(string(line), "%x %g", &sum, &nanos); err != nil {
			return nil, fmt.Errorf("%s in %s: %q: %w", t.name, names[language], line, err)
		}
		if sum != t.sum {
			return nil, fmt.Errorf("%s in %s has the checksum %d and not %d", t.name, names[language], sum, t.sum)
		}
		took = append(took, nanos)
	}
	if len(took) != times {
		return nil, fmt.Errorf("%s in %s ran %d times and not %d", t.name, names[language], len(took), times)
	}
	return took, nil
}

// atOnce is about how long a program runs a task again and again. Short ones need it, since the
// processor takes a while to reach its speed.
const atOnce = 60 * time.Millisecond

// measure runs a task in all languages by turns, so that what slows the machine down for a
// while meets all of them.
func (t *task) measure(dir string, rounds int) error {
	times := int(min(max(atOnce/max(t.long, 1), 2), 500)) + 1
	var took [languages][]float64
	for i := range rounds {
		for k := range languages {
			l := (i + k) % languages
			some, err := t.run(dir, l, times)
			if err != nil {
				return err
			}
			took[l] = append(took[l], some[1:]...) // the first time also asks the system for memory
		}
	}
	for l := range languages {
		slices.Sort(took[l])
		f := &t.runs[l]
		f.took = measure.Quantile(took[l], 0.5)
		f.spread = (measure.Quantile(took[l], 0.75) - measure.Quantile(took[l], 0.25)) / f.took
		if l == checked {
			continue
		}
		// What making the input takes is taken away.
		all, err := measure.Instructions(2, executable(dir, l), t.name, strconv.Itoa(times))
		if err != nil {
			return err
		}
		input, err := measure.Instructions(2, executable(dir, l), t.name, "0")
		if err != nil {
			return err
		}
		f.instructions = (all - input) / float64(times)
	}
	return nil
}

// ratio is how fast Saru is beside the fastest of the others.
func (t *task) ratio() float64 {
	fastest := math.Inf(1)
	for l := rust; l < checked; l++ {
		fastest = min(fastest, t.runs[l].took)
	}
	return fastest / t.runs[saru].took
}

func show(tasks []task) {
	slices.SortStableFunc(tasks, func(a, b task) int { return cmp.Compare(b.ratio(), a.ratio()) })
	fmt.Println("| Task | " + strings.Join(names[:checked], " | ") + " | Against the fastest | Million instructions: " + strings.Join(names[:checked], " | ") + " |")
	fmt.Println("|" + strings.Repeat(" --- |", 2*checked+2))
	var fastest []float64
	var against [languages][]float64
	for _, t := range tasks {
		fmt.Printf("| `%s` |", t.name)
		for l := range checked {
			fmt.Printf(" %s ± %.0f%% |", written(t.runs[l].took), 50*t.runs[l].spread)
		}
		fmt.Printf(" %.2fx |", t.ratio())
		for l := range checked {
			fmt.Printf(" %.1f |", t.runs[l].instructions)
		}
		fmt.Println()
		fastest = append(fastest, t.ratio())
		for l := range languages {
			against[l] = append(against[l], t.runs[l].took/t.runs[saru].took)
		}
	}
	fmt.Println("\n| Saru against | Geometric mean |\n| --- | --- |")
	for l := rust; l < languages; l++ {
		fmt.Printf("| %s | %.2fx |\n", names[l], measure.Mean(against[l]))
	}
	fmt.Printf("| the fastest for each task | %.2fx |\n", measure.Mean(fastest))
}

func written(nanos float64) string {
	switch {
	case nanos < 999.5e3:
		return fmt.Sprintf("%.0f µs", nanos/1e3)
	case nanos < 9.995e6:
		return fmt.Sprintf("%.1f ms", nanos/1e6)
	}
	return fmt.Sprintf("%.0f ms", nanos/1e6)
}
