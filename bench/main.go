// Command bench compares programs written in Saru with programs in C, C++, Rust
// and Go that do the same work: go run ./bench [NAME or GROUP...]
//
// The other programs are written with care and built at the highest optimisation
// level, for this processor or the one that -cpu names. All must give the same
// output. With -save the results are added to those in bench/results. A program
// that is slower than in the last results there is named, and the command fails.
//
// With -old and -new it compares the programs in Saru of two checkouts of this repository
// with each other, and no other languages.
package main

import (
	"bytes"
	"errors"
	"flag"
	"fmt"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"

	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/toolchain"
)

// behind is the ratio to the fastest rival below which a program has to catch
// up. What is above it may be a draw.
const behind = 0.95

func main() {
	if len(os.Args) > 2 && os.Args[1] == starter {
		if err := start(os.Args[2], os.Args[3:]); err != nil {
			fmt.Fprintln(os.Stderr, "bench:", err)
			os.Exit(1)
		}
		return
	}
	times := flag.Int("n", 9, "how often each program runs; the median counts")
	cpu := flag.String("cpu", "native", "the processor that the other programs are built for, such as x86-64-v3")
	mega := flag.Int("mb", 64, "how large the inputs are")
	save := flag.Bool("save", false, "add the results to those in bench/results")
	old := flag.String("old", "", "a checkout of the version to compare the one in -new with")
	new := flag.String("new", ".", "the checkout that is compared with the one in -old")
	slower := flag.String("slower", "", "with -old, add what has become slower to this file")
	flag.Parse()
	if *old != "" {
		if err := twoVersions(*old, *new, *slower, *times, *mega<<20, flag.Args()); err != nil {
			fmt.Fprintln(os.Stderr, "bench:", err)
			os.Exit(1)
		}
		return
	}
	if err := bench(*times, *cpu, *mega, *save, flag.Args()); err != nil {
		fmt.Fprintln(os.Stderr, "bench:", err)
		os.Exit(1)
	}
}

func bench(times int, cpu string, mega int, save bool, only []string) error {
	chosen, err := choose(only)
	if err != nil {
		return err
	}
	if save && len(only) > 0 {
		return errors.New("only the results of all programs can be saved")
	}
	dir, err := os.MkdirTemp("", "saru-bench")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	now, err := newRecord(cpu, mega, times)
	if err != nil {
		return err
	}
	if err := build(dir, cpu, chosen); err != nil {
		return err
	}
	fmt.Println("| Program | " + strings.Join(names[:], " | ") + " | Against the fastest | Memory | Smallest other |")
	fmt.Println("|" + strings.Repeat(" --- |", languages+4))
	for _, g := range chosen {
		var ratios []float64
		for _, p := range g.programs {
			figures, err := compare(dir, p, times, mega<<20)
			if err != nil {
				return err
			}
			now.Programs[p.name] = figures
			ratios = append(ratios, row(p.name, figures))
		}
		if !g.watched {
			fmt.Printf("| **%s** |%s **%.2fx** | | |\n", g.name, strings.Repeat(" |", languages), mean(ratios))
		}
	}
	old, err := now.last()
	if err != nil {
		return err
	}
	if save {
		if err := now.save(); err != nil {
			return err
		}
	}
	if old == nil {
		fmt.Println("\nThere are no results of this machine and these compilers to compare with.")
		return nil
	}
	if slower := now.slower(old); len(slower) > 0 {
		return errors.New("slower than before:\n  " + strings.Join(slower, "\n  "))
	}
	return nil
}

// choose gives the programs with the given names, or those of groups with them.
func choose(only []string) ([]group, error) {
	if len(only) == 0 {
		return groups, nil
	}
	known := map[string]bool{}
	var chosen []group
	for _, g := range groups {
		known[g.name] = true
		var ps []program
		for _, p := range g.programs {
			known[p.name] = true
			if slices.Contains(only, g.name) || slices.Contains(only, p.name) {
				ps = append(ps, p)
			}
		}
		if g.programs = ps; len(ps) > 0 {
			chosen = append(chosen, g)
		}
	}
	for _, name := range only {
		if !known[name] {
			return nil, fmt.Errorf("there is no program or group %s", name)
		}
	}
	return chosen, nil
}

func executable(dir string, p program, language int) string {
	return filepath.Join(dir, fmt.Sprintf("%s.%d", p.name, language))
}

// build makes all programs. Those of the other languages are made side by side.
func build(dir, cpu string, groups []group) error {
	var commands [][]string
	for _, g := range groups {
		for _, p := range g.programs {
			module, fn := p.source()
			r, err := toolchain.Build(module, fn, executable(dir, p, saru), native.Options{Target: toolchain.Host()})
			if err != nil {
				return err
			}
			if !r.OK {
				return fmt.Errorf("%s: %v", p.name, r.Diagnostics[0])
			}
			for _, l := range p.rivals {
				commands = append(commands, compiler(p, l, cpu, executable(dir, p, l)))
			}
		}
	}
	errs := make([]error, len(commands))
	var wait sync.WaitGroup
	turns := make(chan bool, runtime.NumCPU())
	for i, command := range commands {
		wait.Go(func() {
			turns <- true
			defer func() { <-turns }()
			cmd := exec.Command(command[0], command[1:]...)
			cmd.Env = append(os.Environ(), "GOAMD64=v3") // what programs in Saru need too
			if out, err := cmd.CombinedOutput(); err != nil {
				errs[i] = fmt.Errorf("%s: %w\n%s", strings.Join(command, " "), err, out)
			}
		})
	}
	wait.Wait()
	return errors.Join(errs...)
}

func compiler(p program, language int, cpu, exe string) []string {
	processor := "-mcpu=" + cpu
	if runtime.GOARCH == "amd64" {
		processor = "-march=" + cpu // where the other flag has another meaning
	}
	source := "bench/programs/" + p.name + "/"
	switch language {
	case c:
		return []string{"clang", "-std=c17", "-O3", processor, "-o", exe, source + "c/main.c", "-lm"}
	case cpp:
		return []string{"clang++", "-std=c++20", "-O3", processor, "-pthread", "-o", exe, source + "cpp/main.cpp"}
	case rust:
		return []string{"rustc", "--edition=2021", "-Copt-level=3", "-Ctarget-cpu=" + cpu, "-Cpanic=abort", "-Ccodegen-units=1", "-o", exe, source + "rust/main.rs"}
	case golang:
		if p.coroutines {
			return []string{"go", "build", "-o", exe, "./bench/coroutines/go"}
		}
		return []string{"go", "build", "-o", exe, "./" + source + "go"}
	}
	panic("no such language")
}

// compare runs a program in all its languages by turns, so that what slows the
// machine down for a while meets all of them.
func compare(dir string, p program, times, size int) (map[string]figure, error) {
	input, err := p.write(dir, size)
	if err != nil {
		return nil, err
	}
	spoken := append([]int{saru}, p.rivals...)
	runs := map[int][]run{}
	var sum [32]byte
	for i := range times + 1 {
		for _, l := range spoken {
			r, err := measure(executable(dir, p, l), p.arguments(l, input))
			if err != nil {
				return nil, err
			}
			if i == 0 && l == saru {
				sum = r.sum
			}
			if r.sum != sum {
				return nil, fmt.Errorf("%s: the program in %s gives another output", p.name, names[l])
			}
			if i > 0 { // the first run also loads the program
				runs[l] = append(runs[l], r)
			}
		}
	}
	figures := map[string]figure{}
	for l, rs := range runs {
		figures[names[l]] = sumUp(rs)
	}
	return figures, nil
}

// write makes the input of a program and gives its file.
func (p program) write(dir string, size int) (string, error) {
	input := filepath.Join(dir, "input")
	if p.input == nil {
		return input, nil
	}
	var w bytes.Buffer
	p.input(rand.New(rand.NewSource(1)), &w, size)
	return input, os.WriteFile(input, w.Bytes(), 0o644)
}

// row prints the figures of a program and gives how fast Saru is beside the
// fastest rival.
func row(name string, figures map[string]figure) float64 {
	fastest, smallest := math.Inf(1), math.Inf(1)
	fmt.Printf("| `%s` |", name)
	for l, language := range names {
		f, ok := figures[language]
		if !ok {
			fmt.Print(" |")
			continue
		}
		fmt.Printf(" %.0f ms ± %.0f%% |", f.Ms, 50*f.Spread)
		if l != saru {
			fastest, smallest = min(fastest, f.Ms), min(smallest, f.MB)
		}
	}
	ratio := fastest / figures[names[saru]].Ms
	note := ""
	if ratio < behind {
		note = ", behind"
	}
	fmt.Printf(" %.2fx%s | %.0f MB | %.0f MB |\n", ratio, note, figures[names[saru]].MB, smallest)
	return ratio
}
