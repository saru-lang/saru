package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"time"

	"github.com/saru-lang/saru/bench/measure"
)

// A record is what one run of the suite found. Those of a machine are the lines
// of a file in bench/results, the newest last.
type record struct {
	Date      string            `json:"date"`
	Commit    string            `json:"commit"`
	Machine   string            `json:"machine"`
	Built     string            `json:"built"` // the processor that the other programs are built for
	MB        int               `json:"mb"`    // the size of the inputs
	Runs      int               `json:"runs"`
	Compilers map[string]string `json:"compilers"`
	// Programs has the figures by the names of the program and the language.
	Programs map[string]map[string]measure.Figure `json:"programs"`
}

func newRecord(built string, mb, runs int) (*record, error) {
	r := &record{Date: time.Now().UTC().Format(time.DateOnly), Built: built, MB: mb, Runs: runs,
		Compilers: map[string]string{}, Programs: map[string]map[string]measure.Figure{}}
	for name, command := range map[string][]string{
		"clang": {"clang++", "--version"}, "rustc": {"rustc", "--version"}, "go": {"go", "env", "GOVERSION"},
	} {
		out, err := output(command...)
		if err != nil {
			return nil, err
		}
		r.Compilers[name], _, _ = strings.Cut(out, "\n")
	}
	var err error
	if r.Commit, err = output("git", "rev-parse", "--short=12", "HEAD"); err != nil {
		return nil, err
	}
	changed, err := output("git", "status", "--porcelain", "--", ".", ":!bench/results", ":!*.md")
	if err != nil {
		return nil, err
	}
	if changed != "" {
		r.Commit += " with changes"
	}
	r.Machine, err = machine()
	return r, err
}

func output(command ...string) (string, error) {
	out, err := exec.Command(command[0], command[1:]...).Output()
	if err != nil {
		return "", fmt.Errorf("%s: %w", strings.Join(command, " "), err)
	}
	return strings.TrimSpace(string(out)), nil
}

func machine() (string, error) {
	if runtime.GOOS == "darwin" {
		return output("sysctl", "-n", "machdep.cpu.brand_string")
	}
	info, err := os.ReadFile("/proc/cpuinfo")
	if err != nil {
		return "", err
	}
	if m := regexp.MustCompile(`(?m)^model name\s*:\s*(.+)$`).FindSubmatch(info); m != nil {
		return string(m[1]), nil
	}
	return runtime.GOOS + " " + runtime.GOARCH, nil
}

func (r *record) file() string {
	name := regexp.MustCompile(`[^a-z0-9]+`).ReplaceAllString(strings.ToLower(r.Machine), "-")
	return filepath.Join("bench/results", strings.Trim(name, "-")+".jsonl")
}

// last gives the newest record of this machine that was made in the same way,
// or nil. One of other compilers cannot be compared with, because the programs
// of the other languages are the measure.
func (r *record) last() (*record, error) {
	data, err := os.ReadFile(r.file())
	if errors.Is(err, fs.ErrNotExist) {
		return nil, nil
	} else if err != nil {
		return nil, err
	}
	var found *record
	for line := range bytes.Lines(data) {
		old := new(record)
		if err := json.Unmarshal(line, old); err != nil {
			return nil, fmt.Errorf("%s: %w", r.file(), err)
		}
		if old.Built == r.Built && old.MB == r.MB && maps.Equal(old.Compilers, r.Compilers) {
			found = old
		}
	}
	return found, nil
}

// steady is by how much the runs of a program in the middle of all programs may
// differ for the results to be worth keeping.
const steady = 0.05

func (r *record) save() error {
	var spreads []float64
	for _, figures := range r.Programs {
		spreads = append(spreads, figures[names[saru]].Spread)
	}
	slices.Sort(spreads)
	if s := measure.Quantile(spreads, 0.5); s > steady {
		return fmt.Errorf("the machine is too busy to save results: runs of the same program differ by %.0f%%", 100*s)
	}
	line, err := json.Marshal(r)
	if err != nil {
		return err
	}
	if err := os.MkdirAll(filepath.Dir(r.file()), 0o755); err != nil {
		return err
	}
	f, err := os.OpenFile(r.file(), os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	if err != nil {
		return err
	}
	_, err = f.Write(append(line, '\n'))
	return errors.Join(err, f.Close())
}

// allowed is by how much a program may seem slower than before, besides what
// its runs differ from each other.
const allowed = 0.03

// slower names the programs that have become slower since old. The measure is
// how fast they are beside the other languages, because a machine that is busy
// or hot slows those down as well.
func (r *record) slower(old *record) []string {
	var found []string
	for _, name := range slices.Sorted(maps.Keys(r.Programs)) {
		now, then := r.Programs[name], old.Programs[name]
		if then == nil || !slices.Equal(slices.Sorted(maps.Keys(now)), slices.Sorted(maps.Keys(then))) {
			continue
		}
		change := speed(now)/speed(then) - 1
		if noise := max(now[names[saru]].Spread, then[names[saru]].Spread); change < -allowed-noise {
			found = append(found, fmt.Sprintf("%s: %.0f%% slower than at %s", name, -100*change, old.Commit))
		}
	}
	return found
}

// speed says how fast Saru is beside all others together.
func speed(figures map[string]measure.Figure) float64 {
	var ratios []float64
	for name, f := range figures {
		if name != names[saru] {
			ratios = append(ratios, f.Ms/figures[names[saru]].Ms)
		}
	}
	return measure.Mean(ratios)
}
