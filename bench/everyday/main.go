// Command everyday measures programs as one writes them every day, with the standard library:
// go run ./bench/everyday [NAME...]
//
// It compares programs in Saru with well-known tools, and with the same programs in Go, Rust
// and C++. Rivals that are not installed are left out. README.md says what they are.
package main

import (
	"crypto/sha256"
	"errors"
	"flag"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/saru-lang/saru/bench/measure"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/toolchain"
)

// home is the directory with the programs, from the root of the repository.
var home = "bench/everyday"

// slow is how long a run may take to be repeated. What takes longer has one run, the first.
const slow = 5 * time.Second

func main() {
	if len(os.Args) > 2 && os.Args[1] == measure.Starter {
		measure.Must(measure.Start(os.Args[2], os.Args[3:]))
		return
	}
	runs := flag.Int("n", 9, "how often each program runs; the median counts")
	flag.Parse()
	measure.Must(run(*runs, flag.Args()))
}

func run(runs int, names []string) error {
	some, err := chosen(names)
	if err != nil {
		return err
	}
	os.Setenv("LC_ALL", "C") // the tools compare bytes then, as the programs do
	b, err := newBench(false)
	if err != nil {
		return err
	}
	defer b.end()
	isFirst := map[bool]bool{true: true, false: true}
	var notes []string
	for _, t := range some {
		versions, err := b.prepare(t)
		if err != nil {
			return fmt.Errorf("%s: %w", t.name, err)
		}
		if isTool := t.tools != nil; isFirst[isTool] {
			isFirst[isTool] = false
			head(isTool)
		}
		note, err := b.row(t, versions, runs)
		if err != nil {
			return fmt.Errorf("%s: %w", t.name, err)
		}
		if note != "" {
			notes = append(notes, note)
		}
	}
	fmt.Println()
	for _, note := range notes {
		fmt.Println(note)
	}
	if len(names) == 0 || strings.Contains(strings.Join(names, " "), serverName) {
		return b.servers()
	}
	return nil
}

// A bench has a directory for executables and one for the data, in which the programs run.
type bench struct {
	executables, data string
	root              string // of the repository
	isSmall           bool
	made              map[string]bool
	rust              error // why there are no programs in Rust
	hasRust           bool
}

func newBench(isSmall bool) (*bench, error) {
	dir, err := os.MkdirTemp("", "saru-everyday")
	if err != nil {
		return nil, err
	}
	root, err := os.Getwd()
	if err != nil {
		return nil, err
	}
	b := &bench{filepath.Join(dir, "bin"), filepath.Join(dir, "data"), root, isSmall, map[string]bool{}, nil, false}
	return b, errors.Join(os.Mkdir(b.executables, 0o755), os.Mkdir(b.data, 0o755))
}

func (b *bench) end() { os.RemoveAll(filepath.Dir(b.data)) }

// A version is one of the programs that do a task.
type version struct {
	name string
	exe  string
	args []string
	sum  [32]byte // of what it writes
	size int
	took time.Duration // of the first run
}

// prepare makes the inputs and the programs of a task, and checks that all give the same.
func (b *bench) prepare(t task) ([]*version, error) {
	for _, name := range t.needs {
		if !b.made[name] {
			if err := inputs[name](b.data, b.isSmall); err != nil {
				return nil, err
			}
			b.made[name] = true
		}
	}
	versions, err := b.versions(t)
	if err != nil {
		return nil, err
	}
	var ours []byte
	for i, v := range versions {
		out, err := b.output(t, v)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", v.name, err)
		}
		v.size = len(out)
		if i == 0 {
			ours = out
			if len(ours) == 0 {
				return nil, errors.New("no output")
			}
			continue
		}
		same := t.same
		if same == nil {
			same = equal
		}
		if err := same(ours, out); err != nil {
			return nil, fmt.Errorf("%s: %w", v.name, err)
		}
	}
	return versions, nil
}

// versions gives the program in Saru and those of its rivals that this computer has.
func (b *bench) versions(t task) ([]*version, error) {
	exe, err := b.build(t.dir, saru)
	if err != nil {
		return nil, err
	}
	args := slices.Clone(t.args)
	if b.isSmall { // and so are the pictures
		for i, arg := range args {
			if size := map[string]int{strconv.Itoa(width): width, strconv.Itoa(height): height}[arg]; size > 0 {
				args[i] = strconv.Itoa(size / smaller)
			}
		}
	}
	versions := []*version{{name: languages[saru], exe: exe, args: args}}
	for _, rival := range t.tools {
		exe, err := exec.LookPath(rival.args[0])
		if err != nil {
			fmt.Fprintf(os.Stderr, "%s: without %s: %v\n", t.name, rival.name, err)
			continue
		}
		versions = append(versions, &version{name: rival.name, exe: exe, args: rival.args[1:]})
	}
	for _, l := range t.rivals {
		if b.isSmall && l != golang {
			continue
		}
		exe, err := b.build(t.dir, l)
		if errors.Is(err, exec.ErrNotFound) {
			fmt.Fprintf(os.Stderr, "%s: without %s: %v\n", t.name, languages[l], err)
			continue
		}
		if err != nil {
			return nil, err
		}
		versions = append(versions, &version{name: languages[l], exe: exe, args: args})
	}
	return versions, nil
}

// output runs a version and gives what it writes, also into files.
func (b *bench) output(t task, v *version) ([]byte, error) {
	cmd := exec.Command(v.exe, v.args...)
	cmd.Dir, cmd.Stderr = b.data, os.Stderr
	from := time.Now()
	out, err := cmd.Output()
	if err != nil {
		return nil, err
	}
	v.took, v.sum = time.Since(from), sha256.Sum256(out)
	for _, name := range t.files {
		path := filepath.Join(b.data, name)
		text, err := os.ReadFile(path)
		if err != nil {
			return nil, err
		}
		out = append(out, text...)
		if err := os.Remove(path); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// build makes a program once and gives its file.
func (b *bench) build(name string, language int) (string, error) {
	exe := filepath.Join(b.executables, name+"."+languages[language])
	if b.made[exe] {
		return exe, nil
	}
	source := filepath.Join(home, name)
	var command []string
	switch language {
	case saru:
		r, err := toolchain.Build(filepath.Join(source, "saru"), "main", exe, native.Options{Target: toolchain.Host()})
		if err != nil {
			return "", err
		}
		if !r.OK {
			return "", fmt.Errorf("%v", r.Diagnostics[0])
		}
	case golang:
		command = []string{"go", "build", "-o", exe, "./" + filepath.Join(source, "go")}
	case cpp:
		flags, err := libraries(name)
		if err != nil {
			return "", err
		}
		command = append([]string{"clang++", "-std=c++20", "-O3", "-march=native", "-o", exe, filepath.Join(source, "cpp", "main.cpp")}, flags...)
	case rust:
		dir, err := b.crates()
		if err != nil {
			return "", err
		}
		exe = filepath.Join(dir, "release", name)
	}
	if command != nil {
		if out, err := exec.Command(command[0], command[1:]...).CombinedOutput(); err != nil {
			return "", fmt.Errorf("%s: %w\n%s", strings.Join(command, " "), err, out)
		}
	}
	b.made[exe] = true
	return exe, nil
}

// libraries gives the flags for what a program in C++ needs besides the library of C++.
func libraries(name string) ([]string, error) {
	uses := map[string][]string{"json": {"nlohmann_json"}, "etl": {"nlohmann_json"}, "compress": {"zlib"}, "picture": {"libpng", "libjpeg"}}[name]
	if uses == nil {
		return nil, nil
	}
	out, err := exec.Command("pkg-config", append([]string{"--cflags", "--libs"}, uses...)...).Output()
	return strings.Fields(string(out)), err
}

// crates makes all programs in Rust and gives the directory, in the cache of the user, that
// they are made in.
func (b *bench) crates() (string, error) {
	cache, err := os.UserCacheDir()
	if err != nil {
		return "", err
	}
	dir := filepath.Join(cache, "saru-bench", "cargo")
	if !b.hasRust {
		b.hasRust = true
		cmd := exec.Command("cargo", "build", "--release", "--locked", "--target-dir", dir, "--manifest-path", filepath.Join(home, "Cargo.toml"))
		cmd.Env = append(os.Environ(), "RUSTFLAGS=-Ctarget-cpu=native")
		if out, err := cmd.CombinedOutput(); err != nil {
			b.rust = fmt.Errorf("cargo: %w\n%s", err, out)
		}
	}
	return dir, b.rust
}

func head(isTool bool) {
	if isTool {
		fmt.Println("\n| Task | What it does | Saru | The tools | Against the fastest | Memory | Smallest other |")
		fmt.Println("| --- | --- | --- | --- | --- | --- | --- |")
		return
	}
	fmt.Println("\n| Task | What it does | Saru | Go | Rust | C++ | Against the fastest | Memory | Smallest other |")
	fmt.Println("| --- | --- | --- | --- | --- | --- | --- | --- | --- |")
}

// row measures the versions of a task by turns and prints their line, and gives what else has
// to be said of it.
func (b *bench) row(t task, versions []*version, runs int) (string, error) {
	if err := os.Chdir(b.data); err != nil {
		return "", err
	}
	defer os.Chdir(b.root)
	of := map[*version][]measure.Run{}
	for range runs {
		for _, v := range versions {
			if v.took > slow && len(of[v]) > 0 {
				continue
			}
			r, err := measure.Once(v.exe, v.args)
			if err != nil {
				return "", err
			}
			// ripgrep goes through a directory in the order in which the system has it.
			if r.Sum != v.sum && t.name != "files" {
				return "", fmt.Errorf("%s gives another output than before", v.name)
			}
			of[v] = append(of[v], r)
		}
	}
	cells := map[string]string{}
	var tools, sizes []string
	fastest, smallest, ours := math.Inf(1), math.Inf(1), measure.Figure{}
	for _, v := range versions {
		counted, err := measure.Instructions(1, v.exe, v.args...)
		if err != nil {
			return "", err
		}
		f := measure.SumUp(of[v])
		cell := fmt.Sprintf("%s (%s)", milliseconds(f, len(of[v])), billions(counted))
		cells[v.name] = cell
		sizes = append(sizes, fmt.Sprintf("%s %.2f MB", v.name, float64(v.size)/1e6))
		if v.name == languages[saru] {
			ours = f
			continue
		}
		tools = append(tools, v.name+" "+cell)
		fastest, smallest = min(fastest, f.Ms), min(smallest, f.MB)
	}
	fmt.Printf("| `%s` | %s | %s |", t.name, t.does, cells[languages[saru]])
	if t.tools != nil {
		fmt.Printf(" %s |", strings.Join(tools, ", "))
	} else {
		for _, l := range all {
			fmt.Printf(" %s |", cells[languages[l]])
		}
	}
	ratio := fastest / ours.Ms
	note := ""
	if ratio < measure.Behind {
		note = ", behind"
	}
	digits := 2
	if ratio < 0.1 {
		digits = 4
	}
	fmt.Printf(" %.*fx%s | %.0f MB | %.0f MB |\n", digits, ratio, note, ours.MB, smallest)
	if t.sized {
		return fmt.Sprintf("`%s` writes: %s.", t.name, strings.Join(sizes, ", ")), nil
	}
	return "", nil
}

func milliseconds(f measure.Figure, runs int) string {
	if runs == 1 {
		return fmt.Sprintf("%.0f ms, one run", f.Ms)
	}
	return fmt.Sprintf("%.0f ms ± %.0f%%", f.Ms, 50*f.Spread)
}

func billions(millions float64) string {
	if millions == 0 {
		return "not counted"
	}
	return fmt.Sprintf("%.2f G", millions/1000)
}
