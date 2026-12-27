// Command advice measures how far what check says helps. It takes packages that
// are proved, takes out one line at a time, such as an invariant, and checks what
// is left. Then it makes the edits that check proposes, to the letter, and checks
// again.
//
//	go run ./cmd/advice [-saru FILE] [-each 25] [-at-once 3] [-kind KIND] [-show] [DIR ...]
//
// Counted are the lines that something needs, and how long the check took that
// failed without them. With -saru it asks another saru, so that two versions can
// be compared.
package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io/fs"
	"maps"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/saru-lang/saru/pkg/toolchain"
)

// packages are the sample: programs as agents write them, and modules of the
// library that need nothing which only the library may do. std::collections::heap is none of
// them, because it needs more than the limits, so it never passes as a package of its own.
var packages = strings.Fields(`examples/basics examples/rle examples/words examples/search examples/log
	examples/tasks examples/keys bench/programs/sort/saru bench/programs/trees/saru bench/programs/checksum/saru
	bench/programs/fannkuch/saru bench/programs/paths/saru bench/programs/spectral/saru bench/programs/ledger/saru
	bench/programs/matrix/saru std/hash/adler32 std/text/columns std/encoding/utf16 std/crypto/hmac`)

// edit is a text to put ahead of a line, as check --json proposes it.
type edit struct {
	File string `json:"file"`
	Line int    `json:"line"`
	Text string `json:"text"`
	// Instead says that the line goes.
	Instead bool `json:"instead"`
}

// answer is what check says, as far as it counts here.
type answer struct {
	OK          bool           `json:"ok"`
	Took        toolchain.Took `json:"took"`
	Diagnostics []struct {
		Edits []edit `json:"edits"`
	} `json:"diagnostics"`
}

// checker checks the package in a directory. It gives what --json prints.
type checker func(dir string) ([]byte, error)

func here(dir string) ([]byte, error) {
	r, err := toolchain.Check(dir)
	if err != nil {
		return nil, err
	}
	return json.MarshalIndent(r, "", "  ")
}

func by(saru string) checker {
	return func(dir string) ([]byte, error) {
		out, err := exec.Command(saru, "check", "--json", dir).Output()
		if failed := (*exec.ExitError)(nil); errors.As(err, &failed) && failed.ExitCode() == 1 {
			err = nil // it says what is wrong
		}
		return out, err
	}
}

type outcome uint8

const (
	unneeded outcome = iota // the package passes without the line
	silent                  // check proposes nothing
	wrong                   // the edits do not make it pass
	repaired
)

func (o outcome) String() string {
	return [...]string{"unneeded", "silent", "wrong", "repaired"}[o]
}

type result struct {
	cut
	outcome
	what   string
	said   []byte // by the first check
	edits  []edit
	after  []byte // what the second check said, if it failed
	took   time.Duration
	parts  toolchain.Took // of that time
	failed error
}

// load reads the files of a package.
func load(dir string) (map[string]string, error) {
	files := map[string]string{}
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		name, err := filepath.Rel(dir, path)
		files[name] = string(text)
		return err
	})
	return files, err
}

func write(dir string, files map[string]string) error {
	for name, text := range files {
		to := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(to), 0o755); err != nil {
			return err
		}
		if err := os.WriteFile(to, []byte(text), 0o644); err != nil {
			return err
		}
	}
	return nil
}

// apply makes each edit once. Lines count as they were before the first one.
func apply(files map[string]string, edits []edit) map[string]string {
	out := maps.Clone(files)
	var once []edit
	for _, e := range edits {
		if !slices.Contains(once, e) {
			once = append(once, e)
		}
	}
	slices.SortStableFunc(once, func(a, b edit) int { return a.Line - b.Line }) // those for one line keep their order
	added := map[string]int{}
	for _, e := range once {
		lines := strings.Split(strings.TrimSuffix(out[e.File], "\n"), "\n")
		if out[e.File] == "" {
			lines = nil
		}
		more := strings.Split(strings.TrimSuffix(e.Text, "\n"), "\n")
		at := min(max(e.Line-1+added[e.File], 0), len(lines))
		gone := at
		if e.Instead {
			gone, added[e.File] = at+1, added[e.File]-1
		}
		out[e.File] = strings.Join(slices.Replace(lines, at, gone, more...), "\n") + "\n"
		added[e.File] += len(more)
	}
	return out
}

// try takes one part out, checks, does what check says and checks again.
func try(check checker, files map[string]string, c cut) (r result) {
	r = result{cut: c, what: c.what(files[c.file])}
	ask := func(files map[string]string) (a answer, said []byte, err error) {
		dir, err := os.MkdirTemp("", "advice")
		if err != nil {
			return a, nil, err
		}
		defer os.RemoveAll(dir)
		if err := write(dir, files); err != nil {
			return a, nil, err
		}
		if said, err = check(dir); err != nil {
			return a, said, err
		}
		return a, said, json.Unmarshal(said, &a)
	}
	left := maps.Clone(files)
	left[c.file] = c.without(files[c.file])
	start := time.Now()
	var a answer
	a, r.said, r.failed = ask(left)
	r.took, r.parts = time.Since(start), a.Took
	if r.failed != nil || a.OK {
		return r
	}
	for _, d := range a.Diagnostics {
		r.edits = append(r.edits, d.Edits...)
	}
	if r.outcome = silent; len(r.edits) == 0 {
		return r
	}
	a, r.after, r.failed = ask(apply(left, r.edits))
	if r.outcome = wrong; a.OK {
		r.outcome = repaired
	}
	return r
}

// mixed gives a list in another order, the same each time, of which any first part
// comes from all of it.
func mixed[T any](xs []T) []T {
	out := slices.Clone(xs)
	rand.New(rand.NewSource(1)).Shuffle(len(out), func(i, j int) { out[i], out[j] = out[j], out[i] })
	return out
}

// measure tries parts of every kind, or of one if it is named, until each kind has
// as many that something needs, or no more are left.
func measure(root string, dirs []string, each, atOnce int, kind string, check checker) ([]result, error) {
	files, of := map[string]map[string]string{}, map[string][]cut{}
	for _, dir := range dirs {
		fs, err := load(filepath.Join(root, dir))
		if err != nil {
			return nil, err
		}
		files[dir] = fs
		for _, name := range slices.Sorted(maps.Keys(fs)) {
			if filepath.Ext(name) != ".sa" || filepath.Base(name) == "spec.sa" {
				continue
			}
			for _, c := range cuts(fs[name]) {
				if c.pkg, c.file = dir, name; kind == "" || c.kind == kind {
					of[c.kind] = append(of[c.kind], c)
				}
			}
		}
	}
	var out []result
	for _, k := range kinds {
		left := mixed(of[k])
		for needed := 0; needed < each && len(left) > 0; {
			now := left[:min(max(each-needed, atOnce), len(left))]
			left = left[len(now):]
			rs, err := tryAll(check, files, now, atOnce)
			if err != nil {
				return nil, err
			}
			for _, r := range rs {
				if r.outcome != unneeded {
					needed++
				}
			}
			out = append(out, rs...)
		}
	}
	return out, nil
}

func tryAll(check checker, files map[string]map[string]string, todo []cut, atOnce int) ([]result, error) {
	out := make([]result, len(todo))
	var wg sync.WaitGroup
	turns := make(chan bool, atOnce)
	for i, c := range todo {
		wg.Go(func() {
			turns <- true
			out[i] = try(check, files[c.pkg], c)
			<-turns
		})
	}
	wg.Wait()
	for _, r := range out {
		if r.failed != nil {
			return nil, fmt.Errorf("%s/%s:%d: %w\n%s", r.pkg, r.file, r.from+1, r.failed, r.said)
		}
	}
	return out, nil
}

// count is how many lines of a kind something needs, what became of these, and how
// long the checks took that failed.
type count struct {
	needed, silent, wrong, repaired int
	took                            []time.Duration
}

func (c *count) add(r result) {
	switch r.outcome {
	case unneeded:
		return
	case silent:
		c.silent++
	case wrong:
		c.wrong++
	case repaired:
		c.repaired++
	}
	c.needed++
	c.took = append(c.took, r.took)
}

// counted gives the counts by kind and, with the name all, of everything.
func counted(rs []result) map[string]*count {
	out := map[string]*count{all: {}}
	for _, k := range kinds {
		out[k] = &count{}
	}
	for _, r := range rs {
		out[r.kind].add(r)
		out[all].add(r)
	}
	return out
}

const all = "all"

// at gives the time that a share of the checks stays within.
func (c *count) at(share float64) float64 {
	if len(c.took) == 0 {
		return 0
	}
	slices.Sort(c.took)
	return c.took[min(int(share*float64(len(c.took))), len(c.took)-1)].Seconds()
}

func main() {
	saru := flag.String("saru", "", "the saru to ask, instead of the one in this repository")
	each := flag.Int("each", 25, "how many parts of each kind to try that something needs")
	atOnce := flag.Int("at-once", 3, "how many checks run beside each other; the times are true with 1")
	kind := flag.String("kind", "", "take out this kind only: "+strings.Join(kinds, ", "))
	show := flag.Bool("show", false, "print what check said of each")
	flag.Parse()
	dirs := flag.Args()
	if len(dirs) == 0 {
		dirs = packages
	}
	check := checker(here)
	if *saru != "" {
		check = by(*saru)
	}
	rs, err := measure(".", dirs, *each, *atOnce, *kind, check)
	if err != nil {
		fmt.Fprintln(os.Stderr, "advice:", err)
		os.Exit(1)
	}
	if *show {
		for _, r := range rs {
			fmt.Printf("== %s/%s:%d %s, %s, %.1fs\n%s\n", r.pkg, r.file, r.from+1, r.kind, r.outcome, r.took.Seconds(), r.what)
			if r.outcome != unneeded {
				fmt.Printf("%s\n", r.said)
			}
			if r.outcome == wrong {
				fmt.Printf("after the edits\n%s\n", r.after)
			}
		}
	}
	fmt.Printf("%-16s %7s %9s %7s %7s %8s %8s %8s\n", "taken out", "needed", "repaired", "wrong", "silent", "median", "90%", "longest")
	by := counted(rs)
	for _, k := range append(kinds, all) {
		c := by[k]
		fmt.Printf("%-16s %7d %8d%% %7d %7d %7.2fs %7.2fs %7.2fs\n",
			k, c.needed, 100*c.repaired/max(c.needed, 1), c.wrong, c.silent, c.at(0.5), c.at(0.9), c.at(1))
	}
	var parts toolchain.Took
	var whole time.Duration
	for _, r := range rs {
		if r.outcome != unneeded {
			whole += r.took
			parts.Loading, parts.Proving, parts.Trying = parts.Loading+r.parts.Loading, parts.Proving+r.parts.Proving, parts.Trying+r.parts.Trying
		}
	}
	share := func(d time.Duration) int { return int(100 * d / max(whole, 1)) }
	fmt.Printf("of the time of the checks that failed: loading %d%%, proving %d%%, trying inputs %d%%\n", share(parts.Loading), share(parts.Proving), share(parts.Trying))
}
