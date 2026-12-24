// Command tidy takes out of a module of the standard library the steps of
// proofs that are not needed, and then the lemmas that nothing uses.
//
//	go run ./cmd/tidy ATTEST std crypto/hmac [FUNCTION]
//
// ATTEST is the compiler to ask. A step goes if the function is still proved
// without it, with little effort, so what is left is also quick to check.
package main

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

var (
	starts = regexp.MustCompile(`^(\s*)(?:private )?(proof fn|fn) (\w+)`)
	owner  = regexp.MustCompile(`^(?:private )?struct (\w+)`)
	lemma  = regexp.MustCompile(`^(?:private )?(?:proof fn|def) (\w+)`)
	quoted = regexp.MustCompile(`"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'`)
	slow   = regexp.MustCompile(`(?m)^slow: ([\d.]+)s`)
)

// job is one function: its lines in the file and what is left of them.
type job struct {
	file     string
	name     string
	from, to int
	proof    bool
	lines    []string
	note     string
}

func main() {
	if len(os.Args) < 4 {
		fmt.Fprintln(os.Stderr, "usage: tidy ATTEST LIBRARY MODULE [FUNCTION]")
		os.Exit(2)
	}
	attest, lib, module := must(filepath.Abs(os.Args[1])), must(filepath.Abs(os.Args[2])), os.Args[3]
	var jobs []*job
	files := map[string][]string{}
	for _, f := range must(filepath.Glob(filepath.Join(lib, module, "*.impl"))) {
		files[f] = strings.Split(string(must(os.ReadFile(f))), "\n")
		for _, j := range functions(f, files[f]) {
			if len(os.Args) == 4 || os.Args[4] == j.name {
				jobs = append(jobs, j)
			}
		}
	}
	work := make(chan *job)
	var wait sync.WaitGroup
	for range min(len(jobs), max(1, 4)) {
		wait.Go(func() {
			dir := must(os.MkdirTemp("", "tidy"))
			defer os.RemoveAll(dir)
			check(os.CopyFS(filepath.Join(dir, "std"), os.DirFS(lib)))
			for j := range work {
				w := &worker{attest: attest, dir: dir, lib: lib, module: module, files: files}
				w.tidy(j)
			}
		})
	}
	for _, j := range jobs {
		work <- j
	}
	close(work)
	wait.Wait()
	for f, lines := range files {
		var mine []*job
		for _, j := range jobs {
			if j.file == f {
				mine = append(mine, j)
			}
		}
		slices.SortFunc(mine, func(a, b *job) int { return b.from - a.from })
		out := slices.Clone(lines)
		for _, j := range mine {
			out = slices.Replace(out, j.from, j.to, j.lines...)
			if j.note != "" {
				fmt.Printf("%s: %s\n", j.name, j.note)
			}
		}
		check(os.WriteFile(f, []byte(strings.Join(out, "\n")), 0o644))
		fmt.Printf("%s: %d lines, was %d\n", f, len(out), len(lines))
	}
	for unused(lib, filepath.Join(lib, module)) {
	}
}

func must[T any](v T, err error) T {
	check(err)
	return v
}

func check(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "tidy:", err)
		os.Exit(1)
	}
}

func functions(file string, lines []string) (jobs []*job) {
	in := ""
	for i := 0; i < len(lines); i++ {
		if m := owner.FindStringSubmatch(lines[i]); m != nil {
			in = m[1] + "."
		} else if lines[i] == "}" {
			in = ""
		}
		m := starts.FindStringSubmatch(lines[i])
		if m == nil {
			continue
		}
		open := slices.Index(lines[i:], m[1]+"{")
		shut := slices.Index(lines[i:], m[1]+"}")
		if open < 0 || shut < open {
			continue
		}
		name := m[3]
		if m[1] != "" {
			name = in + name
		}
		jobs = append(jobs, &job{file: file, name: name, from: i, to: i + shut + 1, proof: m[2] == "proof fn", lines: slices.Clone(lines[i : i+shut+1])})
		i += shut
	}
	return jobs
}

type worker struct {
	attest, dir, lib, module string
	files                    map[string][]string
	allowed                  float64 // seconds that slow claims took at first
	quick                    bool
	limit                    time.Duration
}

// proved says whether the function is proved when its lines are these.
func (w *worker) proved(j *job, lines []string) bool {
	all := slices.Concat(w.files[j.file][:j.from], lines, w.files[j.file][j.to:])
	path := filepath.Join(w.dir, "std", must(filepath.Rel(w.lib, j.file)))
	check(os.WriteFile(path, []byte(strings.Join(all, "\n")), 0o644))
	ok, took := w.ask(j)
	return ok && took <= w.allowed
}

func (w *worker) ask(j *job) (bool, float64) {
	ctx, stop := context.WithTimeout(context.Background(), w.limit)
	defer stop()
	args := []string{"check", "--only", j.name}
	if w.quick {
		args = append(args, "--quick")
	}
	c := exec.CommandContext(ctx, w.attest, append(args, "std."+strings.ReplaceAll(w.module, "/", "."))...)
	c.Env = append(os.Environ(), "ATTEST_STD="+filepath.Join(w.dir, "std"), "HOME="+w.dir, "GOMAXPROCS=2")
	out, _ := c.CombinedOutput()
	took := 0.0
	for _, m := range slow.FindAllStringSubmatch(string(out), -1) {
		s, _ := strconv.ParseFloat(m[1], 64)
		took += s
	}
	return strings.Contains(string(out), ", 0 failed") && !strings.HasPrefix(string(out), "0 proved"), took
}

func (w *worker) tidy(j *job) {
	path := filepath.Join(w.dir, "std", must(filepath.Rel(w.lib, j.file)))
	defer func() { check(os.WriteFile(path, []byte(strings.Join(w.files[j.file], "\n")), 0o644)) }()
	w.quick, w.limit = true, time.Minute
	ok := false
	began := time.Now()
	if ok, w.allowed = w.ask(j); !ok {
		w.quick, began = false, time.Now()
		if ok, w.allowed = w.ask(j); !ok {
			j.note = "is not proved as it is"
			return
		}
	}
	w.limit = time.Since(began)*3/2 + time.Second
	for depth := 0; ; depth++ {
		list := steps(j.lines, depth, j.proof)
		if list == nil {
			break
		}
		w.reduce(j, list)
	}
	w.empty(j)
}

// span is a statement: its first line and the one after its last.
type span struct{ from, to int }

// reduce takes out as many of the statements as it can. Later ones go first,
// because they may be all that earlier ones are for.
func (w *worker) reduce(j *job, list []span) {
	if len(list) == 0 {
		return
	}
	lines := slices.Clone(j.lines)
	for _, s := range slices.Backward(list) {
		lines = slices.Delete(lines, s.from, s.to)
	}
	if w.proved(j, lines) {
		j.lines = lines
		return
	}
	if len(list) == 1 {
		return
	}
	half := len(list) / 2
	w.reduce(j, list[half:])
	w.reduce(j, list[:half])
}

// steps lists the statements that lie depth blocks deep and exist for the proof
// alone. It gives nil if there are no statements so deep.
func steps(lines []string, depth int, proof bool) []span {
	var out []span
	deep := false
	var block func(from, to, at int)
	block = func(from, to, at int) {
		for i := from; i < to; {
			end := statement(lines, i, to)
			text := strings.TrimSpace(lines[i])
			if text == "" || text[0] == '#' {
				i++
				continue
			}
			first, _, _ := strings.Cut(text, " ")
			mine := first == "assert" || first == "proof" || first == "ghost" || first == "invariant" || proof && first != "return" && first != "}"
			if at == depth {
				deep = true
				if mine {
					out = append(out, span{i, end})
				}
			} else if end-i > 1 {
				// The lines between braces, and the invariants ahead of them.
				start := i + 1
				for k := i; k < end; k++ {
					if strings.HasSuffix(bare(lines[k]), "{") {
						block(start, k, at+1)
						start = k + 1
					}
				}
				block(start, end-1, at+1)
			}
			i = end
		}
	}
	body := slices.IndexFunc(lines, func(l string) bool { return strings.TrimSpace(l) == "{" })
	block(body+1, len(lines)-1, 0)
	if !deep {
		return nil
	}
	if out == nil {
		out = []span{}
	}
	return out
}

func bare(line string) string {
	line = quoted.ReplaceAllString(line, "''")
	line, _, _ = strings.Cut(line, "#")
	return strings.TrimRight(line, " ")
}

func indent(line string) int { return len(line) - len(strings.TrimLeft(line, " ")) }

// statement gives the line after the statement that begins on line i.
func statement(lines []string, i, to int) int {
	open := 0
	for k := i; k < to; k++ {
		for _, c := range bare(lines[k]) {
			switch c {
			case '(', '[', '{':
				open++
			case ')', ']', '}':
				open--
			}
		}
		if open <= 0 && (k+1 >= to || indent(lines[k+1]) <= indent(lines[i]) && strings.TrimSpace(lines[k+1]) != "{") {
			return k + 1
		}
	}
	return to
}

// empty takes out branches that nothing is left of.
func (w *worker) empty(j *job) {
	for again := true; again; {
		again = false
		for i := 1; i+1 < len(j.lines); i++ {
			a, b := strings.TrimSpace(j.lines[i]), strings.TrimSpace(j.lines[i+1])
			lines := slices.Clone(j.lines)
			switch {
			case a == "} else {" && b == "}":
				lines = slices.Delete(lines, i, i+1)
			case strings.HasPrefix(a, "if ") && strings.HasSuffix(a, "{") && b == "}":
				lines = slices.Delete(lines, i, i+2)
			default:
				continue
			}
			if w.proved(j, lines) {
				j.lines, again = lines, true
				break
			}
		}
	}
}

// unused takes out lemmas and defs for proofs that no other text names. It says
// whether there were any.
func unused(lib, dir string) bool {
	texts := map[string][]string{}
	root := lib
	if _, err := os.Stat(filepath.Join(lib, "..", "examples")); err == nil {
		root = filepath.Dir(lib) // the examples use lemmas too
	}
	check(filepath.WalkDir(root, func(p string, d os.DirEntry, err error) error {
		if err == nil && (strings.HasSuffix(p, ".impl") || strings.HasSuffix(p, ".spec")) {
			texts[p] = strings.Split(string(must(os.ReadFile(p))), "\n")
		}
		return err
	}))
	found := false
	for p, lines := range texts {
		if filepath.Dir(p) != dir || !strings.HasSuffix(p, ".impl") {
			continue
		}
		for i := 0; i < len(lines); i++ {
			m := lemma.FindStringSubmatch(lines[i])
			if m == nil {
				continue
			}
			end := i + 1
			for end < len(lines) && lines[end] != "" && strings.ContainsAny(lines[end][:1], " {}") {
				end++
			}
			if strings.Contains(strings.Join(lines[i:end], "\n"), "\n    implements ") {
				continue
			}
			name := regexp.MustCompile(`\b` + m[1] + `\b`)
			used := false
			for q, other := range texts {
				rest := other
				if q == p {
					rest = slices.Concat(other[:i], []string{""}, other[end:])
				}
				used = used || slices.ContainsFunc(rest, func(l string) bool { return !strings.HasPrefix(strings.TrimSpace(l), "#") && name.MatchString(l) })
			}
			if used {
				continue
			}
			from := i
			for from > 0 && strings.HasPrefix(lines[from-1], "#") {
				from--
			}
			if end < len(lines) && lines[end] == "" {
				end++
			}
			fmt.Println("unused:", m[1])
			lines = slices.Delete(lines, from, end)
			texts[p], i, found = lines, from-1, true
		}
		check(os.WriteFile(p, []byte(strings.Join(lines, "\n")), 0o644))
	}
	return found
}
