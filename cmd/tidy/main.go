// Command tidy takes out of a module of the standard library the steps of
// proofs that are not needed, and then the lemmas that nothing uses.
//
//	go run ./cmd/tidy SARU std crypto/hmac [FUNCTION]
//
// SARU is the compiler to ask. A step goes if the function is still proved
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
	starts = regexp.MustCompile(`^(\s*)(?:pub )?(proof|lemma|fn|impl) (\w+)`)
	owner  = regexp.MustCompile(`^(?:pub )?impl ([A-Z]\w*)`)
	lemma  = regexp.MustCompile(`^(?:lemma|fn) (\w+)`)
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
		fmt.Fprintln(os.Stderr, "usage: tidy SARU LIBRARY MODULE [FUNCTION]")
		os.Exit(2)
	}
	saru, lib, module := must(filepath.Abs(os.Args[1])), must(filepath.Abs(os.Args[2])), os.Args[3]
	var jobs []*job
	files := map[string][]string{}
	for _, f := range must(filepath.Glob(filepath.Join(lib, module, "*.sa"))) {
		if filepath.Base(f) == "spec.sa" {
			continue
		}
		files[f] = strings.Split(string(must(os.ReadFile(f))), "\n")
		for _, j := range functions(f, files[f]) {
			if len(os.Args) == 4 || os.Args[4] == j.name {
				jobs = append(jobs, j)
			}
		}
	}
	work := make(chan *job)
	var wait sync.WaitGroup
	for range min(len(jobs), 2) {
		wait.Go(func() {
			dir := must(os.MkdirTemp("", "tidy"))
			defer os.RemoveAll(dir)
			check(os.CopyFS(filepath.Join(dir, "std"), os.DirFS(lib)))
			for j := range work {
				w := &worker{saru: saru, dir: dir, lib: lib, module: module, files: files}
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
			continue
		} else if lines[i] != "" && lines[i][0] != ' ' && lines[i][0] != '#' {
			in = ""
		}
		m := starts.FindStringSubmatch(lines[i])
		if m == nil {
			continue
		}
		end := statement(lines, i, len(lines))
		for lines[end-1] == "" {
			end--
		}
		jobs = append(jobs, &job{file: file, name: in + m[3], from: i, to: end, proof: m[2] == "proof" || m[2] == "lemma", lines: slices.Clone(lines[i:end])})
		i = end - 1
	}
	return jobs
}

type worker struct {
	saru, dir, lib, module string
	files                  map[string][]string
	allowed                float64 // seconds that slow claims took at first
	quick                  bool
	limit                  time.Duration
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
	c := exec.CommandContext(ctx, w.saru, append(args, "std::"+strings.ReplaceAll(w.module, "/", "::"))...)
	c.Env = append(os.Environ(), "SARU_STD="+filepath.Join(w.dir, "std"), "SARU_CACHE="+filepath.Join(w.dir, "cache"), "GOMAXPROCS=2")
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
	lines = filled(lines)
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
	var block func(from, to, at int, proof bool)
	block = func(from, to, at int, proof bool) {
		for i := from; i < to; {
			text := strings.TrimSpace(lines[i])
			if text == "" || text[0] == '#' {
				i++
				continue
			}
			end := statement(lines, i, to)
			first, _, _ := strings.Cut(strings.TrimSuffix(text, ":"), " ")
			always := first == "return" || first == "pass" || first == "require" || first == "ensure" || first == "decreases" || first == "else" || first == "elif" || first == "case"
			if at == depth {
				deep = true
				if first == "assert" || first == "proof" || first == "invariant" || proof && !always {
					out = append(out, span{i, end})
				}
			} else if h := head(lines, i, end); h < end {
				block(h, end, at+1, proof || first == "proof")
			}
			i = end
		}
	}
	block(head(lines, 0, len(lines)), len(lines), 0, proof)
	if !deep {
		return nil
	}
	if out == nil {
		out = []span{}
	}
	return out
}

// head gives the line after the one that ends what is ahead of a block.
func head(lines []string, i, to int) int {
	for k := i; k < to; k++ {
		if strings.HasSuffix(bare(lines[k]), ":") {
			return k + 1
		}
	}
	return to
}

// filled writes pass into blocks that have nothing left to do.
func filled(lines []string) []string {
	var out []string
	for i, l := range lines {
		out = append(out, l)
		if !strings.HasSuffix(bare(l), ":") {
			continue
		}
		in, does := indent(l), false
		for _, m := range lines[i+1:] {
			t := strings.TrimSpace(m)
			if t == "" || t[0] == '#' {
				continue
			}
			if indent(m) <= in {
				break
			}
			first, _, _ := strings.Cut(t, " ")
			if does = !slices.Contains([]string{"require", "ensure", "decreases", "invariant"}, first); does {
				break
			}
		}
		if !does {
			k := i + 1
			for ; k < len(lines) && (indent(lines[k]) > in && lines[k] != ""); k++ {
				out = append(out, lines[k])
			}
			out = append(out, strings.Repeat(" ", in+4)+"pass")
			return append(out, filled(lines[k:])...)
		}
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
	end := i + 1
	for k := i + 1; k < to; k++ {
		if strings.TrimSpace(lines[k]) == "" {
			continue
		}
		if t := strings.TrimSpace(lines[k]); indent(lines[k]) < indent(lines[i]) || indent(lines[k]) == indent(lines[i]) && t[0] != ')' && t[0] != ']' {
			break
		}
		end = k + 1
	}
	return end
}

// empty takes out branches that nothing is left of.
func (w *worker) empty(j *job) {
	for again := true; again; {
		again = false
		for i := 1; i+1 < len(j.lines); i++ {
			a := strings.TrimSpace(j.lines[i])
			if strings.TrimSpace(j.lines[i+1]) != "pass" || !strings.HasSuffix(a, ":") || a != "else:" && a != "proof:" && !strings.HasPrefix(a, "if ") {
				continue
			}
			lines := filled(slices.Delete(slices.Clone(j.lines), i, i+2))
			if w.proved(j, lines) {
				j.lines, again = lines, true
				break
			}
		}
	}
}

// unused takes out lemmas and functions that no other text names. It says
// whether there were any.
func unused(lib, dir string) bool {
	texts := map[string][]string{}
	root := lib
	if _, err := os.Stat(filepath.Join(lib, "..", "examples")); err == nil {
		root = filepath.Dir(lib) // the examples use lemmas too
	}
	check(filepath.WalkDir(root, func(p string, d os.DirEntry, err error) error {
		if err == nil && strings.HasSuffix(p, ".sa") {
			texts[p] = strings.Split(string(must(os.ReadFile(p))), "\n")
		}
		return err
	}))
	found := false
	for p, lines := range texts {
		if filepath.Dir(p) != dir || filepath.Base(p) == "spec.sa" {
			continue
		}
		for i := 0; i < len(lines); i++ {
			m := lemma.FindStringSubmatch(lines[i])
			if m == nil {
				continue
			}
			end := statement(lines, i, len(lines))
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
