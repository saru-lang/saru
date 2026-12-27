package toolchain

import (
	"errors"
	"go/ast"
	"go/build"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// counterparts is what std/go.txt says of one package of Go.
type counterparts struct {
	like  string // the package whose lines count as well
	whole string // why there is no counterpart to the package as a whole
	lines []counterpart
}

type counterpart struct {
	names  []string
	to     []string
	reason string
	at     int
}

// readCounterparts reads std/go.txt.
func readCounterparts(t *testing.T, text string) (map[string]*counterparts, []string) {
	t.Helper()
	all := map[string]*counterparts{}
	var order []string
	var of *counterparts
	for i, line := range strings.Split(text, "\n") {
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		if rest, is := strings.CutPrefix(line, "package "); is {
			name, whole, _ := strings.Cut(rest, " : ")
			name, like, _ := strings.Cut(name, " like ")
			if all[name] != nil {
				t.Errorf("go.txt:%d: package %s stands there twice", i+1, name)
			}
			of = &counterparts{like: like, whole: whole}
			all[name], order = of, append(order, name)
			continue
		}
		if names, to, is := strings.Cut(line, " = "); is && !strings.Contains(names, " : ") {
			of.lines = append(of.lines, counterpart{names: strings.Fields(names), to: strings.Fields(to), at: i + 1})
		} else if names, reason, is := strings.Cut(line, " : "); is && strings.TrimSpace(reason) != "" {
			of.lines = append(of.lines, counterpart{names: strings.Fields(names), reason: reason, at: i + 1})
		} else {
			t.Errorf("go.txt:%d: neither a counterpart nor a reason", i+1)
		}
	}
	return all, order
}

// fits says whether a name is one of those that a pattern stands for, in which *
// is any part of a name between dots.
func fits(pattern, name string) bool {
	ok, err := path.Match(strings.ReplaceAll(pattern, ".", "/"), strings.ReplaceAll(name, ".", "/"))
	return ok && err == nil
}

// goFunctions lists the functions and methods that a package of Go exports, on
// Linux, so that the answer is the same on each system.
func goFunctions(t *testing.T, name string) []string {
	t.Helper()
	at := build.Default
	at.GOOS, at.GOARCH, at.CgoEnabled = "linux", "amd64", true
	dir := filepath.Join(at.GOROOT, "src", filepath.FromSlash(name))
	p, err := at.ImportDir(dir, 0)
	if none := (*build.NoGoError)(nil); errors.As(err, &none) {
		return nil
	}
	if err != nil {
		t.Fatal(err)
	}
	var out []string
	for _, file := range append(p.GoFiles, p.CgoFiles...) {
		parsed, err := parser.ParseFile(token.NewFileSet(), filepath.Join(dir, file), nil, parser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		for _, d := range parsed.Decls {
			fn, is := d.(*ast.FuncDecl)
			if !is || !fn.Name.IsExported() {
				continue
			}
			of := ""
			if fn.Recv != nil {
				of = receiver(fn.Recv.List[0].Type)
				if !ast.IsExported(of) {
					continue
				}
				of += "."
			}
			out = append(out, of+fn.Name.Name)
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

func receiver(x ast.Expr) string {
	switch x := x.(type) {
	case *ast.StarExpr:
		return receiver(x.X)
	case *ast.IndexExpr:
		return receiver(x.X)
	case *ast.IndexListExpr:
		return receiver(x.X)
	case *ast.Ident:
		return x.Name
	}
	return ""
}

// goPackages lists the packages of Go's library that programs can use.
func goPackages(t *testing.T) (out []string) {
	t.Helper()
	root := filepath.Join(build.Default.GOROOT, "src")
	err := filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil || !d.IsDir() || p == root {
			return err
		}
		switch d.Name() {
		case "internal", "vendor", "testdata", "cmd", "builtin":
			return fs.SkipDir
		}
		if strings.HasPrefix(d.Name(), "_") {
			return fs.SkipDir
		}
		if files, _ := filepath.Glob(filepath.Join(p, "*.go")); slices.ContainsFunc(files, func(f string) bool { return !strings.HasSuffix(f, "_test.go") }) {
			name, _ := filepath.Rel(root, p)
			out = append(out, filepath.ToSlash(name))
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	return out
}

var (
	declared = regexp.MustCompile(`(?m)^(pub )?(?:opaque )?(?:type|interface|const|fn) (\w+)`)
	exported = regexp.MustCompile(`(?m)^pub impl (\w+)`)
	method   = regexp.MustCompile(`(?m)^    (?:pub )?fn (\w+)`)
)

// libraryNames has all that the modules of the library export, with the methods
// of their types. It reads the text, because loading each module takes long.
func libraryNames(t *testing.T) map[string]bool {
	t.Helper()
	out := map[string]bool{}
	for _, m := range std.Modules() {
		if strings.HasPrefix(m, "std::internal::") || m == "std::syscall" {
			continue
		}
		dir := filepath.Join("../../std", filepath.FromSlash(strings.ReplaceAll(strings.TrimPrefix(m, "std::"), "::", "/")))
		files, err := filepath.Glob(filepath.Join(dir, "*.sa"))
		if err != nil {
			t.Fatal(err)
		}
		written := map[string]bool{}
		var spec string
		for _, f := range files {
			text, err := os.ReadFile(f)
			if err != nil {
				t.Fatal(err)
			}
			for _, name := range exported.FindAllSubmatch(text, -1) {
				written[string(name[1])] = true
			}
			if filepath.Base(f) == "spec.sa" {
				spec = string(text)
			}
		}
		places := declared.FindAllStringSubmatchIndex(spec, -1)
		for i, at := range places {
			end := len(spec)
			if i+1 < len(places) {
				end = places[i+1][0]
			}
			if name := spec[at[4]:at[5]]; at[2] >= 0 || written[name] {
				full := strings.ReplaceAll(strings.TrimPrefix(m, "std::"), "::", ".") + "." + name
				if of := frontend.HomeAt(strings.ReplaceAll(m, "::", "/")); of != "" {
					full = of + "." + name
				}
				out[full] = true
				for _, f := range method.FindAllStringSubmatch(spec[at[0]:end], -1) {
					out[full+"."+f[1]] = true
				}
			}
		}
	}
	return out
}

// Each function of Go's library has a counterpart that is there, or a reason why
// it has none, so nothing can be missing without a word.
func TestLibraryCoversThatOfGo(t *testing.T) {
	t.Parallel()
	text, err := os.ReadFile("../../std/go.txt")
	if err != nil {
		t.Fatal(err)
	}
	said, order := readCounterparts(t, string(text))
	ours := libraryNames(t)
	packages := goPackages(t)
	used := map[int]map[string]bool{}
	for _, name := range packages {
		of := said[name]
		for p := name; of == nil && p != "."; p = path.Dir(p) {
			of = said[p+"/..."]
		}
		functions := goFunctions(t, name)
		if of == nil {
			if len(functions) > 0 {
				t.Errorf("go.txt says nothing of package %s", name)
			}
			continue
		}
		if of.whole != "" {
			continue
		}
		for _, f := range functions {
			from := name
			line, pattern := of.find(f)
			for line == nil && said[from].like != "" {
				if from = said[from].like; said[from] == nil {
					t.Fatalf("go.txt has no package %s", from)
				}
				line, pattern = said[from].find(f)
			}
			if line == nil {
				t.Errorf("go.txt says nothing of %s.%s", name, f)
				continue
			}
			if used[line.at] == nil {
				used[line.at] = map[string]bool{}
			}
			used[line.at][pattern] = true
			if slices.Contains(line.to, "same") {
				same := strings.ReplaceAll(from, "/", ".") + "." + lowerFirst(f)
				if !ours[same] {
					t.Errorf("go.txt:%d: %s is not in the library", line.at, same)
				}
			}
		}
	}
	for _, name := range order {
		if !slices.ContainsFunc(packages, func(p string) bool {
			return p == name || strings.HasSuffix(name, "/...") && (p+"/" == name[:len(name)-3] || strings.HasPrefix(p, name[:len(name)-3]))
		}) {
			t.Errorf("go.txt: Go has no package %s", name)
		}
		for _, line := range said[name].lines {
			for _, pattern := range line.names {
				if !used[line.at][pattern] {
					t.Errorf("go.txt:%d: %s is no function of %s, or stands there twice", line.at, pattern, name)
				}
			}
			for _, to := range line.to {
				if to != "same" && !ours[to] {
					t.Errorf("go.txt:%d: %s is not in the library", line.at, to)
				}
			}
		}
	}
}

// find gives the line for a function: the one that names it, or else the one with
// the longest pattern.
func (of *counterparts) find(name string) (line *counterpart, pattern string) {
	for i, l := range of.lines {
		for _, p := range l.names {
			if p == name {
				return &of.lines[i], p
			}
			if len(p) > len(pattern) && fits(p, name) {
				line, pattern = &of.lines[i], p
			}
		}
	}
	return line, pattern
}

// lowerFirst makes the name of a method of Go, such as Writer.Flush, one of ours.
func lowerFirst(name string) string {
	at := strings.LastIndex(name, ".") + 1
	return name[:at] + strings.ToLower(name[at:at+1]) + name[at+1:]
}
