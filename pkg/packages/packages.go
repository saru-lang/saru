// Package packages finds the packages that a package needs. A package is
// known by where its git repository is, as in github.com/owner/name, and its
// versions are the tags of that repository. The file saru.mod gives, for each
// package needed, a version:
//
//	toml = github.com/owner/toml 1.2.0
//	mine = ../mine
//
// The file saru.sum of the package at hand gives the digest of every version of
// every package from elsewhere in the whole graph:
//
//	github.com/owner/toml 1.2.0 sha256:4f0c...
//
// A digest covers the sources of a package and its saru.mod. The saru.sum of a
// package that is needed says nothing.
package packages

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/frontend"
)

// Manifest is the file that lists what a package needs.
const Manifest = "saru.mod"

// Need is a line of the manifest. A package on this machine has only a path.
type Need struct {
	Name, Source, Version string
}

func (n Need) local() bool { return outside(n.Source) }

// outside tells whether a path leaves the directory that it starts from, be it
// only to the one above it.
func outside(p string) bool { return p == ".." || strings.HasPrefix(p, "../") }

func (n Need) String() string {
	return strings.TrimSpace(fmt.Sprintf("%s = %s %s", n.Name, n.Source, n.Version))
}

func (n Need) id() string { return n.Source + "@" + n.Version }

// key tells versions apart that may be used side by side: those that promise
// nothing to each other. Below 1.0.0 that is so for each second number.
func (n Need) key() string {
	v := numbers(n.Version)
	if v[0] == 0 {
		return fmt.Sprintf("%s@0.%d", n.Source, v[1])
	}
	return fmt.Sprintf("%s@%d", n.Source, v[0])
}

var (
	names    = regexp.MustCompile(`^[a-z][a-z0-9_]*$`)
	sources  = regexp.MustCompile(`^[a-z0-9][a-z0-9-]*(\.[a-z0-9-]+)+(/[A-Za-z0-9_][A-Za-z0-9._-]*)+$`)
	versions = regexp.MustCompile(`^(0|[1-9]\d{0,8})\.(0|[1-9]\d{0,8})\.(0|[1-9]\d{0,8})$`)
	digests  = regexp.MustCompile(`^sha256:[0-9a-f]{64}$`)
)

func numbers(version string) (out [3]int) {
	for i, s := range strings.SplitN(version, ".", 3) {
		out[i], _ = strconv.Atoi(s)
	}
	return out
}

// Compare says which of two versions is the newer one.
func Compare(a, b string) int {
	x, y := numbers(a), numbers(b)
	return slices.Compare(x[:], y[:])
}

func (n Need) check() error {
	switch {
	case !names.MatchString(n.Name) || n.Name == "std" || frontend.Reserved(n.Name):
		return fmt.Errorf("%q cannot be the name of a package: it takes small letters, digits and _, and no word of the language", n.Name)
	case n.local():
		if n.Version != "" || path.Clean(n.Source) != n.Source || strings.Contains(n.Source, "@") {
			return fmt.Errorf("a package on this machine is given by its path alone, as in ../%s", n.Name)
		}
	case !sources.MatchString(n.Source):
		return fmt.Errorf("%q is no place of a package, as github.com/owner/name or ../name is", n.Source)
	case !versions.MatchString(n.Version):
		return fmt.Errorf("%q is no version, as 1.2.0 is", n.Version)
	}
	return nil
}

func parse(text string) ([]Need, error) {
	var out []Need
	for i, line := range strings.Split(text, "\n") {
		line, _, _ = strings.Cut(line, "#")
		f := strings.Fields(line)
		if len(f) == 0 {
			continue
		}
		fail := func(err error) error { return fmt.Errorf("%s:%d: %w", Manifest, i+1, err) }
		if len(f) != 3 && len(f) != 4 || f[1] != "=" {
			return nil, fail(errors.New("a line is NAME = SOURCE VERSION or NAME = ../PATH"))
		}
		n := Need{Name: f[0], Source: f[2]}
		if len(f) == 4 {
			n.Version = f[3]
		}
		if err := n.check(); err != nil {
			return nil, fail(err)
		}
		if slices.ContainsFunc(out, func(o Need) bool { return o.Name == n.Name }) {
			return nil, fail(fmt.Errorf("%s is given twice", n.Name))
		}
		out = append(out, n)
	}
	return out, nil
}

// source is a package as it is on disk.
type source struct {
	files map[string]string
	data  map[string]string // the files that go into programs as they are
	text  string            // its manifest
	needs []Need
}

func (s *source) digest() string {
	h := sha256.New()
	for _, n := range slices.Sorted(maps.Keys(s.files)) {
		fmt.Fprintf(h, "%q %q\n", n, s.files[n])
	}
	for _, n := range slices.Sorted(maps.Keys(s.data)) {
		fmt.Fprintf(h, "%q %q\n", n, s.data[n])
	}
	fmt.Fprintf(h, "%q %q\n", Manifest, s.text)
	return "sha256:" + hex.EncodeToString(h.Sum(nil))
}

func (s *source) parse() (err error) {
	s.needs, err = parse(s.text)
	return err
}

// read gives the sources in a directory and the directories below it. A link
// is no source, so a package cannot show files from elsewhere.
func read(dir string) (*source, error) {
	s := &source{files: map[string]string{}}
	err := filepath.WalkDir(dir, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if p != dir && strings.HasPrefix(d.Name(), ".") {
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		n, err := filepath.Rel(dir, p)
		if err != nil {
			return err
		}
		ext := filepath.Ext(p)
		if n != Manifest && ext != ".sa" || !d.Type().IsRegular() {
			return nil
		}
		b, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		if n == Manifest {
			s.text = string(b)
		} else {
			s.files[filepath.ToSlash(n)] = string(b)
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	if len(s.files) == 0 {
		return nil, fmt.Errorf("%s holds no .sa file", dir)
	}
	return s, s.gather(dir)
}

// Files gives the sources of the package in a directory, by their paths in it.
func Files(dir string) (map[string]string, error) {
	s, err := read(dir)
	if err != nil {
		return nil, err
	}
	return s.files, nil
}

// Load gives the package in a directory and all that it needs, which it
// fetches if this machine does not have it yet. Whatever is fetched has the
// digest in saru.sum. When a package is needed in several versions that promise
// to be compatible, all get the newest of them, so nobody gets a version that
// nobody has asked for.
func Load(dir string) (*frontend.Package, error) {
	root, sums, err := open(dir)
	if err != nil {
		return nil, err
	}
	return newGraph(dir, sums).load(root)
}

// open reads the package at hand.
func open(dir string) (*source, map[string]string, error) {
	root, err := read(dir)
	if err != nil {
		return nil, nil, err
	}
	if err := root.parse(); err != nil {
		return nil, nil, err
	}
	sums, err := readSums(dir)
	return root, sums, err
}

type graph struct {
	dir  string
	sums map[string]string // the digests to be had, by source and version
	add  bool              // whether a package may have no digest yet
	used map[string]string // the digests of what is needed
	seen map[string]*source
	best map[string]Need // the newest version of those that go together
	made map[string]*frontend.Package
}

func newGraph(dir string, sums map[string]string) *graph {
	return &graph{dir: dir, sums: sums, used: map[string]string{}, seen: map[string]*source{}, best: map[string]Need{}, made: map[string]*frontend.Package{}}
}

func (g *graph) load(root *source) (*frontend.Package, error) {
	if err := g.visit(root, true, ""); err != nil {
		return nil, err
	}
	return g.link("", root, "")
}

// visit reads whatever a package needs. here is the path of the package from
// the one at hand, if it is on this machine.
func (g *graph) visit(s *source, local bool, here string) error {
	for _, n := range s.needs {
		id := n.id()
		var err error
		if n.local() {
			if !local {
				return fmt.Errorf("a package that was fetched needs %s, which is a path on another machine", n.Source)
			}
			if id, err = g.place(here, n); err != nil {
				return err
			}
		}
		if g.seen[id] != nil {
			continue
		}
		var got *source
		if n.local() {
			got, err = read(filepath.Join(g.dir, filepath.FromSlash(id)))
		} else {
			digest, known := g.sums[id]
			if !known && !g.add {
				return fmt.Errorf("%s %s is not in %s, which saru add brings up to date", n.Source, n.Version, Sums)
			}
			got, err = fetch(n, digest)
		}
		if err == nil {
			err = got.parse()
		}
		if err != nil {
			return fmt.Errorf("%s: %w", id, err)
		}
		g.seen[id] = got
		if !n.local() {
			g.used[id] = got.digest()
			if old, ok := g.best[n.key()]; !ok || Compare(old.Version, n.Version) < 0 {
				g.best[n.key()] = n
			}
			id = ""
		}
		if err := g.visit(got, n.local(), id); err != nil {
			return err
		}
	}
	return nil
}

// place gives the path of a local package from the package at hand.
func (g *graph) place(here string, n Need) (string, error) {
	p := path.Join(here, n.Source)
	if outside(p) {
		return p, nil
	}
	return "", fmt.Errorf("%s needs %s, which lies inside the package at hand", here, n.Source)
}

func (g *graph) link(name string, s *source, here string) (*frontend.Package, error) {
	p := &frontend.Package{Name: name, Files: s.files, Data: s.data, Needs: map[string]*frontend.Package{}}
	g.made[name] = p
	for _, n := range s.needs {
		for f := range s.files {
			if strings.HasPrefix(f, n.Name+"/") {
				return nil, fmt.Errorf("%s: %s names both a package and the directory %s", path.Join(name, Manifest), n.Name, n.Name)
			}
		}
		id, below := "", ""
		if n.local() {
			id, _ = g.place(here, n)
			below = id
		} else {
			id = g.best[n.key()].id()
		}
		q := g.made[id]
		if q == nil {
			var err error
			if q, err = g.link(id, g.seen[id], below); err != nil {
				return nil, err
			}
		}
		p.Needs[n.Name] = q
	}
	return p, nil
}

func changed(n Need, got *source) error {
	return fmt.Errorf("%s %s is not what %s promises: it has the digest %s", n.Source, n.Version, Sums, got.digest())
}

// Added tells what Add has done.
type Added struct {
	Need
	Old string // the version that was there before
	// SameSpecs says that the specs are those of the old version.
	SameSpecs bool
}

// Add makes the package in dir need another one, given as SOURCE,
// SOURCE@VERSION or ../PATH. A package that is there already gets the version
// asked for, or else the newest. saru.sum then has a line for all that is
// needed and no other. Nothing is written unless all of that can be had.
func Add(dir, what, name string) (*Added, error) {
	root, sums, err := open(dir)
	if err != nil {
		return nil, err
	}
	n := Need{Name: name}
	n.Source, n.Version, _ = strings.Cut(what, "@")
	n.Version = strings.TrimPrefix(n.Version, "v")
	if !n.local() && n.Version == "" {
		if !sources.MatchString(n.Source) {
			return nil, Need{Name: "x", Source: n.Source}.check()
		}
		if n.Version, err = newest(n.Source); err != nil {
			return nil, err
		}
	}
	at := slices.IndexFunc(root.needs, func(o Need) bool {
		return o.Source == n.Source && (name == "" || o.Name == name)
	})
	if n.Name == "" && at >= 0 {
		n.Name = root.needs[at].Name
	}
	if n.Name == "" {
		n.Name = strings.ReplaceAll(strings.TrimPrefix(path.Base(n.Source), "saru-"), "-", "_")
	}
	if err := n.check(); err != nil {
		return nil, err
	}
	out := &Added{Need: n}
	lines := strings.Split(strings.TrimRight(root.text, "\n"), "\n")
	if root.text == "" {
		lines = nil
	}
	if at < 0 {
		if slices.ContainsFunc(root.needs, func(o Need) bool { return o.Name == n.Name }) {
			return nil, fmt.Errorf("there is a package named %s already: give this one another name with --as", n.Name)
		}
		lines = append(lines, n.String())
	} else {
		out.Old = root.needs[at].Version
		for i, l := range lines {
			if f := strings.Fields(l); len(f) > 1 && f[0] == n.Name && f[1] == "=" {
				_, note, noted := strings.Cut(l, "#")
				lines[i] = n.String()
				if noted {
					lines[i] += " #" + note
				}
			}
		}
	}
	// What the new package needs has to be there as well.
	next := &source{files: root.files, data: root.data, text: strings.Join(lines, "\n") + "\n"}
	if err := next.parse(); err != nil {
		return nil, err
	}
	g := newGraph(dir, sums)
	g.add = true
	if _, err := g.load(next); err != nil {
		return nil, err
	}
	if at >= 0 && !n.local() {
		old := root.needs[at]
		if digest, known := sums[old.id()]; known {
			if before, err := fetch(old, digest); err == nil {
				out.SameSpecs = maps.Equal(specs(before.files), specs(g.seen[n.id()].files))
			}
		}
	}
	if err := writeSums(dir, g.used); err != nil {
		return nil, err
	}
	return out, os.WriteFile(filepath.Join(dir, Manifest), []byte(next.text), 0o644)
}

func specs(files map[string]string) map[string]string {
	out := map[string]string{}
	for n, s := range files {
		if path.Base(n) == "spec.sa" {
			out[n] = s
		}
	}
	return out
}
