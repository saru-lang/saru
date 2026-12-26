// Package packages finds the packages that a package needs. A package is
// known by where its git repository is, as in github.com/owner/name, and its
// versions are the tags of that repository. The file saru.toml says what a
// package is and what it needs:
//
//	[package]
//	name = "weather"
//	saru = "0.4.0"
//
//	[dependencies]
//	toml = "github.com/owner/toml 1.2.0"
//	mine = "../mine"
//
//	[replace]
//	"github.com/owner/base" = "../base"
//
// What is under [replace] stands in the place of a package wherever it is
// needed, and counts only in the package at hand. The file saru.lock of that
// package gives the digest of every version of every package from elsewhere in
// the whole graph:
//
//	github.com/owner/toml 1.2.0 sha256:4f0c...
//
// A digest covers the sources of a package and its saru.toml. The saru.lock of
// a package that is needed says nothing.
package packages

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/frontend"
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

// source is a package as it is on disk.
type source struct {
	files map[string]string
	data  map[string]string // the files that go into programs as they are
	text  string            // its manifest
	*manifest
}

func (s *source) digest() string {
	h := sha256.New()
	for _, n := range slices.Sorted(maps.Keys(s.files)) {
		fmt.Fprintf(h, "%q %q\n", n, s.files[n])
	}
	for _, n := range slices.Sorted(maps.Keys(s.data)) {
		fmt.Fprintf(h, "%q %q\n", n, s.data[n])
	}
	// The former name keeps the digests of packages that have no manifest what
	// they were.
	fmt.Fprintf(h, "%q %q\n", formerManifest, s.text)
	return "sha256:" + hex.EncodeToString(h.Sum(nil))
}

func (s *source) parse() (err error) {
	s.manifest, err = parse(s.text, Version())
	return err
}

// read gives the sources in a directory and the directories below it. A link
// is no source, so a package cannot show files from elsewhere.
func read(dir string) (*source, error) {
	s := &source{files: map[string]string{}}
	former := ""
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
		if n != Manifest && n != formerManifest && ext != ".sa" || !d.Type().IsRegular() {
			return nil
		}
		b, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		switch n {
		case Manifest:
			s.text = string(b)
		case formerManifest:
			former = string(b)
			if former == "" {
				former = "\n"
			}
		default:
			s.files[filepath.ToSlash(n)] = string(b)
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	switch {
	case former != "" && s.text != "":
		return nil, fmt.Errorf("%s has taken the place of %s: remove the old file", Manifest, formerManifest)
	case former != "":
		return nil, fmt.Errorf("%s has taken the place of %s. This is what it said, in the new form:\n\n%s\n%s has taken the place of %s, with the same lines", Manifest, formerManifest, newForm(former, Version()), Lock, formerLock)
	case len(s.files) == 0:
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
// digest in saru.lock. When a package is needed in several versions that promise
// to be compatible, all get the newest of them, so nobody gets a version that
// nobody has asked for.
func Load(dir string) (*frontend.Package, error) {
	root, sums, err := open(dir)
	if err != nil {
		return nil, err
	}
	return newGraph(dir, root, sums).load(root)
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
	sums, err := readLock(dir)
	return root, sums, err
}

type graph struct {
	dir     string
	replace map[string]Need   // what stands in the place of packages, by their sources
	sums    map[string]string // the digests to be had, by source and version
	add     bool              // whether a package may have no digest yet
	used    map[string]string // the digests of what is needed
	seen    map[string]*source
	best    map[string]Need // the newest version of those that go together
	made    map[string]*frontend.Package
}

func newGraph(dir string, root *source, sums map[string]string) *graph {
	return &graph{dir: dir, replace: root.replace, sums: sums, used: map[string]string{}, seen: map[string]*source{}, best: map[string]Need{}, made: map[string]*frontend.Package{}}
}

func (g *graph) load(root *source) (*frontend.Package, error) {
	if err := g.visit(root, node{local: true}); err != nil {
		return nil, err
	}
	return g.link(root, node{local: true})
}

// node is a package of the graph: its name, which is "" for the one at hand.
// For a package on this machine that is the path from the one at hand.
type node struct {
	id    string
	local bool
}

// asks gives what a package gets for a need, but for a newer version that
// others ask for.
func (g *graph) asks(from node, n Need) (Need, node, error) {
	if to, ok := g.replace[n.Source]; ok {
		to.Name = n.Name
		n, from = to, node{local: true}
	}
	if !n.local() {
		return n, node{id: n.id()}, nil
	}
	if !from.local {
		return n, node{}, fmt.Errorf("a package that was fetched needs %s, which is a path on another machine", n.Source)
	}
	p := path.Join(from.id, n.Source)
	if !outside(p) {
		return n, node{}, fmt.Errorf("%s needs %s, which lies inside the package at hand", from.id, n.Source)
	}
	return n, node{p, true}, nil
}

// get reads a package that is needed.
func (g *graph) get(n Need, at node) (*source, error) {
	if s := g.seen[at.id]; s != nil {
		return s, nil
	}
	var got *source
	var err error
	if at.local {
		got, err = read(filepath.Join(g.dir, filepath.FromSlash(at.id)))
	} else {
		digest, known := g.sums[at.id]
		if !known && !g.add {
			return nil, fmt.Errorf("%s is not in %s, which saru add brings up to date", n.Place(), Lock)
		}
		got, err = fetch(n, digest)
	}
	if err == nil {
		err = got.parse()
	}
	if err != nil {
		return nil, fmt.Errorf("%s: %w", at.id, err)
	}
	return got, nil
}

// visit reads whatever a package needs.
func (g *graph) visit(s *source, from node) error {
	for _, asked := range s.needs {
		n, to, err := g.asks(from, asked)
		if err != nil {
			return err
		}
		if digest, known := g.sums[asked.id()]; known && !asked.local() {
			// It is still there for the day on which nothing replaces the package.
			g.used[asked.id()] = digest
		}
		if g.seen[to.id] != nil {
			continue
		}
		got, err := g.get(n, to)
		if err != nil {
			return err
		}
		g.seen[to.id] = got
		if !to.local {
			g.used[to.id] = got.digest()
			if old, ok := g.best[n.key()]; !ok || Compare(old.Version, n.Version) < 0 {
				g.best[n.key()] = n
			}
		}
		if err := g.visit(got, to); err != nil {
			return err
		}
	}
	return nil
}

// given is what a package gets for a need in the end.
func (g *graph) given(from node, n Need) node {
	n, to, _ := g.asks(from, n) // visit has seen that it can be had
	if !to.local {
		to.id = g.best[n.key()].id()
	}
	return to
}

func (g *graph) link(s *source, at node) (*frontend.Package, error) {
	p := &frontend.Package{Name: at.id, Files: s.files, Data: s.data, Saru: s.saru, Needs: map[string]*frontend.Package{}}
	g.made[at.id] = p
	for _, n := range s.needs {
		for f := range s.files {
			if strings.HasPrefix(f, n.Name+"/") {
				return nil, fmt.Errorf("%s: %s names both a package and the directory %s", path.Join(at.id, Manifest), n.Name, n.Name)
			}
		}
		to := g.given(at, n)
		q := g.made[to.id]
		if q == nil {
			var err error
			if q, err = g.link(g.seen[to.id], to); err != nil {
				return nil, err
			}
		}
		p.Needs[n.Name] = q
	}
	return p, nil
}

func changed(n Need, got *source) error {
	return fmt.Errorf("%s is not what %s promises: it has the digest %s", n.Place(), Lock, got.digest())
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
// asked for, or else the newest. saru.lock then has a line for all that is
// needed and no other. Nothing is written unless all of that can be had.
func Add(dir, what, name string) (*Added, error) {
	root, sums, err := open(dir)
	if err != nil {
		return nil, err
	}
	g := newGraph(dir, root, sums)
	g.add = true
	n, err := g.wanted(root, what, name)
	if err != nil {
		return nil, err
	}
	out := &Added{Need: n}
	if e := root.find(needsTable, n.Name); e != nil {
		old := root.needs[slices.IndexFunc(root.needs, func(o Need) bool { return o.Name == n.Name })]
		if old.Source != n.Source {
			return nil, fmt.Errorf("there is a package named %s already: give this one another name with --as", n.Name)
		}
		out.Old = old.Version
	}
	// What the new package needs has to be there as well.
	next := &source{files: root.files, data: root.data, text: root.with(n)}
	if err := next.parse(); err != nil {
		return nil, err
	}
	if _, err := g.load(next); err != nil {
		return nil, err
	}
	if got := g.seen[n.id()]; got != nil && out.Old != "" {
		old := Need{Source: n.Source, Version: out.Old}
		if digest, known := sums[old.id()]; known {
			if before, err := fetch(old, digest); err == nil {
				out.SameSpecs = maps.Equal(specs(before.files), specs(got.files))
			}
		}
	}
	if err := writeLock(dir, g.used); err != nil {
		return nil, err
	}
	return out, os.WriteFile(filepath.Join(dir, Manifest), []byte(next.text), 0o644)
}

// wanted reads what is to be added. A package that is there already keeps its
// name, and one that is not goes by the name that it gives itself, or else by
// the last part of its source.
func (g *graph) wanted(root *source, what, name string) (Need, error) {
	n := Need{Name: name}
	n.Source, n.Version, _ = strings.Cut(what, "@")
	n.Version = strings.TrimPrefix(n.Version, "v")
	if !n.local() && n.Version == "" {
		if !sources.MatchString(n.Source) {
			return n, n.checkPlace()
		}
		var err error
		if n.Version, err = newest(n.Source); err != nil {
			return n, err
		}
	}
	if err := n.checkPlace(); err != nil {
		return n, err
	}
	if n.Name == "" {
		if at := slices.IndexFunc(root.needs, func(o Need) bool { return o.Source == n.Source }); at >= 0 {
			n.Name = root.needs[at].Name
		}
	}
	if n.Name == "" {
		asked, at, err := g.asks(node{local: true}, n)
		if err != nil {
			return n, err
		}
		got, err := g.get(asked, at)
		if err != nil {
			return n, err
		}
		if n.Name = got.name; n.Name == "" {
			n.Name = strings.ReplaceAll(strings.TrimPrefix(path.Base(n.Source), "saru-"), "-", "_")
		}
	}
	return n, checkName(n.Name)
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
