package packages

import (
	"errors"
	"fmt"
	"maps"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/frontend"
)

// Plan is a change of the packages that the one in a directory needs. All that
// it takes has been read, and nothing is written yet.
type Plan struct {
	Said    string            // what is done to the manifest
	Before  *frontend.Package // the package as it was, or nil if it could not be read
	After   *frontend.Package
	Changes []Change
	Stays   []Stay

	dir            string
	manifest, lock string // what the files held
	text           string // the new manifest
	digests        map[string]string
}

// Change is a package that is new or has another version than before.
type Change struct {
	Source, Version string
	Old             string   // the version before, or "" if the package is new
	Specs           []string // the files with other specs than before
}

// Name is that of the package in the whole program.
func (c Change) Name() string { return Need{Source: c.Source, Version: c.Version}.id() }

// Stay is an older version that stays in use beside a new one.
type Stay struct {
	Source, Version, Beside string
	By                      []string // the packages that ask for it
}

func (p *Plan) String() string {
	out := []string{p.Said}
	for _, c := range p.Changes {
		switch {
		case c.Old == "":
		case len(c.Specs) == 0:
			out = append(out, fmt.Sprintf("%s %s -> %s, with the same specs", c.Source, c.Old, c.Version))
		default:
			out = append(out, fmt.Sprintf("%s %s -> %s, with other specs: %s", c.Source, c.Old, c.Version, strings.Join(c.Specs, ", ")))
		}
	}
	for _, s := range p.Stays {
		out = append(out, fmt.Sprintf("%s %s stays in use beside %s, for %s", s.Source, s.Version, s.Beside, strings.Join(s.By, ", ")))
	}
	return strings.Join(out, "\n")
}

// Write puts the plan into saru.toml and saru.lock, which then has a line for
// all that is needed and no other.
func (p *Plan) Write() error {
	for file, was := range map[string]string{Manifest: p.manifest, Lock: p.lock} {
		if now, err := content(p.dir, file); err != nil || now != was {
			return errors.Join(err, fmt.Errorf("%s has changed in the meantime, so nothing is written", file))
		}
	}
	if err := writeLock(p.dir, p.digests); err != nil {
		return err
	}
	if p.text == p.manifest {
		return nil
	}
	if err := os.WriteFile(filepath.Join(p.dir, Manifest), []byte(p.text), 0o644); err != nil {
		if p.lock == "" {
			return errors.Join(err, writeLock(p.dir, nil))
		}
		return errors.Join(err, os.WriteFile(filepath.Join(p.dir, Lock), []byte(p.lock), 0o644))
	}
	return nil
}

// content gives what a file holds, and "" if there is none.
func content(dir, file string) (string, error) {
	b, err := os.ReadFile(filepath.Join(dir, file))
	if os.IsNotExist(err) {
		return "", nil
	}
	return string(b), err
}

// editor has the package in a directory as it is, for a change of it.
type editor struct {
	dir   string
	root  *source
	sums  map[string]string
	lock  string
	graph *graph // nil if something that is needed cannot be had
	made  *frontend.Package
	err   error // why that is so
}

func edit(dir string) (*editor, error) {
	root, sums, err := open(dir)
	if err != nil {
		return nil, err
	}
	e := &editor{dir: dir, root: root, sums: sums}
	if e.lock, err = content(dir, Lock); err != nil {
		return nil, err
	}
	g := e.fresh(root)
	if e.made, e.err = g.load(root); e.err == nil {
		e.graph = g
	}
	return e, nil
}

func (e *editor) fresh(root *source) *graph {
	g := newGraph(e.dir, root, e.sums)
	g.add = true
	return g
}

// plan works out what another manifest leads to.
func (e *editor) plan(text, said string) (*Plan, error) {
	next := &source{files: e.root.files, data: e.root.data, text: text}
	if err := next.parse(); err != nil {
		return nil, err
	}
	g := e.fresh(next)
	made, err := g.load(next)
	if err != nil {
		return nil, err
	}
	p := &Plan{Said: said, Before: e.made, After: made, dir: e.dir, manifest: e.root.text, lock: e.lock, text: text, digests: g.used}
	p.compare(e.graph, g)
	return p, nil
}

// inUse gives the fetched packages that the graph leads to, by their names.
func (g *graph) inUse() map[string]Need {
	out := map[string]Need{}
	if g != nil {
		for _, e := range g.edges {
			if !e.to.local {
				out[e.to.id] = fetched(e.to.id)
			}
		}
	}
	return out
}

// fetched is the need that the name of a package from elsewhere stands for.
func fetched(id string) Need {
	source, version, _ := strings.Cut(id, "@")
	return Need{Source: source, Version: version}
}

func (p *Plan) compare(before, after *graph) {
	had, has := before.inUse(), after.inUse()
	for _, id := range slices.Sorted(maps.Keys(has)) {
		if _, there := had[id]; there {
			continue
		}
		n := has[id]
		c := Change{Source: n.Source, Version: n.Version, Old: replaced(before, after, had, has, id)}
		if c.Old != "" {
			c.Specs = differ(before.seen[Need{Source: n.Source, Version: c.Old}.id()], after.seen[id])
		}
		p.Changes = append(p.Changes, c)
		for _, older := range slices.Sorted(maps.Keys(has)) {
			if o := has[older]; o.Source == n.Source && Compare(o.Version, n.Version) < 0 {
				s := Stay{Source: o.Source, Version: o.Version, Beside: n.Version}
				for _, e := range after.edges {
					if e.to.id == older {
						s.By = append(s.By, Called(e.from))
					}
				}
				p.Stays = append(p.Stays, s)
			}
		}
	}
}

// replaced gives the version whose place one that is new in the graph takes:
// that which it is compatible with, or that which the package at hand had by
// the same name, or else one that nothing uses any more.
func replaced(before, after *graph, had, has map[string]Need, id string) string {
	n, old := has[id], ""
	for _, o := range had {
		if o.key() == n.key() {
			return o.Version
		}
	}
	if before == nil {
		return ""
	}
	for _, e := range after.edges {
		for _, b := range before.edges {
			if e.from == "" && b.from == "" && e.to.id == id && e.asked.Name == b.asked.Name && !b.to.local && had[b.to.id].Source == n.Source {
				return had[b.to.id].Version
			}
		}
	}
	for was, o := range had {
		if _, there := has[was]; !there && o.Source == n.Source && (old == "" || Compare(old, o.Version) < 0) {
			old = o.Version
		}
	}
	return old
}

// Called names a package for people.
func Called(id string) string {
	if id == "" {
		return "this package"
	}
	return strings.Replace(id, "@", " ", 1)
}

// differ lists the files with specs that are not the same in two versions.
func differ(a, b *source) (out []string) {
	all := map[string]bool{}
	for _, s := range []*source{a, b} {
		for n := range s.files {
			all[n] = path.Base(n) == "spec.sa"
		}
	}
	for _, n := range slices.Sorted(maps.Keys(all)) {
		if all[n] && a.files[n] != b.files[n] {
			out = append(out, n)
		}
	}
	return out
}

// Add plans that the package in dir needs another one, given as SOURCE,
// SOURCE@VERSION or ../PATH. A package that is there already gets the version
// asked for, or else the newest.
func Add(dir, what, name string) (*Plan, error) {
	e, err := edit(dir)
	if err != nil {
		return nil, err
	}
	n := split(what)
	n.Name = name
	if !n.local() && n.Version == "" {
		if !sources.MatchString(n.Source) {
			return nil, n.checkPlace()
		}
		if n.Version, err = newest(n.Source); err != nil {
			return nil, err
		}
	}
	return e.put(n)
}

func split(what string) (n Need) {
	n.Source, n.Version, _ = strings.Cut(what, "@")
	n.Version = strings.TrimPrefix(n.Version, "v")
	return n
}

// put plans a line for a need. A package that is there already keeps its name,
// and one that is not goes by the name that it gives itself, or else by the
// last part of its source.
func (e *editor) put(n Need) (*Plan, error) {
	if err := n.checkPlace(); err != nil {
		return nil, err
	}
	if n.Name == "" {
		if at := slices.IndexFunc(e.root.needs, func(o Need) bool { return o.Source == n.Source }); at >= 0 {
			n.Name = e.root.needs[at].Name
		}
	}
	if n.Name == "" {
		g := e.fresh(e.root)
		asked, at, err := g.asks(node{local: true}, n)
		if err != nil {
			return nil, err
		}
		got, err := g.get(asked, at)
		if err != nil {
			return nil, err
		}
		if n.Name = got.name; n.Name == "" {
			n.Name = strings.ReplaceAll(strings.TrimPrefix(path.Base(n.Source), "saru-"), "-", "_")
		}
	}
	if err := checkName(n.Name); err != nil {
		return nil, err
	}
	for _, o := range e.root.needs {
		if o.Name == n.Name && o.Source != n.Source {
			return nil, fmt.Errorf("there is a package named %s already: saru add gives this one another name with --as", n.Name)
		}
	}
	return e.plan(e.root.with(n), n.String())
}

// listed finds the line for a package by its name or its source. There is none
// if at is less than 0.
func (e *editor) listed(what string) (at int, err error) {
	at = -1
	var same []string
	for i, n := range e.root.needs {
		if n.Name == what {
			return i, nil
		}
		if n.Source == what {
			at, same = i, append(same, n.Name)
		}
	}
	if len(same) > 1 {
		return 0, fmt.Errorf("%s goes by the names %s: give one of them", what, strings.Join(same, ", "))
	}
	return at, nil
}

// Remove plans that the package in dir does without another one, given by its
// name or its source.
func Remove(dir, what string) (*Plan, error) {
	e, err := edit(dir)
	if err != nil {
		return nil, err
	}
	at, err := e.listed(what)
	if err != nil {
		return nil, err
	}
	if at < 0 {
		return nil, fmt.Errorf("[%s] has no package %s", needsTable, what)
	}
	n := e.root.needs[at]
	p, err := e.plan(e.root.drop(needsTable, n.Name), "removed "+n.String())
	if err == nil && uses(e.root.files, n.Name) {
		p.Said += "\nthe code still uses " + n.Name
	}
	return p, err
}

// Update plans newer versions: for all packages from elsewhere that the one in
// dir lists, or for the one given by its name or its source, with @VERSION if
// it is not to be the newest. A package that only others need gets a line, so
// that all get at least that version.
func Update(dir, what string) (*Plan, error) {
	e, err := edit(dir)
	if err != nil {
		return nil, err
	}
	if what == "" {
		return e.updateAll()
	}
	n := split(what)
	if n.Version != "" {
		if err := checkVersion(n.Version); err != nil {
			return nil, err
		}
	}
	at, err := e.listed(n.Source)
	if err != nil {
		return nil, err
	}
	if at < 0 {
		return e.raise(n)
	}
	old := e.root.needs[at]
	if err := e.moves(old); err != nil {
		return nil, err
	}
	if n.Version == "" {
		if n.Version, err = newest(old.Source); err != nil {
			return nil, err
		}
	}
	if Compare(n.Version, old.Version) < 0 {
		return nil, fmt.Errorf("%s has the version %s, which is newer than %s: saru add gives it an older one", old.Name, old.Version, n.Version)
	}
	return e.put(Need{old.Name, old.Source, n.Version})
}

// moves tells whether a newer version of a package would change anything.
func (e *editor) moves(n Need) error {
	if n.local() {
		return fmt.Errorf("%s is on this machine and has no versions", n.Source)
	}
	if to, ok := e.root.replace[n.Source]; ok {
		return fmt.Errorf("[%s] puts %s in the place of %s", replaceTable, to.Place(), n.Source)
	}
	return nil
}

func (e *editor) updateAll() (*Plan, error) {
	m, said := e.root.manifest, []string{}
	for _, n := range e.root.needs {
		if e.moves(n) != nil {
			continue
		}
		v, err := newest(n.Source)
		if err != nil {
			return nil, err
		}
		if Compare(v, n.Version) <= 0 {
			continue
		}
		n.Version = v
		if m, err = parse(m.with(n), Version()); err != nil {
			return nil, err
		}
		said = append(said, n.String())
	}
	if len(said) == 0 {
		said = append(said, fmt.Sprintf("the packages in [%s] have their newest versions", needsTable))
	}
	return e.plan(strings.Join(m.lines, "\n"), strings.Join(said, "\n"))
}

// raise plans a newer version of a package that only others need. It has to be
// compatible with the one that they get, since it would not reach them otherwise.
func (e *editor) raise(n Need) (*Plan, error) {
	if e.graph == nil {
		return nil, e.err
	}
	if _, there := e.root.replace[n.Source]; there {
		return nil, e.moves(n)
	}
	var have []Need
	for _, id := range slices.Sorted(maps.Keys(e.graph.inUse())) {
		if o := fetched(id); o.Source == n.Source && (n.Version == "" || o.key() == n.key()) {
			have = append(have, o)
		}
	}
	switch {
	case len(have) == 0 && n.Version != "":
		return nil, fmt.Errorf("no package needs a version of %s that is compatible with %s", n.Source, n.Version)
	case len(have) == 0:
		return nil, fmt.Errorf("no package needs %s", n.Source)
	case len(have) > 1:
		return nil, fmt.Errorf("%s is in use in several versions, %s and %s among them: say which is to be newer, as in %s@%s", n.Source, have[0].Version, have[1].Version, n.Source, have[0].Version)
	}
	old := have[0]
	if n.Version == "" {
		all, err := released(n.Source)
		if err != nil {
			return nil, err
		}
		n.Version = old.Version
		for _, v := range all {
			if o := (Need{Source: n.Source, Version: v}); o.key() == old.key() && Compare(n.Version, v) < 0 {
				n.Version = v
			}
		}
	}
	if Compare(n.Version, old.Version) <= 0 {
		return e.plan(e.root.text, fmt.Sprintf("%s has the version %s already", n.Source, old.Version))
	}
	return e.put(n)
}
