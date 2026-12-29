package frontend

import (
	"path"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// StandIns names the file that has a stand-in for each thing that a spec still needs. What the
// functions in it promise is known, and nobody looks at how they keep it. That goes for StillNeeds
// alone: in a check a file with this name is one like any other.
const StandIns = "'to write.sa"

func standsIn(at core.Pos) bool { return path.Base(at.File) == StandIns }

// ToWrite is what a spec still needs from whoever writes the code: how a type is stored, the
// impl of a function, or the proof of a law.
type ToWrite struct {
	Name string
	Pos  core.Pos
	Type bool
	// Line is where the promise says what code cannot run, and Why the reason.
	Line int
	Why  string
	// Marks has the words ahead of the parameters that an interface asks for, and Shows says that
	// the interface wants a view.
	Marks []string
	Shows bool
	// Head begins the proof of a law that an interface asks for, whose text is not in the spec,
	// as proof oneWay(self, b: Tally). Pos is that of the type then.
	Head string
}

// Needs has what a package with stand-ins for a part of what it needs still needs besides, and
// what is wrong with it whatever is written.
type Needs struct {
	Write []*ToWrite
	Wrong []*core.Diagnostic
	// Has names the functions of a spec that have an impl, by the directory of it.
	Has map[string]map[string]bool
	// Code names the functions that were read as code from what a spec says.
	Code map[core.Pos]string
	// Program is there if nothing is wrong. It has the functions of the spec as code.
	Program *core.Program
}

// StillNeeds reads a package and goes on past each mistake. It reads each function that spec.sa
// says as code, also one that nothing uses.
func StillNeeds(root *Package, lib Library) *Needs {
	s := &mistakes{clear: map[string]bool{}, meant: map[core.Pos]bool{}, files: root.Files, unused: map[string][]*core.Diagnostic{}, needs: &Needs{Has: map[string]map[string]bool{}, Code: map[core.Pos]string{}}}
	s.needs.Program = s.collect(root, lib, nil)
	for _, d := range s.left {
		if d.Code != unimplemented {
			s.needs.Wrong = append(s.needs.Wrong, d)
		}
	}
	if len(s.left)+len(s.unused) > 0 {
		s.needs.Program = nil
	}
	return s.needs
}

// lacks notes what a module of its spec has no impl or proof for, by the names alone. It comes
// ahead of joining them.
func (n *Needs) lacks(m *module) {
	written := func(name string, proof bool) bool {
		return slices.ContainsFunc(m.fns, func(f *fnDecl) bool { return f.Name == name && f.Proof == proof && !f.spec })
	}
	for _, f := range m.fns {
		if dir := path.Dir(f.Pos.File); !f.Proof && !f.spec && !standsIn(f.Pos) {
			if n.Has[dir] == nil {
				n.Has[dir] = map[string]bool{}
			}
			n.Has[dir][f.Name] = true
		}
	}
	for _, d := range m.logic {
		if d.alias == nil || slices.ContainsFunc(m.machine, func(o *typeDecl) bool { return o.Name == d.Name }) {
			continue
		}
		of := func(name string) bool { return strings.HasPrefix(name, d.Name+".") }
		if len(d.implements)+len(d.Always) > 0 || slices.ContainsFunc(m.contracts, func(f *fnDecl) bool { return of(f.Name) }) || slices.ContainsFunc(m.specs, func(s *specDecl) bool { return of(s.Name) }) {
			n.Write = append(n.Write, &ToWrite{Name: d.Name, Pos: d.Pos, Type: true, Why: "how its values are stored: fields, and a line represents"})
		}
	}
	for _, f := range m.contracts {
		if !written(f.Name, false) {
			n.Write = append(n.Write, &ToWrite{Name: f.Name, Pos: f.Pos, Why: "only its promise is there"})
		}
	}
	for _, s := range m.specs {
		switch {
		case s.Law && !written(s.Name, true):
			n.Write = append(n.Write, &ToWrite{Name: s.Name, Pos: s.Pos, Why: "a law has a proof"})
		case !s.Law && s.Returns == nil && !written(s.Name, false):
			n.Write = append(n.Write, &ToWrite{Name: s.Name, Pos: s.Pos, Why: "only its promise is there"})
		}
	}
}

var aSelf = regexp.MustCompile(`\b` + selfType + `\b`)

// proves notes a law of an interface that a type has no proof of.
func (n *Needs) proves(at core.Pos, d *typeDecl, of *interfaceDecl, law *fnDecl) {
	self := strings.TrimSuffix(d.Name, stored)
	var params []string
	for _, p := range d.params {
		params = append(params, p.name)
	}
	whole := self
	if len(params) > 0 {
		whole += "[" + strings.Join(params, ", ") + "]"
	}
	var given []string
	for _, p := range law.Params {
		word := map[bool]string{true: "ghost "}[p.Ghost]
		if p.Name == "self" {
			given = append(given, word+p.Name)
			continue
		}
		given = append(given, word+p.Name+": "+aSelf.ReplaceAllLiteralString(p.Type.Shown(), whole))
	}
	n.Write = append(n.Write, &ToWrite{Name: self + "." + law.Name, Pos: at, Why: of.name + " asks for this proof", Head: "proof " + law.Name + "(" + strings.Join(given, ", ") + ")"})
}

// asCode reads each function that spec.sa says as code. See derived for one that cannot be that.
func (c *checker) asCode(m *module) {
	for _, f := range m.fns {
		if f.lazy && f.spec {
			c.at = context{mod: m}
			c.mistakes.needs.Code[f.Pos] = f.Name
			c.tried(func() { c.fn(f, c.anyTypes(f.params, c.at)) })
			c.work()
		}
	}
}

// cannotRun notes a function whose body code cannot run, and what is wrong first.
func (n *Needs) cannotRun(t *fnDecl, d *core.Diagnostic) {
	n.Write = append(n.Write, &ToWrite{Name: strings.ReplaceAll(t.Name, stored, ""), Pos: t.Pos, Line: d.Pos.Line, Why: d.Message})
}

// marked notes what an interface wants the parameters of a method to be, where spec.sa has them
// in another way.
func (n *Needs) marked(t, asked *fnDecl, by string) {
	w := &ToWrite{Name: t.Name, Pos: t.Pos, Why: by + " asks for these parameters", Shows: asked.Result.Kind == core.Slice || asked.Result.Kind == core.Lent}
	for _, p := range asked.Params {
		w.Marks = append(w.Marks, map[core.Mode]string{core.Own: "move ", core.MutRef: "mut "}[p.Mode])
	}
	n.Write = append(n.Write, w)
}
