package verify

import (
	"path"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// outsider says how the values look to a function that cannot see all of their fields: one of
// a Map has a table, and whoever only uses it knows the list of entries that it stands for.
type outsider struct {
	g    *gen
	home string
	// closed has the types of other modules that stand for something else, by their sort,
	// and speaks the sorts of what these stand for.
	closed map[kernel.Sort]*core.TypeDecl
	speaks map[kernel.Sort]bool
}

// farthest is how many terms are looked at to find the value that one is the meaning of.
const farthest = 64

func (o *Obligation) outsider() *outsider {
	if o.from == nil || o.from.fn == nil {
		return nil
	}
	s := &outsider{g: o.from.g.apart(o.Env), home: path.Dir(o.from.fn.Pos.File), closed: map[kernel.Sort]*core.TypeDecl{}, speaks: map[kernel.Sort]bool{}}
	for _, t := range s.g.prog.Types {
		if t.Closed(s.home) {
			s.closed[kernel.Sort(t.Name)] = t
			s.speaks[s.g.sortOf(t.Model.Type)] = true
		}
	}
	return s
}

// of gives the value that t is the meaning of, or nil if there is none that is closed.
func (s *outsider) of(t *kernel.Term) *kernel.Term {
	if s == nil || !s.speaks[t.Sort] {
		return nil
	}
	left := farthest
	var find func(in *kernel.Term) *kernel.Term
	find = func(in *kernel.Term) *kernel.Term {
		if left--; left < 0 {
			return nil
		}
		if in.Op == kernel.OpField {
			x := in.Args[0]
			if d := s.closed[x.Sort]; d != nil && s.g.sortOf(d.Model.Type) == t.Sort && s.g.meaning(d.Model, env{"self": x}).Key() == t.Key() {
				return x
			}
		}
		for _, a := range in.Args {
			if x := find(a); x != nil {
				return x
			}
		}
		return nil
	}
	return find(t)
}

// hides says that t is a field that the function at hand cannot name.
func (s *outsider) hides(t *kernel.Term) bool {
	if s == nil || t.Op != kernel.OpField {
		return false
	}
	d := s.closed[t.Args[0].Sort]
	return d != nil && d.Logic[t.Variant].Fields[t.Index].Private
}

// called gives the name that a program has for a place, and "" for one without a name.
func called(e *core.Expr) string {
	switch e.Kind {
	case core.Var:
		return base(e.Name)
	case core.Shown:
		return called(e.Args[0])
	case core.Field, core.Index:
		of := called(e.Args[0])
		if of == "" {
			return ""
		}
		if e.Kind == core.Index {
			return of + "[…]"
		}
		return of + "." + e.Name
	}
	return ""
}
