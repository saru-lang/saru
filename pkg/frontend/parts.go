package frontend

import (
	"maps"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// portion is what a name stands for: a parameter, or something within it.
type portion struct {
	of     string
	within bool
}

// parting looks for the parameter of which each call of the group gets a part.
type parting struct {
	c     *checker
	name  string
	ps    []core.Param
	group map[string]int
	// left has the parameters of which every call so far had a part, and is nil
	// before the first.
	left map[string]bool
}

// shrinks gives the parameter whose size gets smaller with each call that a
// function makes of itself, or "".
func (c *checker) shrinks(name string, ps []core.Param, group map[string]int, body *core.Expr, code []*core.Stmt) string {
	s, known := &parting{c: c, name: name, ps: ps, group: group}, map[string]portion{}
	for _, p := range ps {
		if p.Type.Kind == core.Named {
			known[p.Name] = portion{of: p.Name}
		}
	}
	if body != nil {
		s.expr(body, known)
	}
	s.block(code, known)
	for _, p := range ps {
		if s.left[p.Name] {
			return p.Name
		}
	}
	return ""
}

// from says which parameter a value is portion from.
func (s *parting) from(e *core.Expr, known map[string]portion) portion {
	switch e.Kind {
	case core.Var:
		return known[e.Name]
	case core.Field, core.Index:
		if p := s.from(e.Args[0], known); p.of != "" {
			return portion{p.of, true}
		}
	case core.Model, core.Borrow, core.Shown:
		return s.from(e.Args[0], known)
	}
	return portion{}
}

func (s *parting) binds(a *core.Arm, of portion, known map[string]portion) map[string]portion {
	if of.of == "" {
		return known
	}
	known = maps.Clone(known)
	for _, n := range a.Binds {
		known[n] = portion{of.of, true}
	}
	return known
}

func (s *parting) expr(e *core.Expr, known map[string]portion) {
	if e.Kind == core.Call && s.group[e.Name] == s.group[s.name] {
		got := map[string]bool{}
		for i, a := range e.Args {
			// The def of a sum or a list takes the list whose elements it gives on.
			if p := s.from(a, known); p.within && (e.Name != s.name || s.ps[i].Name == p.of) {
				got[p.of] = true
			}
		}
		if s.left == nil {
			s.left = got
		}
		if e.Name != s.name && !slices.Contains(slices.Collect(maps.Values(s.c.gathers)), e.Name) {
			clear(s.left)
		}
		maps.DeleteFunc(s.left, func(n string, _ bool) bool { return !got[n] })
	}
	for i, a := range e.Args {
		if e.Kind == core.LetIn && i == 1 {
			known = maps.Clone(known)
			known[e.Name] = s.from(e.Args[0], known)
		}
		s.expr(a, known)
	}
	for _, a := range e.Arms {
		s.expr(a.Result, s.binds(a, s.from(e.Args[0], known), known))
	}
}

func (s *parting) block(b []*core.Stmt, known map[string]portion) {
	known = maps.Clone(known)
	for _, x := range b {
		if x.Expr != nil {
			s.expr(x.Expr, known)
		}
		if x.Kind == core.Let {
			known[x.Name] = portion{}
			if x.Expr != nil {
				known[x.Name] = s.from(x.Expr, known)
			}
		}
		s.block(x.Then, known)
		s.block(x.Else, known)
		for _, a := range x.Arms {
			s.block(a.Body, s.binds(a, s.from(x.Expr, known), known))
		}
	}
}
