package frontend

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Idle is a function that no code computes and that nothing uses: one of spec.sa without an
// impl, or a helper.
type Idle struct {
	Pos  core.Pos
	Name string
	// Runs says that code could call it as it is, and Def what it says, with its
	// require, which a program does not have of a function that is not in it.
	Runs     bool
	Why      *core.Diagnostic // why it cannot
	Def      *core.Def
	Requires []*core.Expr
}

// IdleOnes says of functions of a package without a mistake, which are given by the names
// of their defs, whether code could call them. Reading them as code would make them a
// part of the program, so the package is read once more, and prog is only for trying them.
func IdleOnes(root *Package, lib Library, names []string) (prog *core.Program, out []*Idle) {
	s := &mistakes{clear: map[string]bool{}, meant: map[core.Pos]bool{}, files: root.Files, unused: map[string][]*core.Diagnostic{}}
	for _, n := range names {
		s.idle = append(s.idle, &Idle{Name: n})
	}
	prog, _, bad := load(root, lib, nil, s, nil)
	if bad != nil || prog == nil {
		return nil, nil
	}
	for _, x := range s.idle {
		if x.Def != nil {
			out = append(out, x)
		}
	}
	return prog, out
}

func (c *checker) idleOnes() {
	for _, x := range c.mistakes.idle {
		full, _, _ := strings.Cut(x.Name, "[")
		d, f := c.defs[full], c.fns[full]
		if d == nil || f == nil {
			continue
		}
		at := context{mod: d.mod}
		any := c.anyTypes(d.params, at)
		if !c.tried(func() {
			c.at = at
			x.Pos, x.Def = d.Pos, c.def(d, any)
			s := c.specs[full]
			if s == nil {
				return
			}
			c.in(s.decl.context(any), func() {
				c.later(func() {
					c.begin(x.Def.Params, d.Pos)
					for _, e := range s.Requires {
						x.Requires = append(x.Requires, c.ghost(duplicate(e), boolean))
					}
				})
			})
			c.work()
		}) {
			x.Def = nil
			continue
		}
		before := len(c.mistakes.left)
		c.at = at
		x.Runs = c.tried(func() {
			c.fn(f, any)
			c.work()
		}) && len(c.mistakes.left) == before
		if len(c.mistakes.left) > before {
			x.Why = c.mistakes.left[before]
		}
	}
}

// offers says that others may use what a def says.
func (c *checker) offers(t *defDecl) bool {
	if _, public := t.mod.pubs[t.Name]; public {
		return true
	}
	owner, _, method := strings.Cut(t.Name, ".")
	if !method {
		return false
	}
	if _, public := t.mod.pubs[owner]; public {
		return true
	}
	of := c.types[t.mod.full(owner)]
	return of == nil || of.logic == nil || len(of.logic.implements) > 0
}
