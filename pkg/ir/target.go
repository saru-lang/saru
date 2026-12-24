package ir

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// decided gives the program for one target: code that only runs elsewhere is
// gone, and with it the calls that this target may not have.
func decided(prog *core.Program, target string) *core.Program {
	out := *prog
	out.Fns = slices.Clone(prog.Fns)
	out.Index()
	for i, f := range prog.Fns {
		if tests := false; !f.Proof {
			statements(f.Body, func(*core.Stmt) {}, func(e *core.Expr) { tests = tests || e.Kind == core.Truth && e.Name == core.OnLinux })
			if tests {
				g := *f
				g.Body = decide(f.Body, target)
				out.Replace(i, &g)
			}
		}
	}
	return &out
}

// decide copies the statements that can run.
func decide(b []*core.Stmt, target string) []*core.Stmt {
	var out []*core.Stmt
	for _, s := range b {
		if s.Ghost {
			continue
		}
		c := *s
		c.Expr, c.Place = known(s.Expr, target), known(s.Place, target)
		if s.Kind == core.If && c.Expr.Kind == core.Truth {
			chosen := s.Else
			if c.Expr.Endless() {
				chosen = s.Then
			}
			more := decide(chosen, target)
			if out = append(out, more...); leaves(more) {
				return out
			}
			continue
		}
		c.Then, c.Else, c.Arms = decide(s.Then, target), decide(s.Else, target), nil
		for _, a := range s.Arms {
			arm := *a
			arm.Body = decide(a.Body, target)
			c.Arms = append(c.Arms, &arm)
		}
		if out = append(out, &c); leaves(out) {
			return out
		}
	}
	return out
}

// leaves says that nothing after these statements runs.
func leaves(b []*core.Stmt) bool {
	return len(b) > 0 && (b[len(b)-1].Kind == core.Return || b[len(b)-1].Kind == core.Break)
}

// known copies an expression without the parts that never run on the target.
func known(e *core.Expr, target string) *core.Expr {
	if e == nil {
		return nil
	}
	c := *e
	truth := func(is bool) *core.Expr {
		return &core.Expr{Kind: core.Truth, Pos: e.Pos, Type: e.Type, Name: map[bool]string{true: "True", false: "False"}[is]}
	}
	if e.Kind == core.Truth && e.Name == core.OnLinux {
		return truth(target == core.Linux)
	}
	c.Args = make([]*core.Expr, len(e.Args))
	for i, a := range e.Args {
		c.Args[i] = known(a, target)
	}
	if len(c.Args) == 0 || c.Args[0].Kind != core.Truth {
		return &c
	}
	switch is := c.Args[0].Endless(); e.Kind {
	case core.Not:
		return truth(!is)
	case core.And, core.Or:
		if is == (e.Kind == core.And) {
			return c.Args[1]
		}
		return truth(is)
	case core.Cond:
		if is {
			return c.Args[1]
		}
		return c.Args[2]
	}
	return &c
}
