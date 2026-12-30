package ir

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// known says which of the truths that the toolchain sets hold.
type known map[string]bool

// decided gives the program for one target: code that only runs elsewhere is gone,
// and with it the calls that this target may not have. So is what only a program with
// a channel or a coroutine that may fail alone needs, if entry leads to none.
func decided(prog *core.Program, entry *core.Fn, target string) *core.Program {
	libraries := func(e *core.Expr) bool { return e.Kind == core.Call && prog.Fn(e.Name).On[target].Library != "" }
	k := known{
		core.OnLinux: target != core.MacOS, core.OnX86: target == core.LinuxX86, core.WithChannels: leads(prog, entry, channels),
		core.WithGuards: leads(prog, entry, guards), core.WithLibraries: leads(prog, entry, libraries),
	}
	out := *prog
	out.Fns = slices.Clone(prog.Fns)
	out.Index()
	for i, f := range prog.Fns {
		runs := false
		if statements(f.Body, func(s *core.Stmt) { runs = runs || s.Runs != nil }, func(*core.Expr) {}); runs && !f.Proof {
			g := *f
			g.Body = running(f.Body)
			out.Replace(i, &g)
			f = &g
		}
		if tests := false; !f.Proof {
			statements(f.Body, func(*core.Stmt) {}, func(e *core.Expr) { tests = tests || e.Settled() })
			if tests {
				g := *f
				g.Body = k.decide(f.Body)
				out.Replace(i, &g)
			}
		}
	}
	return &out
}

// running copies statements with what the program does in the place of some.
func running(b []*core.Stmt) []*core.Stmt {
	if b == nil {
		return nil
	}
	out := make([]*core.Stmt, 0, len(b))
	for _, s := range b {
		if s.Runs != nil {
			out = append(out, running(s.Runs)...)
			continue
		}
		c := *s
		c.Then, c.Else, c.Arms = running(s.Then), running(s.Else), nil
		for _, a := range s.Arms {
			arm := *a
			arm.Body = running(a.Body)
			c.Arms = append(c.Arms, &arm)
		}
		out = append(out, &c)
	}
	return out
}

// decide copies the statements that can run.
func (k known) decide(b []*core.Stmt) []*core.Stmt {
	var out []*core.Stmt
	for _, s := range b {
		if s.Ghost {
			continue
		}
		c := *s
		c.Expr, c.Place = k.value(s.Expr), k.value(s.Place)
		if s.Kind == core.If && c.Expr.Kind == core.Truth && !s.Leads {
			chosen := s.Else
			if c.Expr.Endless() {
				chosen = s.Then
			}
			more := k.decide(chosen)
			if out = append(out, more...); leaves(more) {
				return out
			}
			continue
		}
		c.Then, c.Else, c.Arms = k.decide(s.Then), k.decide(s.Else), nil
		for _, a := range s.Arms {
			arm := *a
			arm.Body = k.decide(a.Body)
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
	if len(b) == 0 {
		return false
	}
	last := b[len(b)-1]
	return last.Kind == core.Return || last.Kind == core.Break || last.Kind == core.Continue || last.Kind == core.Lead || last.Kind == core.If && leaves(last.Then) && leaves(last.Else)
}

// value copies an expression without the parts that never run.
func (k known) value(e *core.Expr) *core.Expr {
	if e == nil {
		return nil
	}
	c := *e
	truth := func(is bool) *core.Expr {
		return &core.Expr{Kind: core.Truth, Pos: e.Pos, Type: e.Type, Name: map[bool]string{true: "True", false: "False"}[is]}
	}
	if e.Settled() {
		return truth(k[e.Name])
	}
	c.Args = make([]*core.Expr, len(e.Args))
	for i, a := range e.Args {
		c.Args[i] = k.value(a)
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

func channels(e *core.Expr) bool { return e.Kind == core.Channel }

// guards says that a coroutine may fail and leave the rest of the program
// running: one that has no name, or one that is asked whether it failed.
func guards(e *core.Expr) bool {
	return e.Kind == core.Start && e.Index == core.NoName ||
		e.Kind == core.Builtin && e.Name == "result" && e.Args[0].Type.Kind == core.Coroutine
}

// leads says whether a function, or what runs when a value is given up, may come
// to an expression of a kind.
func leads(prog *core.Program, entry *core.Fn, is func(*core.Expr) bool) bool {
	seen := map[string]bool{}
	var visit func(f *core.Fn) bool
	visit = func(f *core.Fn) (found bool) {
		if f == nil || seen[f.Name] {
			return false
		}
		seen[f.Name] = true
		statements(f.Body, func(*core.Stmt) {}, func(e *core.Expr) {
			found = found || is(e) || e.Kind == core.Call && visit(prog.Fn(e.Name))
		})
		return found
	}
	if visit(entry) {
		return true
	}
	for _, t := range prog.Types {
		if t.Drop != "" && !prog.Generic(prog.Fn(t.Drop).Params[0].Type) && visit(prog.Fn(t.Drop)) {
			return true
		}
	}
	return false
}
