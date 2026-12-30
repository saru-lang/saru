package frontend

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// middle has what a chain of comparisons compares twice, as f(x) in a <= f(x) < b, computed once: it
// gets a name ahead of the statement, and so does what stands ahead of it. Where the chain may not
// run or runs again there is no such place, so the call stands there twice, and actsOnce refuses
// one that does something outside of the program.
func (c *checker) middle(e *core.Expr) {
	if e.Kind != core.And || c.maybe > 0 {
		return
	}
	first, next := e.Args[0], e.Args[1]
	if first.Kind == core.And {
		c.middle(first)
		first = first.Args[1]
	}
	if len(first.Args) != 2 || len(next.Args) != 2 {
		return
	}
	for i := range first.Args {
		m := &first.Args[i]
		k := slices.IndexFunc(next.Args, func(x *core.Expr) bool { return x.Pos == (*m).Pos && x.Kind == (*m).Kind })
		if k < 0 || !calls(*m) {
			continue
		}
		if ahead := &first.Args[1-i]; calls(*ahead) {
			*ahead = c.hoist(c.value(*ahead, nil))
		}
		*m = c.hoist(c.value(*m, nil))
		again := **m
		next.Args[k] = &again
		return
	}
}

// Some forms have a part that is written once and read twice: the middle of a < b < c, the list of
// xs[i:], and the place of xs[i] += 1. That makes no difference to what they give, but a call there
// that does something outside of the program would do it twice.

// actsOnce refuses such a call.
func (c *checker) actsOnce() {
	for _, f := range c.prog.Fns {
		if !f.Proof && f.Acts != core.Quiet {
			c.actOnce(f.Body)
		}
		if !f.Proof && f.Acts == core.DoesAct {
			c.actInOrder(f.Body, &steps{of: c})
		}
	}
}

func (c *checker) actOnce(b []*core.Stmt) {
	met := map[core.Pos]bool{}
	var in func(e *core.Expr)
	in = func(e *core.Expr) {
		if e == nil {
			return
		}
		if f := c.prog.Fn(e.Name); e.Kind == core.Call && f != nil && f.Acts != core.Quiet {
			if met[e.Pos] {
				core.Fail(e.Pos, "nested-call", "%s does something outside of the program, and would do it twice here; give what it gives a name in a line of its own ahead of this", core.Plain(f.Name))
			}
			met[e.Pos] = true
		}
		for _, a := range e.Args {
			in(a)
		}
	}
	for _, s := range b {
		if !s.Ghost {
			in(s.Expr)
			in(s.Place)
		}
		// What a statement needs ahead of it belongs to it.
		if s.Kind != core.Let || !strings.HasPrefix(s.Name, ".held") {
			clear(met)
		}
		c.actOnce(s.Then)
		c.actOnce(s.Else)
		for _, a := range s.Arms {
			c.actOnce(a.Body)
		}
	}
}

// steps are the calls of a statement that do something outside of the program, in the order in
// which they run. Of those that an interface promises nobody knows it, and so they do not count. What a statement only looks at is made ahead of it, and so is what it tries.
type steps struct {
	of    *checker
	calls []step
	// from says which of them give the value of a name that only this statement has.
	from map[string][]int
}

type step struct {
	call *core.Expr
	// after has those that give it something or say whether it runs, so that nobody expects
	// another order.
	after []int
}

// actInOrder refuses a statement in which two such calls run in another order than they stand.
// The first one may have begun ahead of b.
func (c *checker) actInOrder(b []*core.Stmt, had *steps) {
	for _, s := range b {
		if s.Ghost {
			continue
		}
		made := had.read(s.Expr)
		switch {
		case s.Kind == core.Let && (s.Within || strings.HasPrefix(s.Name, ".held")):
			had.give(s.Name, made)
			continue
		case s.Kind == core.Block && len(s.Then) > 0 && s.Then[0].Within:
			c.actInOrder(s.Then, had)
		case s.Kind == core.Match && s.Try && s.Within:
			for _, n := range s.Arms[0].Binds {
				had.give(n, made)
			}
			c.actInOrder(s.Arms[0].Body, had)
			c.actInOrder(s.Arms[1].Body, &steps{of: c})
		default:
			had.read(s.Place)
			had.settle()
			c.actInOrder(s.Then, &steps{of: c})
			c.actInOrder(s.Else, &steps{of: c})
			for _, a := range s.Arms {
				c.actInOrder(a.Body, &steps{of: c})
			}
		}
		had = &steps{of: c}
	}
}

func (s *steps) give(name string, made []int) {
	if s.from == nil {
		s.from = map[string][]int{}
	}
	s.from[name] = made
}

// read adds the calls in an expression, and gives those that it takes its value from.
func (s *steps) read(e *core.Expr) (made []int) {
	if e == nil {
		return nil
	}
	if e.Kind == core.Var {
		return s.from[e.Name]
	}
	parts := e.Args
	for _, a := range e.Arms {
		parts = append(parts[:len(parts):len(parts)], a.Result)
	}
	for _, a := range parts {
		first := len(s.calls)
		more := s.read(a)
		switch e.Kind {
		case core.Cond, core.Case, core.LetIn, core.Each, core.All, core.Any, core.Total, core.Lambda:
			for i := first; i < len(s.calls); i++ {
				s.calls[i].after = append(s.calls[i].after, made...)
			}
		}
		made = append(made[:len(made):len(made)], more...)
	}
	if f := s.of.prog.Fn(e.Name); e.Kind == core.Call && f != nil && f.Acts == core.DoesAct {
		s.calls = append(s.calls, step{e, made})
		made = append(made[:len(made):len(made)], len(s.calls)-1)
	}
	return made
}

func (s *steps) settle() {
	for i, late := range s.calls {
		for k, early := range s.calls[:i] {
			a, b := early.call.Pos, late.call.Pos
			if a.File != b.File || a.Made != 0 || b.Made != 0 || !b.Before(a) || slices.Contains(late.after, k) {
				continue
			}
			first, then := core.Plain(late.call.Name), core.Plain(early.call.Name)
			core.Fail(b, "nested-call", "%s and %s do something outside of the program, and %s would run ahead of %s here, though it stands behind it; give what %s gives a name in a line of its own ahead of this", first, then, then, first, first)
		}
	}
}
