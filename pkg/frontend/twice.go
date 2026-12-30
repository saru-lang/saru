package frontend

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Some forms have a part that is written once and read twice: the middle of a < b < c, the list of
// xs[i:], and the place of xs[i] += 1. That makes no difference to what they give, but a call there
// that does something outside of the program would do it twice.

// actsOnce refuses such a call.
func (c *checker) actsOnce() {
	for _, f := range c.prog.Fns {
		if !f.Proof && f.Acts != core.Quiet {
			c.actOnce(f.Body)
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
