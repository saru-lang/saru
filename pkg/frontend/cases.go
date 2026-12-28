package frontend

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A fact says that a value is one case of a choice. Behind a is Sent and, a.data is the field
// of Sent, even if other cases have one of that name. This only chooses what a.data means. That
// the value is this case is still shown by a proof, so a fact that is no longer true lets
// nothing false through.
type fact struct {
	of, root string // the value as it reads, and the variable that it begins with
	variant  int
}

// factsOf gives what is known where e, which was checked, is true, or where it is false.
func factsOf(e *core.Expr, holds bool) []*fact {
	switch e.Kind {
	case core.Not:
		return factsOf(e.Args[0], !holds)
	case core.And, core.Or: // a implies b is not a or b
		if holds == (e.Kind == core.And) {
			return append(factsOf(e.Args[0], holds), factsOf(e.Args[1], holds)...)
		}
	case core.Is:
		if holds {
			f := &fact{of: render(unlent(e.Args[0])), variant: e.Variant}
			if root := core.Root(e.Args[0]); root != nil {
				f.root = root.Name
			}
			return []*fact{f}
		}
	}
	return nil
}

// unlent leaves out that a value is only looked at.
func unlent(e *core.Expr) *core.Expr {
	switch e.Kind {
	case core.Shown, core.Borrow:
		return unlent(e.Args[0])
	case core.Field, core.Index:
		out := *e
		out.Args = slices.Clone(e.Args)
		out.Args[0] = unlent(e.Args[0])
		return &out
	}
	return e
}

// knowing checks what runs where these facts hold too. Of those from before, it leaves the
// ones that still hold.
func (c *checker) knowing(more []*fact, run func()) {
	before := c.facts
	c.facts = slices.Concat(before, more)
	defer func() { c.facts = stillKnown(before, c.facts) }()
	run()
}

func stillKnown(before, now []*fact) []*fact {
	return slices.DeleteFunc(slices.Clone(before), func(f *fact) bool { return !slices.Contains(now, f) })
}

// forget ends what is known of a variable that changes.
func (c *checker) forget(root string) {
	c.facts = slices.DeleteFunc(slices.Clone(c.facts), func(f *fact) bool { return f.root == root })
}

// granted gives what a require says for what follows it, but not of a parameter that may
// change, since a promise speaks of what it ends as.
func (c *checker) granted(require *core.Expr) []*fact {
	return slices.DeleteFunc(factsOf(require, true), func(f *fact) bool {
		b := c.byID(f.root)
		return b != nil && b.param && b.mode == core.MutRef
	})
}

// learns notes that these hold from here on.
func (c *checker) learns(more []*fact) { c.facts = slices.Concat(c.facts, more) }

// fromRequires gives what is known in a body from what is required elsewhere. This is looked at
// only when a field needs it.
func (c *checker) fromRequires() (out []*fact) {
	for _, e := range c.requires {
		func() {
			var bad *core.Diagnostic // which is told where the require is checked
			defer core.Catch(&bad)
			c.shadow(func() {
				c.requires, c.facts = nil, out
				out = append(out, c.granted(c.ghost(duplicate(e), boolean))...)
			})
		}()
	}
	return out
}

// knownCase gives the case that a value is known to be, or -1.
func (c *checker) knownCase(e *core.Expr) int {
	of := render(unlent(e))
	for _, f := range slices.Backward(slices.Concat(c.fromRequires(), c.facts)) {
		if f.of == of {
			return f.variant
		}
	}
	return -1
}

// asWritten gives a value as its name and fields read in the program.
func asWritten(e *core.Expr) string {
	switch e = unlent(e); e.Kind {
	case core.Var:
		name, _, _ := strings.Cut(e.Name, "'")
		return name
	case core.Field:
		return asWritten(e.Args[0]) + "." + e.Name
	case core.Index:
		at := "i"
		if n := e.Args[1]; n.Kind == core.Num {
			at = n.Num.String()
		} else if n.Kind == core.Var {
			at = asWritten(n)
		}
		return asWritten(e.Args[0]) + "[" + at + "]"
	}
	return "x"
}
