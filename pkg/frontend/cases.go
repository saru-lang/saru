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

// knownCase gives the case that a value is known to be, or -1.
func (c *checker) knownCase(e *core.Expr) int {
	if len(c.facts) == 0 {
		return -1
	}
	of := render(unlent(e))
	for _, f := range slices.Backward(c.facts) {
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
	}
	return "x"
}
