package frontend

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// A method of an interface may lead to itself: a group of shapes asks its parts,
// and a function that is kept calls another one that it has. This ends because a
// value is finite and larger than each of its parts. So whatever chooses by the
// type of a value is measured by the size of that value, and so are nameless
// functions, whose values are what they read. The value in a case is smaller
// than the one that the case makes of it, so the step into a case is shown once
// a case is measured by its own size first. All other steps are proved like those
// of any recursion.
//
// A function that calls one it is given, and does not have, shows no such thing.
// That is what every endless call needs that is made of functions alone.

// rung is a function or a def that may be part of a circle of calls.
type rung struct {
	pos       core.Pos
	name      string
	params    []core.Param
	decreases *[]*core.Expr
	nameless  bool
	cases     []string // of a method that chooses
}

// bySize measures the circles that go through a method of an interface or a
// nameless function.
func (c *checker) bySize(all []*rung, group map[string]int, calls map[string][]string) {
	at, most := map[string]*rung{}, map[int]int{}
	circular := func(r *rung) bool {
		return slices.ContainsFunc(calls[r.name], func(n string) bool { g, ok := group[n]; return ok && g == group[r.name] })
	}
	for _, r := range all {
		at[r.name] = r
		if (r.nameless || r.cases != nil) && circular(r) {
			most[group[r.name]] = 1
		}
	}
	if len(most) == 0 {
		return
	}
	for _, r := range all {
		if n, in := most[group[r.name]]; in {
			most[group[r.name]] = max(n, len(*r.decreases))
		}
	}
	for _, r := range all {
		n, in := most[group[r.name]]
		if !in {
			continue
		}
		like := &core.Expr{Pos: r.pos}
		if r.nameless || r.cases != nil {
			*r.decreases = []*core.Expr{built(core.Size, like, integer, variable(like, r.params[0].Name, r.params[0].Type.Logic()))}
		}
		for *r.decreases != nil && len(*r.decreases) < n {
			*r.decreases = append((*r.decreases)[:len(*r.decreases):len(*r.decreases)], whole(like, 0))
		}
	}
	for _, r := range all {
		for _, n := range r.cases {
			if of := at[n]; of != nil && group[n] == group[r.name] && !of.measured() {
				core.Fail(of.pos, "termination", "%s can lead to itself through %s of the values that it has, so it needs a decreases line that begins with size(self)", n, r.name)
			}
		}
	}
}

// measured says whether what comes first in a measure is the size of the value
// that a method is called on. That is the value as it is stored, since this is
// what a case has.
func (r *rung) measured() bool {
	if len(*r.decreases) == 0 || len(r.params) == 0 {
		return false
	}
	size := (*r.decreases)[0]
	if size.Kind != core.Size {
		return false
	}
	of, self := size.Args[0], r.params[0]
	if of.Kind == core.Model {
		of = of.Args[0]
	}
	if of.Kind != core.Var || of.Name != self.Name {
		return false
	}
	if of != size.Args[0] {
		*r.decreases = append([]*core.Expr{built(core.Size, size, integer, of)}, (*r.decreases)[1:]...)
	}
	return true
}

// smallerDefs and smallerFns do this for what proofs know and for code.
func (c *checker) smallerDefs(in circles) {
	cases := map[string][]string{}
	for _, m := range c.mixing {
		for _, d := range m.defs {
			names := []string{}
			for _, x := range d.cases {
				names = append(names, x.Name)
			}
			cases[d.d.Name] = names
		}
	}
	var all []*rung
	for _, d := range c.prog.Defs {
		all = append(all, &rung{d.Pos, d.Name, d.Params, &d.Decreases, c.brief[d.Name], cases[d.Name]})
	}
	c.bySize(all, in.group, in.calls)
}

func (c *checker) smallerFns(group map[string]int, calls map[string][]string) {
	cases := map[string][]string{}
	for _, m := range c.mixing {
		for _, f := range m.fns {
			names := []string{}
			for i, x := range f.cases {
				names = append(names, x.Name)
				if group[x.Name] == group[f.f.Name] {
					c.seenWhole(m, m.codes[i].t, x)
				}
			}
			cases[f.f.Name] = names
		}
	}
	var all []*rung
	for _, f := range c.prog.Fns {
		t, _ := c.source[ofCode+f.Name].(*fnDecl)
		all = append(all, &rung{f.Pos, f.Name, f.Params, &f.Decreases, t != nil && t.nameless, cases[f.Name]})
	}
	c.bySize(all, group, calls)
}

// seenWhole requires that proofs see all of a value whose method can lead to
// itself. The size of a value is that of what proofs take it for, and one that
// stands for another can hide a value of the interface from them, which then may
// be the larger one.
func (c *checker) seenWhole(m *mixed, t *core.Type, f *core.Fn) {
	if m.of.sig == nil {
		if !core.Same(c.stands(t), t.Logic()) {
			core.Fail(f.Pos, "termination", "%s can lead to itself through values of %s, and a %s stands for something else than it stores, so its size does not show that this ends", f.Name, m.of.name, t)
		}
		return
	}
	for _, q := range c.prog.Type(t.Name).Machine[0].Fields {
		if !core.Same(c.stands(q.Type), q.Type.Logic()) {
			core.Fail(f.Pos, "termination", "this function can lead to itself through functions that are kept, and it uses a %s, which does not show all that it has; take what it needs from that before", q.Type)
		}
	}
}
