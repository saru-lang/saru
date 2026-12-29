package frontend

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A function that spec.sa judges with ensure lines may still say there what it gives:
//
//	fn new() -> Queue:
//	    ensure result == []
//
// Promises and proofs can speak of what such a method gives, as they do of one with a body. It then
// means the other side of that line, which whoever carries it out has to show anyway. Of a method
// whose lines say less, nothing says which value is meant.

// judgedBy gives the def that stands for a method with such a line, or nil.
func (c *checker) judgedBy(full string) *defDecl {
	if d, asked := c.saidBy[full]; asked {
		return d
	}
	if c.saidBy == nil {
		c.saidBy = map[string]*defDecl{}
	}
	c.saidBy[full] = nil
	if f := c.contractOf(full); f != nil {
		if e := f.saysWhat(); e != nil {
			d := f.def()
			d.Body, d.Checks, d.lazy = e, nil, true
			c.saidBy[full] = d
		}
	}
	return c.saidBy[full]
}

// contractOf finds the ensure lines of a method by its full name.
func (c *checker) contractOf(full string) *fnDecl {
	for _, m := range c.mods {
		for _, f := range m.contracts {
			if m.full(f.Name) == full {
				return f
			}
		}
	}
	return nil
}

// saysWhat gives E for a function with a line ensure result == E, if E does not speak of the result
// again, nor of what the function changes or does.
func (f *fnDecl) saysWhat() *core.Expr {
	if f.Proof || f.Result.Kind == core.Unit || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Mode == core.MutRef || p.Ghost }) {
		return nil
	}
	_, short, _ := cutLast(f.Name)
	var says func(e *core.Expr) bool // something that only holds for a call that was made
	says = func(e *core.Expr) bool {
		return e != nil && (e.Kind == core.Old || e.Kind == core.Var && (e.Name == "result" || e.Name == core.EffectsName) ||
			(e.Kind == core.Call || e.Kind == core.Method) && strings.HasSuffix("."+e.Name, "."+short) ||
			slices.ContainsFunc(e.Args, says) || slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return says(a.Result) || says(a.Guard) }))
	}
	for _, e := range f.Ensures {
		if e.Kind != core.Eq {
			continue
		}
		for i, a := range e.Args {
			if a.Kind == core.Var && a.Name == "result" && !says(e.Args[1-i]) {
				return e.Args[1-i]
			}
		}
	}
	return nil
}

// tableNew gives the full name of a function of Map or Set that takes none of them, as Map.new.
func (c *checker) tableNew(name string) string {
	of := tableOf(name)
	if path := tables[of]; path != "" && !c.at.mod.hasOwn(of) && c.mods[path] != nil {
		return c.mods[path].full(name)
	}
	return ""
}

// steadyBy gives a method of which only ensure lines are known as a promise, as a function outside of
// a type has one, so that unsaid can make a def for it. It gives nil for one that changes something or
// that tells what it does outside, and for a method of a type for any types.
func (c *checker) steadyBy(full string) *specDecl {
	if s, asked := c.steadyAs[full]; asked {
		return s
	}
	if c.steadyAs == nil {
		c.steadyAs = map[string]*specDecl{}
	}
	c.steadyAs[full] = nil
	f := c.contractOf(full)
	if f == nil || f.Proof || len(f.params) > 0 || len(f.Ensures) == 0 || f.Result.Kind == core.Unit ||
		slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Mode == core.MutRef || p.Ghost }) ||
		slices.ContainsFunc(f.Ensures, func(e *core.Expr) bool { return e.Reads(core.EffectsName) }) {
		return nil
	}
	s := &specDecl{decl: f.decl, written: f.Params, from: f, Spec: &core.Spec{Pos: f.Pos, Name: f.Name, Params: meanings(f.Params), Requires: f.Requires, Checks: f.Ensures}}
	s.Result = core.Param{Name: "result", Type: meant(f.Result)}
	c.steadyAs[full] = s
	return s
}

// linked has the code of the methods that steadyBy gave carry out the promise that it made of them.
// The code shows the same as before. But the proof of it now counts as what shows that there is such
// a function, so it does not know what is promised of functions that nothing but their ensure lines
// is known of.
func (c *checker) linked() {
	for _, s := range c.prog.Specs {
		from := c.declares[s].from
		if from == nil {
			continue
		}
		for _, d := range c.fns {
			if d.contract != from {
				continue
			}
			if f := c.prog.Fn(d.mod.full(d.Name)); f != nil && f.Implements == nil {
				f.Implements, f.Requires, f.Ensures = s, nil, f.Ensures[len(from.Ensures):]
			}
		}
	}
}
