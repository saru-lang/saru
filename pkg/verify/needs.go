package verify

import (
	"fmt"
	"path"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// takesInduction says by what measure a lemma, a law or a proof needs an induction that nobody
// began, and what to say then. It is silent where the proof calls a lemma, since that may
// have the induction.
func (o *Obligation) takesInduction() (measure, note string) {
	if o.from == nil || o.What == "" {
		return "", ""
	}
	f, g := o.from.fn, o.from.g.apart(o.from.env)
	if !f.Proof || len(f.Decreases) > 0 || slices.ContainsFunc(f.Calls, func(n string) bool { to := g.prog.Fn(n); return to != nil && to.Proof }) {
		return "", ""
	}
	g.fn, g.entry = f, env{}
	for _, p := range f.Params {
		g.entry[p.Name] = kernel.Var(p.Name, g.sortOf(p.Type))
	}
	calls, w := g.recursive(f), o.reads()
	for _, t := range calls {
		if !contains(o.Sequent.Goal, t) || slices.ContainsFunc(o.Sequent.Hyps, func(h *kernel.Term) bool { return contains(h, t) }) {
			continue // what is known of it already is where the steps go on from
		}
		d, in := g.prog.Def(t.Name), env{}
		for i, p := range d.Params {
			in[p.Name] = t.Args[i]
		}
		by := g.meaning(d.Decreases[0], in)
		over := g.parameter(f, by)
		if over == "" {
			continue
		}
		measure = bare(w.write(by))
		note = fmt.Sprintf("%s calls itself, so what holds for every %s takes an induction", bare(w.write(t)), over)
		if wide, any := g.widened(t, calls); wide != nil {
			note += fmt.Sprintf(", and what is smaller stands within a longer text there; begin with a lemma with `decreases %s` that says what %s gives for any %s", measure, bare(w.write(wide)), strings.Join(any, ", "))
		} else {
			note += fmt.Sprintf("; with `decreases %s` a proof may use what it shows for all that is smaller", measure)
		}
		return measure, note
	}
	return "", ""
}

// parameter names the parameter of f that is all that a measure depends on and that a call has
// as it is, or none.
func (g *gen) parameter(f *core.Fn, measure *kernel.Term) string {
	if measure.Op == kernel.OpRank || measure.Op == kernel.OpLen {
		measure = measure.Args[0]
	}
	for _, p := range f.Params {
		if measure.Op == kernel.OpVar && measure.Key() == g.entry[p.Name].Key() {
			return p.Name
		}
	}
	return ""
}

// widened gives a call that reads what t writes from its first place on, as it is in the middle
// of a text, and names what may be anything then.
func (g *gen) widened(t *kernel.Term, calls []*kernel.Term) (wide *kernel.Term, any []string) {
	for _, c := range calls {
		d := g.prog.Def(c.Name)
		own, moves := g.variables(d), g.moves(d)
		measure := g.meaning(d.Decreases[0], own)
		for i, p := range d.Params {
			text := own[p.Name]
			if text.Sort.Elem() == "" || moves[p.Name] || c.Args[i].Key() == t.Key() || !contains(c.Args[i], t) {
				continue
			}
			before, after := kernel.Var("before", text.Sort), kernel.Var("after", text.Sort)
			args, placed := slices.Clone(c.Args), false
			args[i], any = kernel.Concat(kernel.Concat(before, args[i]), after), []string{"before", "after"}
			for j, q := range d.Params {
				n := kernel.Constant(args[j])
				if j == i || !moves[q.Name] || len(args[j].Free()) > 0 {
					continue
				}
				if n != nil && n.Sign() == 0 && kernel.Sub(kernel.Len(text), own[q.Name]).Key() == measure.Key() {
					args[j], placed = kernel.Len(before), true
				} else {
					args[j], any = own[q.Name], append(any, q.Name)
				}
			}
			if placed {
				return kernel.App(c.Name, c.Sort, args...), any
			}
		}
	}
	return nil, nil
}

func (g *gen) variables(d *core.Def) env {
	own := env{}
	for _, p := range d.Params {
		own[p.Name] = kernel.Var(p.Name, g.sortOf(p.Type))
	}
	return own
}

// moves says which parameters are others in the calls that d and those that it calls in a circle
// make of each other.
func (g *gen) moves(d *core.Def) map[string]bool {
	out := map[string]bool{}
	for _, x := range g.prog.Defs {
		if x.Group != d.Group || x.Body == nil {
			continue
		}
		g.term(x.Body, g.variables(x), nil, func(e *core.Expr, _, args []*kernel.Term) {
			to := g.prog.Def(e.Name)
			if to == nil || to.Group != d.Group {
				return
			}
			for i, p := range to.Params {
				if args[i].Op != kernel.OpVar || args[i].Name != p.Name {
					out[p.Name] = true
				}
			}
		})
	}
	return out
}

// contains says that part is in t. It looks at each part once, since terms share theirs.
func contains(t, part *kernel.Term) bool {
	been, key := map[*kernel.Term]bool{}, part.Key()
	var in func(t *kernel.Term) bool
	in = func(t *kernel.Term) bool {
		if been[t] {
			return false
		}
		been[t] = true
		return t.Key() == key || slices.ContainsFunc(t.Args, in)
	}
	return in(t)
}

// runsAsWritten says that code runs what a spec says a function is, and from where, if that is
// what the claim is about.
func (o *Obligation) runsAsWritten() string {
	if o.from == nil || o.from.fn.Proof || path.Base(o.from.fn.Pos.File) != "spec.sa" || o.Pos.File != o.from.fn.Pos.File {
		return ""
	}
	fns, name := o.from.g.prog.Fns, core.PlainName(o.from.fn.Name)
	why := ""
	for seen, by := map[string]bool{}, []*core.Fn{o.from.fn}; len(by) > 0 && why == ""; by = by[1:] {
		for _, f := range fns {
			if f.Proof || seen[f.Name] || f.Instance || !slices.Contains(f.Calls, by[0].Name) {
				continue
			}
			seen[f.Name] = true
			if path.Base(f.Pos.File) == "spec.sa" {
				by = append(by, f)
				continue
			}
			if why = fmt.Sprintf(", because %s calls it at %s", core.PlainName(f.Name), callIn(f.Body, by[0].Name)); by[0] != o.from.fn {
				why = fmt.Sprintf(", because %s calls %s at %s", core.PlainName(f.Name), core.PlainName(by[0].Name), callIn(f.Body, by[0].Name))
			}
			break
		}
	}
	return fmt.Sprintf("code runs %s as it is written here%s; an impl of it in another file may compute the same another way, or prove first what this takes", name, why)
}

// callIn finds the first call of a function in a body.
func callIn(b []*core.Stmt, name string) (at core.Pos) {
	inBody(b, func(e *core.Expr) bool {
		if e.Name == name && (e.Kind == core.Call || e.Kind == core.Start) {
			at = e.Pos
			return true
		}
		return false
	})
	return at
}

// inBody shows is each expression of a body, down to its parts, until it says yes.
func inBody(b []*core.Stmt, is func(*core.Expr) bool) bool {
	return slices.ContainsFunc(b, func(s *core.Stmt) bool {
		return inside(s.Expr, is) || inside(s.Place, is) || inBody(s.Then, is) || inBody(s.Else, is) ||
			slices.ContainsFunc(s.Arms, func(a *core.Arm) bool { return inBody(a.Body, is) })
	})
}

func inside(e *core.Expr, is func(*core.Expr) bool) bool {
	return e != nil && (is(e) || slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return inside(a, is) }) ||
		slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return inside(a.Result, is) }))
}
