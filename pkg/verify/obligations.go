package verify

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// Obligations lists everything that must hold for the program to be correct.
// It leaves out the standard library when that was proved before.
func Obligations(prog *core.Program, stdProved bool) []*Obligation {
	out, _ := claims(prog, stdProved, nil, nil)
	return out
}

// claims gives the obligations of the functions that among names by their place, or of all,
// and the doubts whether they say anything.
func claims(prog *core.Program, stdProved bool, allowed map[string]int, among func(core.Pos) bool) (out []*Obligation, doubts []*doubt) {
	defer func() {
		switch why := recover().(type) {
		case nil:
		case notAsLifted:
			g := &gen{env: &kernel.Env{}}
			o := g.broken(why.name, why.pos, "the form in which claims have "+core.Plain(why.name)+" "+why.why)
			o.alone = true
			out, doubts = []*Obligation{o}, nil
		default:
			panic(why)
		}
	}()
	g := declared(prog, stdProved, nil)
	rests := g.rests()
	early, humble := g.shielded(rests)
	plain, blind := g.env, g.blind(rests)
	told := map[bool]map[string]*kernel.Env{false: {}, true: {}}
	for _, f := range prog.Fns {
		if among != nil && !among(f.Pos) {
			continue
		}
		if !f.Instance && !f.Extern && !f.Embeds && !f.Missing && (f.Asked || !g.shown(f.Pos)) {
			low, base := humble[f.Pos], plain
			if low {
				base = blind
			}
			if g.env = base; !early[f.Pos] {
				known := told[low]
				if known[f.Module] == nil {
					known[f.Module] = g.told(f.Module, func(s *core.Spec) bool { return !low || !rests[s.About] })
				}
				g.env = known[f.Module]
			}
			first := len(g.out)
			g.most = max(FunctionLimit, allowed[f.Name])
			from := g.functionWithin(f, first)
			for i, o := range g.out[first:] {
				o.from, o.nth = from, i
			}
		}
	}
	out, g.out = g.out, nil // each function has g, and would keep the claims of all others
	return out, g.doubts
}

// shown says that what is at a place was proved with the toolchain.
func (g *gen) shown(at core.Pos) bool {
	return g.stdProved && strings.HasPrefix(at.File, "std/")
}

// about lists the laws that are for a def and the proofs of these. One of the
// module at hand that has no proof yet says nothing.
func (g *gen) about(visit func(s *core.Spec, by *core.Fn)) {
	for _, f := range g.prog.Fns {
		if s := f.Implements; s != nil && s.About != "" && !f.Instance && (!f.Missing || g.shown(f.Pos)) {
			visit(s, f)
		}
	}
}

// leadsAway has the laws for a function of the library that say much of what it gives. Many claims
// only compare that with itself, and all that such a law speaks of leads a search away from that, so
// they are taken where nothing else is left.
var leadsAway = map[string]bool{
	"sortHasAll for sort": true, "containsByte for contains": true, "findAt for find": true, "findByte for find": true,
	"findLastFinds for findLast": true, "findLastByte for findLast": true, "cutAtByte for cut": true,
}

func isLeft(s *core.Spec) bool {
	short := func(name string) string {
		name, _, _ = strings.Cut(name, "[")
		return name[strings.LastIndexByte(name, '.')+1:]
	}
	return leadsAway[short(s.Name)+" for "+short(s.About)]
}

// told adds to what is known of each def those laws for it that may be used.
// Only the module that has the def looks further than these.
func (g *gen) told(module string, may func(*core.Spec) bool) *kernel.Env {
	out := &kernel.Env{Defs: maps.Clone(g.env.Defs), Data: g.env.Data, Opaque: g.env.Opaque, Computed: g.env.Computed}
	kept := map[core.Pos]bool{}
	g.about(func(s *core.Spec, _ *core.Fn) { kept[s.Pos] = may(s) })
	for _, s := range g.prog.Specs {
		if s.About == "" || !kept[s.Pos] {
			continue // nothing proves it
		}
		k, at := &kernel.Lemma{Whole: true, Decides: isLeft(s)}, env{}
		for _, p := range s.Params {
			at[p.Name] = kernel.Var(p.Name, g.sortOf(p.Type))
			k.Params = append(k.Params, at[p.Name])
		}
		k.Claim = kernel.And(g.meanings(s.Checks, at)...)
		if when := append(claimsOf(g.lastingOf(s.Params, at, s.Name)), g.meanings(s.Requires, at)...); len(when) > 0 {
			k.Claim = kernel.Implies(kernel.And(when...), k.Claim)
		}
		admit(out.Defs, g.named(s.About), k)
	}
	for _, d := range g.prog.Defs {
		if of := out.Defs[d.Name]; d.Opaque && d.Module != module && of != nil {
			shut := *of
			shut.Shut, out.Defs[d.Name] = true, &shut
		}
	}
	return out
}

// shielded finds the proofs that some of what is known is kept away from.
func (g *gen) shielded(rests map[string]bool) (early, humble map[core.Pos]bool) {
	g.about(func(_ *core.Spec, f *core.Fn) { g.laws = append(g.laws, f.Pos) })
	for _, f := range g.prog.Fns {
		if f.Implements != nil && f.Implements.Steady {
			g.carried = append(g.carried, f.Pos)
		}
	}
	g.early, g.humble = g.proofsOfLaws(), g.carriers(rests)
	return g.early, g.humble
}

// proofsOfLaws finds the proofs of such laws and all that they use. These cannot
// rest on the laws.
func (g *gen) proofsOfLaws() map[core.Pos]bool {
	var by []*core.Fn
	g.about(func(_ *core.Spec, f *core.Fn) { by = append(by, f) })
	return g.used(by)
}

// carriers finds what carries out the functions without a body and all that this uses.
// These cannot rest on what is promised of functions without a body, because that such
// functions exist follows from them. Nor can the proofs of the laws that these
// may use, which are those for a def that does not rest on functions without a body.
func (g *gen) carriers(rests map[string]bool) map[core.Pos]bool {
	if len(rests) == 0 {
		return nil
	}
	var by []*core.Fn
	for _, f := range g.prog.Fns {
		if f.Implements != nil && f.Implements.Steady {
			by = append(by, f)
		}
	}
	g.about(func(s *core.Spec, f *core.Fn) {
		if !rests[s.About] {
			by = append(by, f)
		}
	})
	return g.used(by)
}

// used gives the places of some functions and of all that they call. Code for
// particular types is where the code for any types is that was proved.
func (g *gen) used(by []*core.Fn) map[core.Pos]bool {
	out, seen := map[core.Pos]bool{}, map[string]bool{}
	for len(by) > 0 {
		f := by[len(by)-1]
		by = by[:len(by)-1]
		if f == nil || seen[f.Name] {
			continue
		}
		seen[f.Name], out[f.Pos] = true, true
		for _, n := range f.Calls {
			by = append(by, g.prog.Fn(n))
		}
	}
	return out
}

// rests names the functions without a body and all defs that speak of them.
func (g *gen) rests() map[string]bool {
	out := map[string]bool{}
	for _, s := range g.prog.Specs {
		if s.Steady {
			out[s.Name] = true
		}
	}
	for again := len(out) > 0; again; {
		again = false
		for n, d := range g.env.Defs {
			if !out[n] && speaks(d, out) {
				out[n], again = true, true
			}
		}
	}
	return out
}

// blind gives an environment in which nothing is known of some defs.
func (g *gen) blind(of map[string]bool) *kernel.Env {
	out := &kernel.Env{Defs: maps.Clone(g.env.Defs), Data: g.env.Data, Opaque: g.env.Opaque, Computed: &sync.Map{}}
	for n := range of {
		if d := out.Defs[n]; d != nil {
			out.Defs[n] = &kernel.Def{Name: d.Name, Params: d.Params, Sort: d.Sort}
		}
	}
	return out
}

// speaks says whether what is known of a def names one of some others.
func speaks(d *kernel.Def, of map[string]bool) bool {
	seen := map[*kernel.Term]bool{}
	var in func(t *kernel.Term) bool
	in = func(t *kernel.Term) bool {
		if t == nil || seen[t] {
			return false
		}
		seen[t] = true
		return t.Op == kernel.OpApp && of[t.Name] || slices.ContainsFunc(t.Args, in)
	}
	return in(d.Body) || in(d.Promise) || slices.ContainsFunc(d.Lemmas, func(l *kernel.Lemma) bool { return in(l.Claim) })
}

// admit has k known of a def. The def itself stays as it is for others that have it.
func admit(defs map[string]*kernel.Def, name string, k *kernel.Lemma) {
	def := *defs[name]
	def.Lemmas = append(def.Lemmas[:len(def.Lemmas):len(def.Lemmas)], k)
	defs[name] = &def
}

// apartFromClaims gives g an environment that no claim holds, so that more can be added to
// it. What terms are computed to be stays the same.
func (g *gen) apartFromClaims() {
	if now := len(g.out) + len(g.doubts); now != g.stated {
		g.env = &kernel.Env{Defs: maps.Clone(g.env.Defs), Data: g.env.Data, Opaque: g.env.Opaque, Computed: g.env.Computed}
		g.stated = now
	}
}

// defs handles functions that call each other. That they end is proved before
// any of their definitions may be used.
func (g *gen) defs(ds []*core.Def) {
	made := map[string]*kernel.Def{}
	for _, d := range ds {
		if g.itself(d) {
			continue
		}
		claimed, doubted := len(g.out), len(g.doubts)
		g.name, g.count, g.skip = d.Name, 0, d.Instance || !d.Asked && g.shown(d.Pos)
		promises := len(d.Checks) > 0
		params := env{}
		def := &kernel.Def{Name: d.Name, Sort: g.sortOf(d.Result), Means: strings.HasPrefix(strings.TrimPrefix(d.Name, "["), core.Meaning)}
		for _, p := range d.Params {
			v := kernel.Var(p.Name, g.sortOf(p.Type))
			params[p.Name] = v
			def.Params = append(def.Params, v)
		}
		promise := func(to *core.Def, at env, out *kernel.Term) *kernel.Term {
			claim := kernel.And(g.meanings(to.Checks, at.with(to.ResultName, out))...)
			if sound := g.sound(to, at); len(sound) > 0 {
				return kernel.Implies(kernel.And(sound...), claim)
			}
			return claim
		}
		// learned holds what the calls met so far promise. Each was shown to be
		// a smaller case, so its promise may be used for this one.
		var learned []lesson
		if d.Body == nil {
			if promises {
				def.Out = kernel.Var(d.ResultName, def.Sort)
				def.Promise = promise(d, params, def.Out)
				if d.Steady {
					def.Within = g.fit(d)
					def.Promise = kernel.Implies(kernel.And(def.Within...), def.Promise)
					if is := equation(d); is != nil {
						only := *d
						if only.Checks = []*core.Expr{is}; len(d.Checks) == 1 {
							def.Promise, def.Within = promise(&only, params, def.Out), nil
						} else {
							def.Promise = kernel.And(promise(&only, params, def.Out), def.Promise)
						}
					}
				}
			}
			def.Nameless = isNameless(g.prog, d) != nil
			made[d.Name] = def
			continue
		}
		rank := g.meanings(d.Decreases, params)
		within := g.within(d, params)
		outside := kernel.App(d.Name+" outside of its require", def.Sort, def.Params...)
		var met seen
		met = func(e *core.Expr, guard, args []*kernel.Term) {
			if d.Lent {
				return
			}
			if e.Kind == core.Make {
				if to := g.lends(e.Type); to != nil && to.Group == d.Group {
					g.term(g.bodyOf(to), g.whichever(to, g.made(e.Type, e.Variant, args)), guard, met)
				}
				return
			}
			to := g.prog.Def(e.Name)
			if to.Group != d.Group {
				return
			}
			at := env{}
			for i, p := range to.Params {
				at[p.Name] = args[i]
			}
			names := map[string]*kernel.Term{}
			for _, f := range append(guard[:len(guard):len(guard)], args...) {
				for _, n := range slices.Sorted(maps.Keys(f.Free())) {
					if kernel.IsBound(n) && names[n] == nil {
						names[n] = g.fresh("any", kernel.Int)
					}
				}
			}
			st := &state{}
			st.assume(usable(learned, guard)...)
			for _, f := range guard {
				st.assume(f.Subst(names))
			}
			next := g.meanings(to.Decreases, at)
			for i := range next {
				next[i] = next[i].Subst(names)
			}
			what := "the recursion of " + d.Name + " ends"
			if of, ok := strings.CutPrefix(d.Name, core.Meaning); ok {
				what = "what a " + core.PlainName(of) + " stands for is made from its parts alone, as it has to be where it holds others of its type"
			}
			g.prove(st, e.Pos, what+g.asLarge(append(slices.Clip(d.Params), to.Params...), next), smaller(next, rank))
			if len(to.Checks) > 0 && len(names) == 0 {
				call := kernel.App(g.named(to.Name), g.sortOf(to.Result), args...)
				learned = append(learned, lesson{guard, promise(to, at, call)})
			}
		}
		def.Body = g.term(d.Body, params, within, met)
		g.isAsLifted(d, params, def.Body)
		if len(within) > 0 {
			def.Body = choose(kernel.And(within...), def.Body, outside)
		}
		if len(d.Checks) > 0 {
			shows := func(guard []*kernel.Term, out *kernel.Term) {
				st := &state{}
				st.assume(g.sound(d, params)...)
				st.assume(usable(learned, guard)...)
				st.assume(guard...)
				for _, e := range d.Checks {
					g.prove(st, e.Pos, "a check of def "+d.Name, g.meaning(e, params.with(d.ResultName, out)))
				}
			}
			g.results(d.Body, params, within, shows)
			if len(within) > 0 {
				shows([]*kernel.Term{kernel.Not(kernel.And(within...))}, outside)
			}
			if promises {
				def.Out = kernel.Var(d.ResultName, def.Sort)
				def.Promise = promise(d, params, def.Out)
			}
		}
		if !slices.ContainsFunc(ds, func(o *core.Def) bool { return o != d && !g.itself(o) }) && g.merged(d, def) {
			g.out, g.doubts = g.out[:claimed], g.doubts[:doubted]
			g.lemmas(d, false)
			return
		}
		if of := g.bodyOf(d); of != d.Body {
			def.Body = g.term(of, params, nil, nil)
		}
		if g.oneOf(d) {
			g.isLikeTheFirst(def, cmp.Or(made[g.named(d.Name)], g.env.Defs[g.named(d.Name)]), d.Pos)
			continue
		}
		made[d.Name] = def
	}
	g.apartFromClaims()
	maps.Copy(g.env.Defs, made)
	for _, d := range ds {
		g.lemmas(d, !g.itself(d) && !g.oneOf(d))
	}
}

// within gives the require of d if d is defined only where that holds. A function
// in a promise has a value for every input, so what it calls of its group has to
// be smaller for every input. Where its measure has a value of a function that
// promises something only within its require, only the require of d can tell that
// this promise holds. Outside of it d then has some value of which nothing is
// known, and calls nothing. What the require says of parameters on which no measure
// rests has no part in this.
//
// An instance does what the generic one does, for which the claims were proved, so
// it is defined at most where that is.
func (g *gen) within(d *core.Def, params env) (out []*kernel.Term) {
	if len(d.Requires) == 0 {
		return nil
	}
	of, leans := g.measured(d)
	if d.Instance {
		generic := g.prog.Def(d.Generic)
		if generic == nil {
			return g.meanings(d.Requires, params)
		}
		more, does := g.measured(generic)
		maps.Copy(of, more)
		leans = leans || does
	}
	if !leans {
		return nil
	}
	for _, e := range d.Requires {
		for _, part := range parts(e) {
			if slices.ContainsFunc(d.Params, func(p core.Param) bool { return of[p.Name] && says(part, p.Name) }) {
				out = append(out, g.meaning(part, params))
			}
		}
	}
	return out
}

// parts gives what has to hold together for e to hold.
func parts(e *core.Expr) []*core.Expr {
	if e.Kind != core.And {
		return []*core.Expr{e}
	}
	return append(parts(e.Args[0]), parts(e.Args[1])...)
}

// says tells whether e speaks of a parameter.
func says(e *core.Expr, name string) bool {
	in := func(e *core.Expr) bool { return says(e, name) }
	return e.Kind == core.Var && e.Name == name || slices.ContainsFunc(e.Args, in) ||
		slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return in(a.Result) })
}

// measured gives the parameters on which the measures of the calls rest that a def
// makes of its group, and says whether one has a value of a function that promises
// something only within its require.
func (g *gen) measured(d *core.Def) (of map[string]bool, leans bool) {
	of, params := map[string]bool{}, env{}
	for _, p := range d.Params {
		params[p.Name] = kernel.Var(p.Name, g.sortOf(p.Type))
	}
	if d.Body == nil {
		return of, false
	}
	var met seen
	met = func(e *core.Expr, _, args []*kernel.Term) {
		if e.Kind == core.Make {
			if to := g.lends(e.Type); to != nil && to.Group == d.Group {
				g.term(g.bodyOf(to), g.whichever(to, g.made(e.Type, e.Variant, args)), nil, met)
			}
			return
		}
		to := g.prog.Def(e.Name)
		if to.Group != d.Group {
			return
		}
		at := env{}
		for i, p := range to.Params {
			at[p.Name] = args[i]
		}
		for _, f := range g.meanings(to.Decreases, at) {
			for n := range f.Free() {
				of[n] = true
			}
			f.Calls(func(name string) {
				by := g.prog.Def(name)
				leans = leans || by != nil && by.Partial
			})
		}
	}
	g.term(d.Body, params, nil, met)
	return of, leans
}

// lends gives the def of a nameless function in a circle, which is measured where one of
// the type t is made.
func (g *gen) lends(t *core.Type) *core.Def {
	if of := g.prog.Type(t.Name); of != nil && of.Lends != "" {
		return g.prog.Def(of.Lends)
	}
	return nil
}

// whichever gives a nameless function its value, and any others for its parameters.
func (g *gen) whichever(d *core.Def, self *kernel.Term) env {
	out := env{}
	for i, p := range d.Params {
		if out[p.Name] = self; i > 0 {
			out[p.Name] = g.fresh(p.Name, g.sortOf(p.Type))
		}
	}
	return out
}

// sound says that what always holds of the types of the parameters does. A check may count on
// that, except on what is said with defs that rest on d in turn, or what a call is taken to
// promise could be more than what is shown. What is told with an opaque def counts if d leads to that
// def, because nothing else about d can rest on it, and whoever uses the promise has to show
// it. For a list made with for it never does: what that promises follows from how it is made,
// and the lemmas that are written for it know nothing of the kind. For a parameter of any type
// it does not count on it, because it was proved without knowing the type. An instance was not
// proved itself, so for it all counts that may have counted for the generic one.
func (g *gen) sound(d *core.Def, at env) (out []*kernel.Term) {
	for _, p := range d.Params {
		if p.Free || p.Type.Kind != core.Named || len(g.prog.Type(p.Type.Name).Always) == 0 {
			continue
		}
		for _, f := range g.always(at[p.Name], p.Type) {
			counts := true
			f.Calls(func(name string) {
				by := g.prog.Def(name)
				if by != nil && by.Opaque && (d.Gathers || !g.leads[d.Name][name]) {
					generic := g.prog.Def(d.Generic)
					counts = counts && !d.Gathers && d.Instance && (generic == nil || g.leads[generic.Name][name])
				}
				counts = counts && (d.Instance || g.env.Defs[name] != nil && !slices.ContainsFunc(d.Circular, func(n string) bool { return n == name || g.named(n) == name }))
			})
			if counts {
				out = append(out, f)
			}
		}
	}
	return out
}

// opaquely gives for each def the opaque ones that it leads to. Those that call each other lead
// to the same, and one that makes a nameless function leads to what that does. A function that
// is given it may come ahead of it, so this goes on until nothing is added.
func opaquely(prog *core.Program) map[string]map[string]bool {
	out := map[string]map[string]bool{}
	calls := map[string]map[string]bool{}
	var in func(d *core.Def, e *core.Expr)
	in = func(d *core.Def, e *core.Expr) {
		if e == nil {
			return
		}
		to := e.Name
		if of := prog.Type(e.Type.Name); e.Kind == core.Make && of != nil {
			to = of.Lends
		}
		if by := prog.Def(to); by != nil && (e.Kind == core.Call || e.Kind == core.Make) {
			calls[d.Name][to] = true
			if by.Opaque {
				out[d.Name][to] = true
			}
		}
		for _, a := range e.Args {
			in(d, a)
		}
		for _, a := range e.Arms {
			in(d, a.Result)
		}
	}
	for _, d := range prog.Defs {
		out[d.Name], calls[d.Name] = map[string]bool{}, map[string]bool{}
		for _, e := range slices.Concat(d.Requires, d.Checks, d.Decreases, []*core.Expr{d.Body}) {
			in(d, e)
		}
	}
	for again := true; again; {
		again = false
		for _, d := range prog.Defs {
			had := len(out[d.Name])
			for to := range calls[d.Name] {
				maps.Copy(out[d.Name], out[to])
			}
			again = again || len(out[d.Name]) > had
		}
	}
	return out
}

// equation finds the promise of a function without a body that says result == E, where E does
// not speak of the result. It is known for all arguments, and not only for those that fit in
// memory, for which the impl shows it: there is always a value that is E, so nothing false
// follows from it. E cannot rest on the function in turn, since the frontend refuses that. What
// else is promised needs an impl to show that there is such a value, and so does a second
// equation, because the two may ask for different ones.
func equation(d *core.Def) *core.Expr {
	for _, c := range d.Checks {
		e := c
		for e.Kind == core.Or { // a require stands ahead of it, as not REQUIRE or CHECK
			e = e.Args[len(e.Args)-1]
		}
		if e.Kind != core.Eq {
			continue
		}
		for i, a := range e.Args {
			if a.Kind == core.Var && a.Name == d.ResultName && !speaksOf(e.Args[1-i], d.ResultName) {
				return c
			}
		}
	}
	return nil
}

func speaksOf(e *core.Expr, name string) bool {
	if e == nil {
		return false
	}
	return e.Kind == core.Var && e.Name == name || slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return speaksOf(a, name) }) ||
		slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return speaksOf(a.Result, name) }) ||
		slices.ContainsFunc(e.Means, func(a *core.Expr) bool { return speaksOf(a, name) })
}

// fit says that the parameters of a function without a body are such as code can
// give it. Of others its impl shows nothing.
func (g *gen) fit(d *core.Def) (out []*kernel.Term) {
	params := d.Params
	for _, f := range g.prog.Fns {
		if f.Implements != nil && f.Implements.Name == d.Name {
			params = f.Params
		}
	}
	for i, p := range params {
		out = append(out, g.fits(kernel.Var(d.Params[i].Name, g.sortOf(p.Type)), p.Type, 0)...)
	}
	return out
}

// fits says that memory can hold v, with all that is in it.
func (g *gen) fits(v *kernel.Term, t *core.Type, depth int) []*kernel.Term {
	switch {
	case t.Kind == core.Int:
		return []*kernel.Term{machineInt(v)}
	case t.IsSeq():
		out := []*kernel.Term{kernel.Le(kernel.Len(v), kernel.Num(maxLen))}
		each := indexOf("each", depth, v)
		for _, f := range g.fits(kernel.At(v, each), t.Elem, depth+1) {
			out = append(out, kernel.Forall(each, kernel.Or(kernel.Not(inRange(v, each)), f)))
		}
		return out
	case t.Kind == core.Lent:
		return g.fits(v, t.Elem, depth)
	case t.Kind != core.Named:
		return g.held(v, t)
	}
	out := g.always(v, t)
	if g.hides(v, t) {
		return append(out, g.ofShown(v, t, func(v *kernel.Term, t *core.Type) []*kernel.Term { return g.fits(v, t, depth) })...)
	}
	shape := g.prog.Type(t.Name).Machine
	if shape == nil {
		shape = g.prog.Type(t.Name).Logic
	}
	for i, w := range shape {
		for k, f := range w.Fields {
			for _, x := range g.fits(g.fieldOf(v, t, i, k, f.Type), f.Type, depth) {
				if len(shape) > 1 {
					x = kernel.Implies(hasTag(v, i), x)
				}
				out = append(out, x)
			}
		}
	}
	return out
}

// lemmas states what is known of a def, or without its own only what is about others.
func (g *gen) lemmas(d *core.Def, own bool) {
	for _, l := range d.Lemmas {
		if own || l.List != "" {
			g.unlessVeiled(func() { g.lemma(d, l) }) // which nobody has then
		}
	}
}

// lemma proves a fact about a def and then admits it.
func (g *gen) lemma(d *core.Def, l *core.Lemma) {
	one := g.each(g.prog.Def(l.List)) // then it is about two defs that go through one list
	if one && g.named(l.About) == g.named(l.Through) {
		return
	}
	// What speaks of several defs was perhaps not proved with any of them.
	if g.skip = false; l.About != "" || d.Asked || !g.shown(d.Pos) {
		g.function(l.Fn)
	}
	form := map[core.Kind]kernel.Op{core.ListOf: kernel.OpPush, core.Concat: kernel.OpConcat, core.Add: kernel.OpConcat, core.Set: kernel.OpSet, core.SliceOf: kernel.OpSlice, core.Call: kernel.OpApp}
	k := &kernel.Lemma{Arg: l.Arg, Form: form[l.Form], Tail: l.Form == core.Add, Tells: l.Tells, List: l.List}
	at := env{}
	for _, p := range l.Fn.Params {
		at[p.Name] = kernel.Var(p.Name, g.sortOf(p.Type))
		k.Params = append(k.Params, at[p.Name])
	}
	if one { // all of it, and not only the start
		n := len(k.Params) - 1
		at[l.Fn.Params[n].Name] = kernel.Len(k.Params[l.Arg])
		k.Params, k.Whole = k.Params[:n], true
	}
	k.Claim = kernel.Implies(kernel.And(g.meanings(l.Fn.Requires, at)...), kernel.And(g.meanings(l.Fn.Ensures, at)...))
	if one {
		g.apartFromClaims()
		admit(g.env.Defs, g.named(l.Through), k)
		return
	}
	g.apartFromClaims()
	about := d.Name
	if l.About != "" {
		about = l.About
	}
	admit(g.env.Defs, g.named(about), k)
}

// lesson is a fact that holds where guard does.
type lesson struct {
	guard []*kernel.Term
	f     *kernel.Term
}

// usable gives the facts learned on the way to a place, whose guards are among
// the conditions that hold there.
func usable(learned []lesson, guard []*kernel.Term) []*kernel.Term {
	holds := map[int]bool{}
	for _, f := range guard {
		holds[f.Key()] = true
	}
	var out []*kernel.Term
next:
	for _, l := range learned {
		for _, f := range l.guard {
			if !holds[f.Key()] {
				continue next
			}
		}
		out = append(out, l.f)
	}
	return out
}

// results lists each value a definition can return and when it does.
func (g *gen) results(e *core.Expr, in env, guard []*kernel.Term, emit func(guard []*kernel.Term, out *kernel.Term)) {
	under := func(f *kernel.Term) []*kernel.Term { return append(guard[:len(guard):len(guard)], f) }
	switch e.Kind {
	case core.Cond:
		c := g.meaning(e.Args[0], in)
		g.results(e.Args[1], in, under(c), emit)
		g.results(e.Args[2], in, under(kernel.Not(c)), emit)
	case core.LetIn:
		g.results(e.Args[1], in.with(e.Name, g.meaning(e.Args[0], in)), guard, emit)
	case core.Case:
		t := g.meaning(e.Args[0], in)
		for _, a := range e.Arms {
			g.results(a.Result, g.bind(a, t, e.Args[0].Type, in), under(g.is(t, e.Args[0].Type, a.Variant)), emit)
		}
	default:
		emit(guard, g.meaning(e, in))
	}
}

type contract struct {
	pos  core.Pos
	what string
	f    *kernel.Term
	// names is what Obligation has.
	names []*kernel.Term
	// lasting says that it follows from the types of what is given.
	lasting bool
}

func claimsOf(cs []contract) (out []*kernel.Term) {
	for _, c := range cs {
		out = append(out, c.f)
	}
	return out
}

func (g *gen) requires(f *core.Fn, in env) []contract {
	var out []contract
	es, at := f.Requires, in
	what := "the precondition of " + f.Name
	if f.Asks != "" {
		what = f.Asks
	}
	if f.Implements != nil {
		es, at = f.Implements.Requires, g.specInputs(f, in)
		if f.Proof && f.Implements.Law {
			out = g.lastingOf(f.Implements.Params, at, f.Name)
		}
	} else if f.Proof && !f.Wide && !f.Extern {
		out = g.lastingOf(f.Params, in, f.Name)
	}
	if !f.Proof && !f.Extern && !f.Promised {
		// Nothing of them is stored, so a call has to show what a value of code brings with it.
		out = append(out, g.lastingOf(ghosts(f), in, f.Name)...)
		for _, p := range ghosts(f) {
			out = append(out, g.meantOf(in[p.Name], p, f.Name)...)
		}
	}
	for _, e := range es {
		out = append(out, contract{pos: e.Pos, what: what, f: g.meaning(e, at)})
	}
	return out
}

// ghosts gives the parameters that only the proofs of a function of code have.
func ghosts(f *core.Fn) (out []core.Param) {
	for _, p := range f.Params {
		if p.Ghost && p.Name != "self" {
			out = append(out, p)
		}
	}
	return out
}

func (g *gen) specInputs(f *core.Fn, in env) env {
	at := env{}
	for i, p := range f.Implements.Params {
		at[p.Name] = g.modelled(in[f.Params[i].Name], f.Params[i].Type)
	}
	return at
}

// modelled gives what a value stands for in specifications.
func (g *gen) modelled(v *kernel.Term, t *core.Type) *kernel.Term {
	if m := g.prog.Meaning(t); m != nil && !g.same.one(t) {
		return g.meaning(m, env{"self": v})
	}
	return v
}

// ensures states what f promises: in holds its inputs, final the values its
// parameters end with. For a caller, the result is what the spec gives, by its
// name: its body can be long, and is there when a proof needs it.
func (g *gen) ensures(f *core.Fn, in, final env, result *kernel.Term, caller bool) []contract {
	at := env{"result": result}
	for n, t := range final {
		at[n] = t
	}
	for n, t := range in {
		at["old "+n] = t
	}
	var out []contract
	for _, e := range f.Ensures {
		if at[core.EffectsName] == nil && e.Reads(core.EffectsName) {
			continue // the caller does not know which effects were those of this call
		}
		tell := func() { out = append(out, contract{pos: e.Pos, what: g.promiseOf(f), f: g.meaning(e, at)}) }
		if caller && g.shown(e.Pos) && !inSpec(e) {
			g.unlessVeiled(tell)
		} else {
			tell()
		}
	}
	s := f.Implements
	if s == nil {
		return out
	}
	at = g.specInputs(f, in)
	if result == nil && !s.Law {
		out := f.Output()
		result = g.modelled(final[out.Name], out.Type)
	} else if !s.Law {
		result = g.modelled(result, f.Result)
	}
	if s.Returns != nil {
		var answer *kernel.Term
		var names []*kernel.Term
		if d := g.prog.Def(s.Name); d != nil && d.Pos == s.Pos {
			args := make([]*kernel.Term, len(s.Params))
			for i, p := range s.Params {
				args[i] = at[p.Name]
			}
			answer = kernel.App(g.named(d.Name), g.sortOf(d.Result), args...)
		}
		if !caller || answer == nil {
			if answer != nil {
				names = []*kernel.Term{answer}
			}
			answer = g.meaning(s.Returns, at)
		}
		out = append(out, contract{pos: s.Returns.Pos, what: "the result equals spec " + s.Name, f: same(result, answer), names: names})
		if d := g.prog.Def(s.Name); !caller && g.loops != nil && g.loops.asking > 0 && d != nil && d.Pos == s.Pos {
			args := make([]*kernel.Term, len(s.Params))
			for i, p := range s.Params {
				args[i] = at[p.Name]
			}
			out = append(out, contract{f: same(result, kernel.App(g.named(d.Name), g.sortOf(d.Result), args...))})
		}
	}
	if !s.Law {
		at[s.Result.Name] = result
	}
	if s.Steady && caller {
		args := make([]*kernel.Term, len(s.Params))
		for i, p := range s.Params {
			args[i] = at[p.Name]
		}
		answer := kernel.App(g.named(s.Name), g.sortOf(s.Result.Type), args...)
		out = append(out, contract{pos: s.Pos, what: s.Name + " gives the same each time", f: same(result, answer)})
	}
	for _, e := range s.Checks {
		out = append(out, contract{pos: e.Pos, what: "a check of spec " + s.Name, f: g.meaning(e, at)})
	}
	return out
}

// functionWithin states the claims of a function, looking at as many ways through it one
// by one as it can pay for, or one claim that says that these are too many.
func (g *gen) functionWithin(f *core.Fn, first int) *way {
	doubts, most := len(g.doubts), g.most
	defer func() { g.most, g.ways, g.asks = most, manyWays, false }()
	within := func(most int) bool {
		g.rounds, g.returns, g.ghost = nil, nil, false
		g.out, g.doubts, g.most = g.out[:first], g.doubts[:doubts], most
		return g.states(f)
	}
	for ways := manyWays; ways > 0; ways /= fewer {
		share := most
		if ways > 1 && most <= FunctionLimit { // what others are allowed is for all ways apart
			share /= shareOfFacts
		}
		// What is wanted where ways meet takes a search, so it waits for their number.
		g.ways, g.asks = ways, false
		kept := within(share)
		facts := g.taken()
		if kept && g.met {
			g.asks = true
			kept = within(most)
		}
		if kept {
			need := 0
			if max(facts, g.taken()) > FunctionLimit || ways > 1 && facts > FunctionLimit/shareOfFacts {
				need = max(facts, g.taken(), FunctionLimit+1)
			}
			return &way{g, f, g.env, ways, g.sought, need}
		}
	}
	g.rounds, g.returns, g.ghost = nil, nil, false
	g.out, g.doubts = append(g.out[:first], &Obligation{Fn: f.Name, Pos: f.Pos, tooMany: true, Env: g.env, Sequent: kernel.Sequent{Goal: kernel.False()}}), g.doubts[:doubts]
	return &way{g, f, g.env, 1, 0, 0}
}

// broken stands for the claims of a function that cannot be stated, by a fault of Saru.
func (g *gen) broken(name string, pos core.Pos, why string) *Obligation {
	return &Obligation{Fn: name, Pos: pos, broken: why, Env: g.env, Sequent: kernel.Sequent{Goal: kernel.False()}}
}

// states says whether the claims of a function keep to what they may take.
func (g *gen) states(f *core.Fn) (kept bool) {
	defer func() {
		switch why := recover().(type) {
		case nil:
		case tooMany:
			kept = false
		case behindTheVeil:
			g.out = append(g.out, g.broken(f.Name, f.Pos, lookedBehind))
			kept = true
		default:
			panic(why)
		}
	}()
	g.function(f)
	return true
}

func (g *gen) function(f *core.Fn) {
	g.facts, g.met, g.sought, g.wanted = 0, false, 0, nil
	g.fn, g.ghost, g.name, g.count, g.places = f, f.Proof, f.Name, 0, map[string]string{}
	g.anyType = !g.skip && slices.ContainsFunc(f.Params, func(p core.Param) bool { return g.prog.Generic(p.Type) })
	st := &state{env: env{}}
	in := env{}
	for _, p := range f.Params {
		v := kernel.Var(p.Name, g.sortOf(p.Type))
		in[p.Name], st.env[p.Name], st.env["old "+p.Name] = v, v, v
		switch {
		case f.Proof || p.Ghost:
			// A proof speaks of all values, not only of those that fit in memory.
		case f.Private && p.Name == "self":
			g.learn(st, v, p.Type, g.held)
		default:
			g.learn(st, v, p.Type, g.stored)
		}
	}
	g.entry = in
	g.admits(f, in)
	if g.canTell(f) {
		st.env[core.EffectsName] = kernel.Empty(g.sortOf(g.prog.Effects))
		if !asksForEffects(f) {
			st.env[core.EffectsName] = kernel.Var("effects that nobody asks for", g.sortOf(g.prog.Effects))
		}
	}
	for _, c := range g.requires(f, in) {
		st.takes(c)
	}
	g.returns = nil
	if at := promisedRequire(f); at != nil {
		g.doubt(at.Pos, "unmet-require", "no input meets what "+f.Name+" requires, so its promise says nothing", st)
	}
	g.rank = g.meanings(f.Decreases, st.env)
	if g.loops != nil && g.alone(f) {
		g.induct(f, st)
	}
	g.block(f.Body, st, func(st *state) { g.finish(st, f.Pos, nil) })
	if !f.Proof && !g.prog.Sure(f) && !NeverReturns(f) {
		g.doubt(f.Pos, "never-returns", f.Name+" never returns, so what it promises of its result says nothing; let it return, or promise ensure false", g.returns...)
	}
}

// admits shows that a function takes all that its promise lets a caller give it,
// where a parameter has less room than the promise.
func (g *gen) admits(f *core.Fn, in env) {
	if !slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Wider != nil }) {
		return
	}
	st := &state{env: maps.Clone(in)}
	for _, p := range f.Params {
		if p.Wider != nil {
			delete(st.env, p.Name) // what holds of its type is what is asked here
			st.assume(g.fits(in[p.Name], p.Wider, 0)...)
		} else if !p.Ghost {
			g.learn(st, in[p.Name], p.Type, g.stored)
		}
	}
	for _, c := range g.requires(f, in) {
		st.takes(c)
	}
	for _, p := range f.Params {
		if p.Wider != nil {
			g.prove(st, f.Pos, fmt.Sprintf("%s fits in %s for all that the promise admits, which takes a require", p.Name, p.Type), kernel.And(g.fits(in[p.Name], p.Type, 0)...))
		}
	}
}

func (g *gen) finish(st *state, pos core.Pos, result *kernel.Term) {
	g.returns = append(g.returns, st.fork())
	final := env{}
	for n := range g.entry {
		final[n] = st.env[n]
	}
	if did := st.env[core.EffectsName]; did != nil {
		final[core.EffectsName] = did
	}
	// Nobody sees a value again after its drop.
	if self := (&core.Expr{Kind: core.Var, Name: "self"}); !g.fn.Private && g.open(self) && g.prog.Type(g.fn.Params[0].Type.Name).Drop != g.fn.Name {
		g.finished(st, pos, st.env["self"], g.fn.Params[0].Type)
	}
	for _, c := range g.ensures(g.fn, g.entry, final, result, false) {
		had := len(g.out)
		g.prove(st, pos, fmt.Sprintf("%s (%s)", c.what, c.pos), c.f)
		for _, o := range g.out[had:] {
			o.names = c.names
		}
		st.assume(c.f)
	}
}

func (g *gen) block(b []*core.Stmt, st *state, then func(*state)) {
	if len(b) == 0 {
		then(st)
		return
	}
	s := b[0]
	rest := func(st *state) { g.block(b[1:], st, then) }
	if s.Ghost && !g.ghost && (s.Kind == core.If || s.Kind == core.Match || s.Kind == core.Block) {
		// Only the statement belongs to the proof, not what comes after it.
		g.ghost = true
		defer func() { g.ghost = false }()
		code := rest
		rest = func(st *state) {
			g.ghost = false
			code(st)
			g.ghost = true
		}
	}
	switch s.Kind {
	case core.Free:
		g.left(st, s.Drops)
		rest(st)
	case core.Let:
		if s.Later {
			st.env[s.Name] = g.fresh(s.Name, g.sortOf(s.Type))
		} else if s.Ghost {
			st.env[s.Name] = g.meaning(s.Expr, st.env)
		} else {
			g.give(st, s.Name, s.Expr)
			if g.prog.LeavesIn(g.fn, s.Runs) {
				g.didSome(st)
			}
		}
		rest(st)
	case core.Assign:
		if s.Ghost {
			v := g.meaning(s.Expr, st.env)
			g.write(st, g.place(st, s.Place), v)
			rest(st)
			return
		}
		if s.First || s.Expr.Type.Kind == core.Coroutine && s.Place.Kind == core.Var {
			g.give(st, s.Place.Name, s.Expr)
			rest(st)
			return
		}
		v := g.run(st, s.Expr)
		if s.Counts && g.anyType && s.Place.Kind == core.Var {
			st.counted = env{s.Place.Name: st.env[s.Place.Name]}
		}
		at := g.place(st, s.Place)
		g.left(st, s.Drops)
		if s.DropOld {
			g.gone(st, s.Place.Type, at.term, nil)
		}
		g.write(st, at, v)
		rest(st)
	case core.Do:
		if s.Ghost {
			g.call(st, s.Expr)
		} else {
			g.run(st, s.Expr)
		}
		rest(st)
	case core.Assert:
		f := g.meaning(s.Expr, st.env)
		if s.Then == nil {
			g.prove(st, s.Pos, "the assertion holds", f)
		} else {
			g.steps(s, st.fork())
		}
		st.assume(f)
		rest(st)
	case core.Block:
		g.block(s.Then, st, rest)
	case core.If:
		if s.Leads {
			g.split(st, func(end func(*state)) {
				if g.led == nil {
					g.led = map[string]func(*state){}
				}
				g.split(st, func(lead func(*state)) {
					g.led[s.Name] = lead
					g.block(s.Then, st.fork(), end)
				}, func(st *state) { g.block(s.Else, st, end) })
			}, rest)
			return
		}
		c := g.run(st, s.Expr)
		yes, no := st.fork(), st.fork()
		yes.assume(c)
		no.assume(kernel.Not(c))
		g.split(st, func(end func(*state)) {
			g.block(s.Then, yes, end)
			g.block(s.Else, no, end)
		}, rest)
	case core.Match:
		g.split(st, func(end func(*state)) { g.match(s, st, end) }, rest)
	case core.Lead:
		g.led[s.Name](st)
	case core.Break:
		g.left(st, s.Drops)
		g.rounds[len(g.rounds)-1].end(st)
	case core.Continue:
		g.left(st, s.Drops)
		g.rounds[len(g.rounds)-1].next(st)
	case core.Return:
		var r *kernel.Term
		if s.Expr != nil {
			r = g.run(st, s.Expr)
		}
		g.left(st, s.Drops)
		g.finish(st, s.Pos, r)
	case core.While:
		g.loop(s, st, rest)
	}
}

// steps proves an assert from the steps given with it. One about all values for which a condition
// holds is that it is not so or the claim is, so the steps know the condition of their value, and
// show the claim. What is known afterwards is the whole.
func (g *gen) steps(s *core.Stmt, st *state) {
	outer := g.ghost
	g.ghost = true
	goal := s.Expr
	if goal.Kind == core.All {
		v, domain := g.domain(goal, st.env, g.fresh(goal.Name, kernel.Int), nil, nil)
		st.assume(domain...)
		st.env[goal.Name] = v
		goal = goal.Args[len(goal.Args)-1]
		if when, then := goal.When(); when != nil {
			st.assume(g.meaning(when, st.env))
			goal = then
		}
	}
	claim := g.meaning(goal, st.env) // ahead of the steps, which can change a ghost variable
	g.block(s.Then, st, func(st *state) { g.prove(st, s.Pos, "the assertion holds", claim) })
	g.ghost = outer
}

func (g *gen) match(s *core.Stmt, st *state, rest func(*state)) {
	var t *kernel.Term
	if g.ghost {
		t = g.meaning(s.Expr, st.env)
	} else {
		t = g.place(st, s.Expr).term
		if g.open(s.Expr) && s.Move {
			g.finished(st, s.Pos, t, s.Expr.Type)
		}
	}
	for _, a := range s.Arms {
		arm := st.fork()
		if is := g.is(t, s.Expr.Type, a.Variant); is.Op != kernel.OpTrue || !strings.HasPrefix(s.Expr.Type.Name, core.Several) {
			arm.assume(is) // several values are always that, and two ends of a channel are no news
		}
		if s.Move && t.Op == kernel.OpVar && !g.thin(s.Expr.Type) && !strings.HasPrefix(core.Root(s.Expr).Name, ".") {
			// Proofs may speak of what the program has taken apart here by its name.
			arm.assume(kernel.Eq(t, g.rebuilt(t, a.Variant)))
		}
		arm.env = g.bind(a, t, s.Expr.Type, arm.env)
		if !g.ghost {
			for i, f := range g.prog.Type(s.Expr.Type.Name).Machine[a.Variant].Fields {
				if a.Binds[i] != "_" {
					g.learn(arm, arm.env[a.Binds[i]], f.Type, g.stored)
				}
			}
		}
		g.block(a.Body, arm, rest)
	}
}

// rebuilt makes a value again from its case and its parts.
func (g *gen) rebuilt(t *kernel.Term, variant int) *kernel.Term {
	fields := g.env.Data[t.Sort].Variants[variant].Fields
	parts := make([]*kernel.Term, len(fields))
	for i, f := range fields {
		parts[i] = field(t, variant, i, f)
	}
	return kernel.Con(t.Sort, variant, parts...)
}

// round says what follows a round of a loop, and what follows the loop.
type round struct{ next, end func(*state) }

func (g *gen) loop(s *core.Stmt, st *state, rest func(*state)) {
	changed := map[string]bool{}
	assigned(s.Then, changed)
	head := func(ranges []func(env) *kernel.Term) (at, body, after *state) {
		at = st.fork()
		if changed[core.EffectsName] || g.acts(s.Expr) || g.act(s.Then) {
			g.didSome(at)
		}
		for _, n := range sortedNames(changed) {
			if n != core.EffectsName && at.env[n] != nil {
				g.renew(at, n)
			}
		}
		for _, says := range ranges {
			at.assume(says(at.env))
		}
		for _, e := range s.Invariants {
			at.assume(g.meaning(e, at.env))
		}
		c := g.run(at, s.Expr)
		body, after = at.fork(), at.fork()
		body.assume(c)
		after.assume(kernel.Not(c))
		return at, body, after
	}
	var ranges []func(env) *kernel.Term
	if g.loops != nil && !g.ghost {
		ranges = g.keeps(s, st, head, rest)
	}
	nth := 0
	if g.loops != nil {
		if nth = len(g.loops.list) - 1; g.loops.given {
			nth = g.loops.next - 1
		}
	}
	hold := func(st *state, when string) {
		claims := g.out
		for i, says := range ranges {
			f, had := says(st.env), len(g.out)
			g.prove(st, s.Pos, "a range that the loop keeps to holds "+when, f)
			st.assume(f)
			for range g.out[had:] {
				g.loops.by = append(g.loops.by, [2]int{nth, i})
			}
		}
		if ranges != nil {
			g.loops.found = append(g.loops.found, g.out[len(claims):]...)
			g.out = claims
		}
		for _, e := range s.Invariants {
			f := g.meaning(e, st.env)
			g.prove(st, e.Pos, "the invariant holds "+when, f)
			st.assume(f)
		}
	}
	hold(st.fork(), "before the loop")
	_, body, after := head(ranges)
	rank := g.meanings(s.Decreases, body.env)
	g.split(st, func(end func(*state)) {
		next := func(st *state) {
			hold(st, "after an iteration")
			if s.Hears {
				return // what follows is proved of the case that it ends
			}
			g.prove(st, s.Decreases[0].Pos, "the loop ends", smaller(g.meanings(s.Decreases, st.env), rank))
		}
		g.rounds = append(g.rounds, round{next, end})
		g.block(s.Then, body, next)
		g.rounds = g.rounds[:len(g.rounds)-1]
		if !s.Expr.Endless() {
			end(after)
		}
	}, rest)
}

func assigned(b []*core.Stmt, out map[string]bool) {
	eachAssigned(b, func(name string) { out[name] = true })
}

// eachAssigned visits the names of what is assigned to, in the order in which they stand. An if and a
// match of a proof change its variables for what comes after them, and the steps of an assertion do not.
func eachAssigned(b []*core.Stmt, visit func(string)) {
	for _, s := range b {
		if s.Kind == core.Assign {
			visit(core.Root(s.Place).Name)
		}
		if s.Kind == core.Assert {
			continue
		}
		if !s.Ghost && s.Expr != nil && s.Expr.Name != core.Taken {
			for _, a := range s.Expr.Args {
				if a.Kind == core.Borrow && a.Mut {
					visit(core.Root(a.Args[0]).Name)
				}
			}
		}
		eachAssigned(s.Then, visit)
		eachAssigned(s.Else, visit)
		for _, a := range s.Arms {
			eachAssigned(a.Body, visit)
		}
	}
}

// variants gives what the values of a type are made of.
func (g *gen) variants(t *core.TypeDecl) (out []kernel.Variant) {
	if l := g.liftedAs(&core.Type{Kind: core.Named, Name: t.Name}); l != nil {
		w := kernel.Variant{Name: t.Logic[0].Name}
		for i, p := range l.parts {
			w.Fields, w.Names = append(w.Fields, g.sortOf(p.Type)), append(w.Names, heldName(i))
		}
		return []kernel.Variant{w}
	}
	for _, v := range t.Logic {
		w := kernel.Variant{Name: v.Name}
		for _, f := range v.Fields {
			w.Fields, w.Names = append(w.Fields, g.sortOf(f.Type)), append(w.Names, f.Name)
		}
		out = append(out, w)
	}
	return
}

// declared begins with the types and defs of a program. before says of which types the module was
// proved before, or is nil if stdProved tells.
func declared(prog *core.Program, stdProved bool, before func(*core.TypeDecl) bool) *gen {
	g := &gen{prog: prog, leads: opaquely(prog), most: FunctionLimit, ways: manyWays, stdProved: stdProved, bound: map[*core.Expr]*kernel.Term{}, env: &kernel.Env{Defs: floats(), Data: map[kernel.Sort]*kernel.Data{}, Opaque: map[kernel.Sort]bool{real: true}, Computed: &sync.Map{}}}
	if before == nil {
		before = func(t *core.TypeDecl) bool { return g.shown(t.Pos) }
	}
	g.same = sameIn(prog, before)
	for _, t := range prog.Types {
		if g.same != nil && g.same.has(t.Name) {
			continue
		}
		if t.Opaque {
			g.env.Opaque[kernel.Sort(t.Name)] = true
			continue
		}
		d := &kernel.Data{Name: t.Name, Variants: g.variants(t)}
		if of := g.sortOf(&core.Type{Kind: core.Named, Name: t.Name}); of != kernel.Sort(t.Name) {
			g.holdsLikeTheFirst(d, g.env.Data[of], t.Pos)
			continue
		}
		g.env.Data[kernel.Sort(t.Name)] = d
	}
	for i := 0; i < len(prog.Defs); {
		j := i
		for j < len(prog.Defs) && prog.Defs[j].Group == prog.Defs[i].Group {
			j++
		}
		if ds := prog.Defs[i:j]; slices.ContainsFunc(ds, func(d *core.Def) bool { return !g.shown(d.Pos) }) {
			g.orBroken(ds[0], func() { g.defs(ds) })
		} else {
			g.unlessVeiled(func() { g.defs(ds) })
		}
		i = j
	}
	g.skip = false
	return g
}
