package verify

import (
	"maps"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// wanted is something that a function claims somewhere, such as an assertion or a promise
// about the variable that it returns. Where ways meet, it is mostly true of what the
// variables are there too, and what a proof further on needs.
type wanted struct {
	// needs names the variables that it speaks of.
	needs  []string
	says   func(st *state) *kernel.Term
	failed int
}

const (
	// wantedTries is how often something wanted may fail to hold before nobody asks again.
	wantedTries = 2
	// wantedLimit is how many steps the search for all that is wanted of a function may take.
	wantedLimit = FunctionLimit / 2
	// fewFacts is how many of them are looked at first.
	fewFacts = 30
)

// wants lists what the function at hand claims of variables.
func (g *gen) wants() []*wanted {
	if g.wanted != nil {
		return g.wanted
	}
	g.wanted = []*wanted{}
	add := func(e *core.Expr) {
		for _, part := range conjuncts(e) {
			g.wanted = append(g.wanted, &wanted{needs: reads(part), says: func(st *state) *kernel.Term { return g.meaning(part, st.env) }})
		}
	}
	var walk func(b []*core.Stmt)
	walk = func(b []*core.Stmt) {
		for _, s := range b {
			switch {
			case s.Kind == core.Assert:
				add(s.Expr)
			case s.Kind == core.Return && !g.fn.Proof && s.Expr != nil && s.Expr.Kind == core.Var:
				g.wantPromises(s.Expr.Name)
			}
			for _, e := range s.Invariants {
				add(e)
			}
			walk(s.Then)
			walk(s.Else)
			for _, a := range s.Arms {
				walk(a.Body)
			}
		}
	}
	walk(g.fn.Body)
	return g.wanted
}

// wantPromises adds what the function promises of its result, which is the variable of this
// name.
func (g *gen) wantPromises(result string) {
	needs, first := []string{result}, g.entry.with(result, kernel.Var(result, g.sortOf(g.fn.Result)))
	for _, p := range g.fn.Params {
		needs = append(needs, p.Name)
	}
	if g.canTell(g.fn) {
		needs, first[core.EffectsName] = append(needs, core.EffectsName), kernel.Empty(g.sortOf(g.prog.Effects))
	}
	promises := func(st *state) []contract {
		final := env{}
		for _, n := range needs[1:] {
			final[n] = st.env[n]
		}
		return g.ensures(g.fn, g.entry, final, st.env[result], false)
	}
	for i := range promises(&state{env: first}) {
		g.wanted = append(g.wanted, &wanted{needs: needs, says: func(st *state) *kernel.Term { return promises(st)[i].f }})
	}
}

func conjuncts(e *core.Expr) []*core.Expr {
	if e.Kind == core.And {
		return append(conjuncts(e.Args[0]), conjuncts(e.Args[1])...)
	}
	return []*core.Expr{e}
}

// reads names the variables that a claim speaks of, without those of its own.
func reads(e *core.Expr) []string {
	all, own := map[string]bool{}, map[string]bool{}
	var in func(e *core.Expr)
	in = func(e *core.Expr) {
		if e == nil {
			return
		}
		switch e.Kind {
		case core.Var:
			all[e.Name] = true
		case core.LetIn, core.All, core.Any:
			own[e.Name] = true
		}
		for _, a := range e.Args {
			in(a)
		}
		for _, a := range e.Arms {
			for _, n := range a.Binds {
				own[n] = true
			}
			in(a.Result)
		}
	}
	in(e)
	return slices.DeleteFunc(sortedNames(all), func(n string) bool { return own[n] })
}

// meeting is a place where ways through a function come together.
type meeting struct {
	at, st *state
	ends   []*state
	// known has the facts at each end, by their keys, and asked what was asked of them all.
	known []map[int]bool
	asked map[int]bool
}

// meet adds to at, where the ends come together, what is wanted and holds at each of them.
// The kernel checks the proof of that here, so nothing rests on how it was found.
func (g *gen) meet(at, st *state, ends []*state) {
	if !g.asks || g.skip || g.loops != nil && g.loops.depth > 0 {
		return // the claims stated here are not kept
	}
	m := &meeting{at, st, ends, make([]map[int]bool, len(ends)), map[int]bool{}}
	for k, end := range ends {
		m.known[k] = map[int]bool{}
		for _, f := range end.hyps {
			m.known[k][f.Key()] = true
		}
	}
	for _, w := range g.wants() {
		if w.failed == wantedTries || slices.ContainsFunc(w.needs, func(n string) bool { return st.env[n] == nil }) {
			continue
		}
		f := w.says(at)
		if m.asked[f.Key()] || f.Key() == w.says(st).Key() {
			continue // it was asked before, or nothing that it speaks of has changed
		}
		m.asked[f.Key()] = true
		if g.everywhere(m, w.says) {
			at.assume(f)
		} else {
			w.failed++
		}
	}
	g.meetPromises(m)
}

// meetPromises takes what a call promised of its result in one way for a claim about the
// variable that has it, and adds it if it is true of what the variable is in all others.
func (g *gen) meetPromises(m *meeting) {
	before := map[string]bool{}
	for _, f := range m.st.hyps {
		maps.Copy(before, f.Free())
	}
	for _, v := range m.st.env {
		maps.Copy(before, v.Free())
	}
	for _, n := range slices.Sorted(maps.Keys(m.st.env)) {
		if m.at.env[n] == m.ends[0].env[n] {
			continue
		}
		for _, end := range m.ends {
			v := end.env[n]
			if v.Op != kernel.OpVar || before[v.Name] {
				continue
			}
			for _, f := range end.hyps[len(m.st.hyps):] {
				if !f.Free()[v.Name] || ofNumbers(f) || !onlyNew(f, v.Name, before) {
					continue
				}
				says := func(st *state) *kernel.Term { return f.Subst(map[string]*kernel.Term{v.Name: st.env[n]}) }
				key := says(m.at).Key()
				if m.asked[key] {
					continue
				}
				if m.asked[key] = true; g.everywhere(m, says) {
					m.at.assume(says(m.at))
				}
			}
		}
	}
}

// ofNumbers says that a fact only compares numbers, of which the spans tell what matters.
func ofNumbers(f *kernel.Term) bool {
	switch f.Op {
	case kernel.OpAnd, kernel.OpOr, kernel.OpNot:
		return !slices.ContainsFunc(f.Args, func(a *kernel.Term) bool { return !ofNumbers(a) })
	}
	return kernel.LinearBound(f) != nil
}

// onlyNew says that a fact speaks of nothing that was not there before but one variable.
func onlyNew(f *kernel.Term, name string, before map[string]bool) bool {
	for n := range f.Free() {
		if n != name && !before[n] {
			return false
		}
	}
	return true
}

// everywhere says that a claim holds in each of the ways that meet.
func (g *gen) everywhere(m *meeting, says func(*state) *kernel.Term) bool {
	for k, end := range m.ends {
		if f := says(end); !m.known[k][f.Key()] && !g.surely(end.hyps, f) {
			return false
		}
	}
	return true
}

// surely says whether a claim follows from some facts, mostly from those about it, with a
// proof that the kernel takes.
func (g *gen) surely(hyps []*kernel.Term, goal *kernel.Term) bool {
	few := concerning(goal, hyps)
	for _, some := range [][]*kernel.Term{few, hyps} {
		sq := kernel.Sequent{Hyps: some, Goal: goal}
		e := prover.NewEffort(wantedLimit - g.sought)
		proof := prover.Glance(g.env, sq, e)
		g.sought = wantedLimit - e.Left
		if proof != nil {
			return kernel.Check(g.env, sq, proof) == nil
		}
		if len(few) == len(hyps) {
			break
		}
	}
	return false
}

// concerning gives the latest facts about the variables of a claim, and about those that
// these speak of.
func concerning(goal *kernel.Term, hyps []*kernel.Term) (out []*kernel.Term) {
	about := maps.Clone(goal.Free())
	for _, f := range slices.Backward(hyps) {
		free := f.Free()
		for n := range free {
			if about[n] {
				maps.Copy(about, free)
				out = append(out, f)
				break
			}
		}
		if len(out) == fewFacts {
			break
		}
	}
	slices.Reverse(out)
	return out
}
