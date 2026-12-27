package verify

import (
	"maps"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// smallerCase is what the parameters of a lemma are in a case of it that a
// definition leads to, and when it does.
type smallerCase struct {
	at    env
	guard []*kernel.Term
	// guess says that it comes from the measure and not from a definition.
	guess bool
}

const (
	// mostCases is how many smaller cases of a lemma are looked at, and
	// casesLimit how many steps it may take to choose among them.
	mostCases  = 24
	casesLimit = 60000
	// mostWithin is how many definitions deep the search goes for one that calls
	// itself.
	mostWithin = 2
)

// alone says that f is a lemma with a measure for which nobody wrote the smaller
// cases that it follows from: neither it nor what it uses calls it.
func (g *gen) alone(f *core.Fn) bool {
	return f.Proof && len(f.Decreases) > 0 && !slices.ContainsFunc(f.Calls, func(n string) bool {
		to := g.prog.Fn(n)
		return to != nil && to.Group == f.Group
	})
}

// induct adds to st what the lemma f says of smaller cases. Each is taken from a
// call of f that could stand at the beginning of its body, under an if. What
// such a call has to show, that the case is a smaller one above all, are claims
// like any other, so nothing rests on how the cases are found.
func (g *gen) induct(f *core.Fn, st *state) {
	start, claims, count := st.fork(), g.out, g.count
	call := &core.Expr{Kind: core.Call, Pos: f.Pos, Type: f.Result, Name: f.Name}
	for _, p := range f.Params {
		call.Args = append(call.Args, &core.Expr{Kind: core.Var, Pos: f.Pos, Type: p.Type.Logic(), Name: "smaller " + p.Name})
	}
	use := func(c smallerCase, unmet *big.Int) bool {
		side := start.fork()
		side.assume(c.guard...)
		for i, p := range f.Params {
			side.env[call.Args[i].Name] = c.at[p.Name]
		}
		for i, r := range g.requires(f, c.at) {
			if !g.loops.given && !g.holds(side.known(r.lasting), r.f) {
				unmet.SetBit(unmet, i, 1)
			}
			if unmet.Bit(i) == 1 {
				side.assume(r.f)
			}
		}
		if !g.loops.given && !g.holds(side.hyps, smaller(g.meanings(f.Decreases, c.at), g.rank)) {
			return false
		}
		known := len(side.hyps)
		g.call(side, call)
		st.assume(kernel.Implies(kernel.And(side.hyps[len(start.hyps):known]...), kernel.And(side.hyps[known:]...)))
		return true
	}
	cases := g.cases(f)
	if g.loops.given {
		for _, x := range slices.Concat(g.loops.list...) {
			if x.Kind == ofSmaller && x.At >= 0 && x.At < len(cases) && x.By != nil {
				use(cases[x.At], x.By)
			}
		}
	} else {
		some := []guess{}
		for i, c := range cases {
			if c.guess && len(some) > 0 && !cases[some[0].At].guess {
				break
			}
			if unmet := new(big.Int); use(c, unmet) {
				some = append(some, guess{Kind: ofSmaller, At: i, By: unmet})
			}
		}
		g.loops.list = [][]guess{some}
	}
	g.loops.found = append(g.loops.found, g.out[len(claims):]...)
	g.out, g.count = claims, count // the claims of the body stay as they were
}

// cases finds the cases to which the definitions lead that the lemma speaks of,
// and behind these the ones that its measure suggests.
func (g *gen) cases(f *core.Fn) []smallerCase {
	var all []smallerCase
	seen := map[string]int{}
	add := func(c smallerCase) {
		name, moved := "", false
		for _, p := range f.Params {
			if t := c.at[p.Name]; t != nil {
				moved = moved || t.Key() != g.entry[p.Name].Key()
				name += t.String()
			}
			name += ";"
		}
		old, again := seen[name]
		if again && !c.guess {
			// It is there under other conditions, so it needs what they share.
			all[old].guard = slices.DeleteFunc(slices.Clone(all[old].guard), func(a *kernel.Term) bool {
				return !slices.ContainsFunc(c.guard, func(b *kernel.Term) bool { return a.Key() == b.Key() })
			})
		}
		if moved && !again && len(all) < mostCases {
			seen[name] = len(all)
			all = append(all, c)
		}
	}
	calls := g.recursive(f)
	for _, t := range calls {
		d, in := g.prog.Def(t.Name), env{}
		for i, p := range d.Params {
			in[p.Name] = t.Args[i]
		}
		others := all[:len(all):len(all)]
		g.term(d.Body, in, nil, func(e *core.Expr, guard, args []*kernel.Term) {
			if to := g.prog.Def(e.Name); to == nil || to.Group != d.Group || !unbound(guard) || !unbound(args) {
				return
			}
			found := false
			try := func(like *kernel.Term) {
				for _, at := range g.solutions(like.Args, args, env{}) {
					found = true
					for _, o := range others {
						if both := agree(o.at, at); both != nil {
							add(smallerCase{at: both, guard: slices.Concat(o.guard, guard)})
						}
					}
					add(smallerCase{at: at, guard: slices.Clone(guard)})
				}
			}
			if e.Name == t.Name {
				try(t)
			}
			if found {
				return
			}
			for _, like := range calls {
				if like.Name == e.Name && like != t {
					try(like)
				}
			}
		})
	}
	positive := kernel.Lt(kernel.Num(0), g.rank[0])
	for _, p := range f.Params {
		v := g.entry[p.Name]
		if !g.rank[0].Free()[p.Name] {
			continue
		}
		var less []*kernel.Term
		if v.Sort == kernel.Int {
			less = []*kernel.Term{kernel.Sub(v, kernel.Num(1)), kernel.Add(v, kernel.Num(1))}
		} else if v.Sort.Elem() != "" {
			front, back := shorter(v)
			less = []*kernel.Term{front, back}
		}
		for _, l := range less {
			for _, o := range all[:len(all):len(all)] {
				if o.at[p.Name] == nil {
					add(smallerCase{at: o.at.with(p.Name, l), guard: append(slices.Clone(o.guard), positive), guess: true})
				}
			}
			add(smallerCase{at: env{p.Name: l}, guard: []*kernel.Term{positive}, guess: true})
		}
	}
	for i, c := range all {
		all[i].at = maps.Clone(g.entry)
		maps.Copy(all[i].at, c.at)
	}
	return all
}

// shorter gives a list without its last element, and without its first.
func shorter(v *kernel.Term) (front, back *kernel.Term) {
	one := kernel.Num(1)
	return kernel.Slice(v, kernel.Num(0), kernel.Sub(kernel.Len(v), one)), kernel.Slice(v, one, kernel.Len(v))
}

// unbound says that no variable of a quantifier is in the terms.
func unbound(ts []*kernel.Term) bool {
	return !slices.ContainsFunc(ts, func(t *kernel.Term) bool {
		return slices.ContainsFunc(sortedNames(t.Free()), kernel.IsBound)
	})
}

// recursive lists the calls in a lemma of definitions that call themselves, also
// those to which other definitions lead. How an opaque one is defined tells which
// cases may help, and a proof still knows no more of it than its laws.
func (g *gen) recursive(f *core.Fn) (out []*kernel.Term) {
	seen := map[int]bool{}
	var look func(t *kernel.Term, depth int)
	look = func(t *kernel.Term, depth int) {
		if seen[t.Key()] {
			return
		}
		seen[t.Key()] = true
		for _, a := range t.Args {
			look(a, depth)
		}
		if t.Op != kernel.OpApp {
			return
		}
		d, known := g.prog.Def(t.Name), g.env.Defs[t.Name]
		if d == nil || d.Body == nil {
			return
		}
		if len(d.Decreases) > 0 {
			if unbound(t.Args) {
				out = append(out, t)
			}
		} else if depth < mostWithin && known != nil && known.Body != nil && !known.Shut {
			in := map[string]*kernel.Term{}
			for i, p := range known.Params {
				in[p.Name] = t.Args[i]
			}
			look(known.Body.Subst(in), depth+1)
		}
	}
	for _, c := range slices.Concat(g.requires(f, g.entry), g.ensures(f, g.entry, g.entry, nil, false)) {
		look(c.f, 0)
	}
	return out
}

// agree joins what is known of some parameters, or gives nil.
func agree(a, b env) env {
	out := maps.Clone(a)
	for n, t := range b {
		if old := out[n]; old != nil && old.Key() != t.Key() {
			return nil
		}
		out[n] = t
	}
	return out
}

// solutions finds what the parameters of the lemma have to be for the patterns to
// become the targets, beside those that are known already.
func (g *gen) solutions(patterns, targets []*kernel.Term, known env) []env {
	ways := []env{known}
	for i, p := range patterns {
		var next []env
		for _, at := range ways {
			next = append(next, g.solution(p, targets[i], at)...)
		}
		ways = next
	}
	return ways
}

func (g *gen) solution(p, t *kernel.Term, known env) (out []env) {
	bind := func(v, to *kernel.Term) {
		if at := agree(known, env{v.Name: to}); v.Op == kernel.OpVar && at != nil {
			out = append(out, at)
		}
	}
	switch {
	case p.Sort != t.Sort:
		return nil
	case p.Op == kernel.OpVar:
		bind(p, t)
		return out
	case p.Key() == t.Key():
		same := env{}
		for n := range p.Free() {
			same[n] = g.entry[n]
		}
		if at := agree(known, same); at != nil {
			return []env{at}
		}
		return nil
	case len(p.Free()) == 0:
		if len(t.Free()) == 0 && g.holds(nil, same(p, t)) {
			return []env{known}
		}
		return nil
	case p.Op == kernel.OpSlice && t.Op == kernel.OpSlice && t.Args[0].Key() == p.Key():
		// A part of a list, such as xs[:n], gets shorter by one element.
		front, back := shorter(p)
		switch t.Key() {
		case front.Key():
			bind(p.Args[2], kernel.Sub(p.Args[2], kernel.Num(1)))
		case back.Key():
			bind(p.Args[1], kernel.Add(p.Args[1], kernel.Num(1)))
		}
		return out
	case p.Op == kernel.OpAdd || p.Op == kernel.OpMul:
		for _, n := range sortedNames(p.Free()) {
			if v := g.entry[n]; v != nil && v.Sort == kernel.Int {
				if to := prover.Solve(p, t, n); to != nil {
					bind(v, to)
				}
			}
		}
		return out
	case p.Op == t.Op && p.Name == t.Name && p.Variant == t.Variant && p.Index == t.Index && len(p.Args) == len(t.Args):
		return g.solutions(p.Args, t.Args, known)
	}
	return nil
}
