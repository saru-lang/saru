package verify

import (
	"cmp"
	"crypto/sha256"
	"maps"
	"slices"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// A claim that fails may use lemmas of its module that no step calls. Two lemmas
// that prove each other would show nothing, so all functions have one order, and
// a lemma is used only for what comes later in it. The proof names each lemma
// that it uses, and the kernel checks it, also one that was kept, against an
// environment that has these lemmas and no others.

// order numbers the places of functions. What the proof at a place rests on by
// a call or a law has no higher number, and a lemma that nobody called has to
// have a lower one. So in a circle of proofs that rest on each other all numbers
// would be the same and all steps calls, and these are shown to end.
//
// Code for particular types is where the code for any types is that was proved.
func (g *gen) order() map[core.Pos]int {
	rests := map[core.Pos][]core.Pos{}
	for _, f := range g.prog.Fns {
		for _, n := range f.Calls {
			if to := g.prog.Fn(n); to != nil {
				rests[f.Pos] = append(rests[f.Pos], to.Pos)
			}
		}
		// Any law may be known where it is not kept away, and so may the promise
		// of a function without a body.
		if !g.early[f.Pos] {
			rests[f.Pos] = append(rests[f.Pos], g.laws...)
		}
		if !g.humble[f.Pos] {
			rests[f.Pos] = append(rests[f.Pos], g.carried...)
		}
	}
	depth, height := g.depths(), g.heights()
	fns := slices.Clone(g.prog.Fns)
	slices.SortStableFunc(fns, func(a, b *core.Fn) int {
		if a.Proof != b.Proof {
			return map[bool]int{true: -1, false: 1}[a.Proof]
		}
		// What laws rest on comes before what they are known to.
		if a, b := g.early[a.Pos], g.early[b.Pos]; a != b {
			return map[bool]int{true: -1, false: 1}[a]
		}
		return cmp.Or(cmp.Compare(depth[a.Module], depth[b.Module]), cmp.Compare(height[a], height[b]), cmp.Compare(a.Pos.File, b.Pos.File), cmp.Compare(a.Pos.Line, b.Pos.Line), cmp.Compare(a.Pos.Col, b.Pos.Col))
	})
	number, seen := map[core.Pos]int{}, map[core.Pos]bool{}
	var visit func(p core.Pos)
	visit = func(p core.Pos) {
		if seen[p] {
			return
		}
		seen[p] = true
		for _, on := range rests[p] {
			visit(on)
		}
		number[p] = len(number) + 1
	}
	for _, f := range fns {
		visit(f.Pos)
	}
	for again := true; again; {
		again = false
		for p, on := range rests {
			for _, q := range on {
				if number[q] > number[p] {
					number[p], again = number[q], true
				}
			}
		}
	}
	return number
}

// heights says of each lemma how far the functions that it speaks of are from those that call
// no other. A lemma helps where all of these come up, and a claim leads from a function to what
// that calls and never back, so one about higher functions is of no use for it. Whatever the
// heights are, order keeps to what the proofs rest on.
func (g *gen) heights() map[*core.Fn]int {
	of := map[string]int{}
	highest := 0
	see := func(e *core.Expr) bool {
		highest = max(highest, of[e.Name])
		return false
	}
	for i := 0; i < len(g.prog.Defs); {
		highest = 0
		first := i
		for ; i < len(g.prog.Defs) && g.prog.Defs[i].Group == g.prog.Defs[first].Group; i++ {
			d := g.prog.Defs[i]
			for _, e := range slices.Concat([]*core.Expr{d.Body}, d.Requires, d.Checks) {
				inside(e, see)
			}
		}
		for _, d := range g.prog.Defs[first:i] {
			of[d.Name] = highest + 1
		}
	}
	out := map[*core.Fn]int{}
	for _, f := range g.prog.Fns {
		if f.Proof {
			highest = 0
			says := slices.Concat(f.Requires, f.Ensures)
			if of := f.Implements; of != nil {
				says = slices.Concat(says, of.Requires, of.Checks)
			}
			for _, e := range says {
				inside(e, see)
			}
			inBody(f.Body, see)
			out[f] = highest
		}
	}
	return out
}

// depths numbers the modules so that each comes after those that it uses, which is why their
// laws are there for it.
func (g *gen) depths() map[string]int {
	depth := map[string]int{}
	var visit func(m string) int
	visit = func(m string) int {
		if d, ok := depth[m]; ok {
			return d
		}
		depth[m] = 0 // modules of the language may use each other
		most := 0
		for _, used := range g.prog.Uses[m] {
			most = max(most, visit(used)+1)
		}
		depth[m] = most
		return most
	}
	for _, m := range slices.Sorted(maps.Keys(g.prog.Uses)) {
		visit(m)
	}
	return depth
}

// helpers has the lemmas that claims may use though no step calls them.
type helpers struct {
	lock   sync.Mutex
	gen    *gen // which states them
	order  map[core.Pos]int
	stated map[*core.Fn]*helper
	of     map[*way]*help
}

// helper is a lemma, as a search and as the kernel know it.
type helper struct {
	search *prover.Helper
	def    *kernel.Def
}

// help is what the claims of one function may use.
type help struct {
	env *kernel.Env
	by  []*prover.Helper
}

// at gives the help for the claims of a function, or nil if there is none.
func (h *helpers) at(from *way) *help {
	if from == nil {
		return nil
	}
	h.lock.Lock()
	defer h.lock.Unlock()
	if old, ok := h.of[from]; ok {
		return old
	}
	if h.gen == nil {
		h.gen = from.g.apart(nil)
	}
	g := h.gen
	if g.env = from.env; h.order == nil {
		h.order = g.order()
	}
	var out *help
	for _, l := range g.prog.Fns {
		own := l.Module == from.fn.Module
		if !own && !g.offers(l, from.fn.Module) || h.order[l.Pos] >= h.order[from.fn.Pos] || !g.helps(l) {
			continue
		}
		s, ok := h.stated[l]
		if !ok {
			g.unlessVeiled(func() { s = g.helper(l) })
			h.stated[l] = s
		}
		if s == nil || !own && !s.search.Direct() {
			continue
		}
		if out == nil {
			out = &help{env: &kernel.Env{Defs: maps.Clone(from.env.Defs), Data: from.env.Data, Opaque: from.env.Opaque, Computed: from.env.Computed}}
		}
		out.env.Defs[s.def.Name] = s.def
		by := *s.search
		by.Foreign = !own
		out.by = append(out.by, &by)
	}
	h.of[from] = out
	return out
}

// forget gives up the help for a function whose claims are done.
func (h *helpers) forget(from *way) {
	h.lock.Lock()
	defer h.lock.Unlock()
	delete(h.of, from)
}

// offers says whether f proves a law that a module knows from one that it uses. What uses a
// module has no say in what is proved there.
func (g *gen) offers(f *core.Fn, to string) bool {
	return f.Implements != nil && f.Implements.Law && f.Implements.Public && slices.Contains(g.prog.Uses[to], f.Module)
}

// helps says whether f is a lemma that is proved and that a claim does not know
// anyway, as it does a law for a def.
func (g *gen) helps(f *core.Fn) bool {
	return f.Proof && !f.Missing && !f.Extern && !f.Embeds && f.Result.Kind == core.Unit && (f.Implements == nil || f.Implements.About == "")
}

// helper states a lemma for any parameters, as a call of it would. Its proof
// speaks of all values of their sorts.
func (g *gen) helper(f *core.Fn) *helper {
	in := env{}
	k := &kernel.Lemma{}
	for _, p := range f.Params {
		in[p.Name] = kernel.Var(p.Name, g.sortOf(p.Type))
		k.Params = append(k.Params, in[p.Name])
	}
	facts := func(cs []contract) (out []*kernel.Term) {
		for _, c := range cs {
			out = append(out, c.f)
		}
		return out
	}
	requires, ensures := facts(g.requires(f, in)), facts(g.ensures(f, in, in, nil, true))
	k.Claim = kernel.Implies(kernel.And(requires...), kernel.And(ensures...))
	name := "lemma " + f.Name // no def is called so
	search := prover.NewHelper(name, k.Params, requires, ensures)
	if search == nil {
		return nil
	}
	search.OfTable = f.Module == "std/builtin/map" || f.Module == "std/builtin/set"
	for _, t := range slices.Concat(k.Params, requires, ensures) {
		t.Settle()
	}
	k.Claim.Settle()
	return &helper{search, &kernel.Def{Name: name, Sort: kernel.Int, Lemmas: []*kernel.Lemma{k}}}
}

// withHelp is the name for a proof of a claim with lemmas that no step calls. It
// does not say with which, since the kernel finds out whether the proof holds
// with those that may be used now.
func withHelp(p print) print { return sha256.Sum256(append([]byte("helped "), p[:]...)) }
