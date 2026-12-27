package prover

import (
	"fmt"
	"maps"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// Helper is a lemma that a search may use though no step names it. The
// environment has it as the only lemma of a def by that name, which has neither
// parameters nor a meaning.
type Helper struct {
	// Foreign says that it is a law of another module than the claim, and OfTable that it
	// is one of Map or Set.
	Foreign  bool
	OfTable  bool
	name     string
	params   []*kernel.Term
	requires []*kernel.Term
	ways     [][]*kernel.Term
}

const (
	mostWays     = 3 // of finding what the parameters of a lemma stand for
	mostTogether = 3 // that such a way asks for

	// perMatch and perUse are how many looks the work costs as much as that a
	// comparison of terms and a use of a lemma take.
	perMatch, perUse = 4, 40
)

// NewHelper gives nil for a lemma whose terms do not tell what its parameters
// stand for.
func NewHelper(name string, params, requires, ensures []*kernel.Term) *Helper {
	h := &Helper{name: name, params: params, requires: requires}
	first := patterns(ensures)
	for _, t := range first {
		if len(h.ways) < mostWays && h.names(t, nil) == len(params) {
			h.ways = append(h.ways, []*kernel.Term{t})
		}
	}
	if len(h.ways) > 0 {
		return h
	}
	// No term names all of them, so some have to do it together.
	known, some := map[string]bool{}, []*kernel.Term{}
	for _, from := range [][]*kernel.Term{first, patterns(requires)} {
		for len(some) < mostTogether && len(known) < len(params) {
			var best *kernel.Term
			for _, t := range from {
				if n := h.names(t, known); n > 0 && (best == nil || n > h.names(best, known)) {
					best = t
				}
			}
			if best == nil {
				break
			}
			some = append(some, best)
			for _, p := range params {
				if best.Free()[p.Name] {
					known[p.Name] = true
				}
			}
		}
	}
	if len(params) == 0 || len(known) < len(params) {
		return nil
	}
	h.ways = [][]*kernel.Term{some}
	return h
}

// Direct says that a call of a def is enough to find what the parameters stand for, and that
// none of them is only the place of an element. To compare several terms with all that is
// known, or a place with all that a list may have, takes so long that only few helpers can
// do it.
func (h *Helper) Direct() bool {
	if len(h.ways[0]) > 1 || h.ways[0][0].Op != kernel.OpApp {
		return false
	}
	found := map[string]bool{}
	var look func(t *kernel.Term)
	look = func(t *kernel.Term) {
		if t.Op == kernel.OpVar {
			found[t.Name] = true
		}
		args := t.Args
		if t.Op == kernel.OpAt || t.Op == kernel.OpSlice {
			args = args[:1]
		}
		for _, a := range args {
			look(a)
		}
	}
	look(h.ways[0][0])
	return !slices.ContainsFunc(h.params, func(p *kernel.Term) bool { return !found[p.Name] })
}

// about says whether a claim speaks of the def that a direct helper finds its parameters in.
func (h *Helper) about(goal *kernel.Term) bool {
	return goal.Op == kernel.OpApp && goal.Name == h.ways[0][0].Name || slices.ContainsFunc(goal.Args, h.about)
}

// names counts the parameters in t that are not known.
func (h *Helper) names(t *kernel.Term, known map[string]bool) (n int) {
	for _, p := range h.params {
		if t.Free()[p.Name] && !known[p.Name] {
			n++
		}
	}
	return n
}

// patterns lists the terms in some claims that others can be compared with.
func patterns(claims []*kernel.Term) (out []*kernel.Term) {
	seen := map[int]bool{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if seen[t.Key()] {
			return
		}
		seen[t.Key()] = true
		switch t.Op {
		case kernel.OpApp, kernel.OpAt, kernel.OpSlice, kernel.OpMod:
			if len(t.Args) > 0 && t.Closed() {
				out = append(out, t)
			}
		}
		for _, a := range t.Args {
			in(a)
		}
	}
	for _, c := range claims {
		in(c)
	}
	return out
}

// head is what a term and a pattern for it have in common.
type head struct {
	op   kernel.Op
	name string
}

// help adds what the helpers say of the terms in play.
func (s *search) help(terms []known, try maker) *result {
	if !s.helping {
		return nil
	}
	heads := map[head][]known{}
	for _, k := range terms {
		h := head{k.t.Op, k.t.Name}
		heads[h] = append(heads[h], k)
	}
	for _, h := range s.helpers {
		if h.Foreign && !s.laws {
			continue
		}
		for _, way := range h.ways {
			var end *result
			s.found(h, way, 0, heads, map[string]*kernel.Term{}, func(gen int, at map[string]*kernel.Term) bool {
				end = s.tell(h, gen, at, try)
				return end != nil || s.tired()
			})
			if end != nil || s.tired() {
				return end
			}
		}
	}
	return nil
}

// tell adds what a helper says if its parameters stand for at.
func (s *search) tell(h *Helper, gen int, at map[string]*kernel.Term, try maker) *result {
	if s.deep(gen) {
		return nil
	}
	args := []*kernel.Term{kernel.App(h.name, kernel.Int), kernel.Num(0)}
	name := h.name
	for _, p := range h.params {
		a := at[p.Name]
		if !a.Closed() {
			return nil
		}
		if a.Sort == kernel.Int {
			a = simplify(a)
		}
		args = append(args, a)
		name += fmt.Sprintf(":%d", a.Key())
	}
	if s.lemmas[name] {
		return nil
	}
	s.looks += perUse
	if !s.eager {
		for _, r := range h.requires {
			if r.Op != kernel.OpForall && !s.refuted(s.not(r.Subst(at))) {
				return nil
			}
		}
	}
	s.notes.ofTable = s.notes.ofTable || h.OfTable
	return try(name, gen+1, &kernel.Step{Rule: kernel.Known, Terms: args})
}

// found calls done with each way to make the patterns terms in play, until it
// says that this is enough. gen is how far these are from the claim.
func (s *search) found(h *Helper, ps []*kernel.Term, gen int, heads map[head][]known, at map[string]*kernel.Term, done func(gen int, at map[string]*kernel.Term) bool) bool {
	if len(ps) == 0 {
		return done(gen, at)
	}
	for _, k := range heads[head{ps[0].Op, ps[0].Name}] {
		if s.alike([]pair{{ps[0], k.t}}, h, at, func() bool {
			return s.found(h, ps[1:], max(gen, k.gen), heads, maps.Clone(at), done)
		}) {
			return true
		}
	}
	return false
}

type pair struct{ pattern, term *kernel.Term }

// alike finds what makes each pattern equal to its term, by all that is known to
// be equal, and calls done with it in at, until this gives true.
func (s *search) alike(todo []pair, h *Helper, at map[string]*kernel.Term, done func() bool) bool {
	if s.looks += perMatch; s.tired() {
		return true
	}
	if len(todo) == 0 {
		return done()
	}
	// A sum tells of one parameter if the others are known, so it can wait.
	next := slices.IndexFunc(todo, func(x pair) bool { return !sum(x.pattern) || h.open(x.pattern, at) < 2 })
	if next < 0 {
		return false
	}
	p, t := todo[next].pattern, todo[next].term
	rest := slices.Delete(slices.Clone(todo), next, next+1)
	if p.Sort != t.Sort {
		return false
	}
	bind := func(name string, to *kernel.Term) bool {
		at[name] = to
		defer delete(at, name)
		return s.alike(rest, h, at, done)
	}
	switch {
	case h.open(p, at) == 0:
		return s.same(p.Subst(at), t) && s.alike(rest, h, at, done)
	case p.Op == kernel.OpVar:
		return bind(p.Name, t)
	case sum(p):
		for _, v := range h.params {
			if at[v.Name] == nil && p.Free()[v.Name] {
				to := s.solve(p.Subst(at), t, v.Name)
				return to != nil && bind(v.Name, to)
			}
		}
	}
	for _, m := range s.eq.group(s.eq.rootOf(t)) {
		if m.Op != p.Op || m.Name != p.Name || m.Variant != p.Variant || m.Index != p.Index || len(m.Args) != len(p.Args) {
			continue
		}
		parts := slices.Clone(rest)
		for i, a := range p.Args {
			parts = append(parts, pair{a, m.Args[i]})
		}
		if s.alike(parts, h, at, done) {
			return true
		}
	}
	return false
}

func sum(t *kernel.Term) bool {
	return t.Sort == kernel.Int && (t.Op == kernel.OpAdd || t.Op == kernel.OpMul)
}

// open counts the parameters in p of which it is not known what they stand for.
func (h *Helper) open(p *kernel.Term, at map[string]*kernel.Term) (n int) {
	for _, v := range h.params {
		if at[v.Name] == nil && p.Free()[v.Name] {
			n++
		}
	}
	return n
}

// tired is spent that also counts the arithmetic since the last charge. To
// compare a term with many others may ask for much of it.
func (s *search) tired() bool { return s.looks/7+s.arith.work/160 >= s.budget }
