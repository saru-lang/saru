package prover

import (
	"github.com/saru-lang/saru/pkg/kernel"
)

// notes remember what the kernel says about terms while one claim is worked on.
// All tries at the claim share them. They go by the very same term and not by
// its key, because terms that mean the same may differ in what is said of them,
// such as a == b and b == a.
type notes struct {
	// joins says that a search is for lists that are put together in different ways, and quit
	// that it found none. Then it would do only what others do.
	joins, quit bool
	// again says that a search shows that values which are put together again are what they were,
	// and sawAgain that there are such values.
	again, sawAgain bool
	// plainly is how many of the facts in near are about nothing but the variables of the goal.
	plainly int
	// unfolded counts how often the meaning of each def was taken.
	unfolded map[string]int
	// lone says that a claim is shown by what its calls mean, however deep they are in it.
	lone bool
	// alone has the proofs of claims that hold whatever else is known, or nil for no proof.
	alone   map[int]*kernel.Step
	bounds  map[*kernel.Term]*kernel.Bound
	parts   map[*kernel.Term][]*kernel.Term
	nots    map[*kernel.Term]*kernel.Term
	plains  map[*kernel.Term]bool // which speak of arithmetic alone
	follows map[premise][]*kernel.Term
	loops   map[string]bool // which defs call themselves
	circles map[string]bool // and which do so, be it through others
	names   map[string]bool // and which are only names for something
	counts  map[int]bool
	rounds  map[string]*rounds // how defs count, or nil for one that does not
	near    []int              // the facts nearest to the goal, from the goal on
	moot    map[int]bool       // the facts that no proof needs
	helpers []*Helper          // the lemmas that may be used though no step names them
	ofTable bool               // that a law of Map or Set said something
}

// premise is all that a step of some rules depends on.
type premise struct {
	rule kernel.Rule
	hyp  *kernel.Term
	term *kernel.Term
}

func newNotes() *notes {
	return &notes{
		bounds: map[*kernel.Term]*kernel.Bound{}, parts: map[*kernel.Term][]*kernel.Term{}, nots: map[*kernel.Term]*kernel.Term{}, plains: map[*kernel.Term]bool{},
		follows: map[premise][]*kernel.Term{}, loops: map[string]bool{}, circles: map[string]bool{}, names: map[string]bool{}, counts: map[int]bool{}, rounds: map[string]*rounds{}, alone: map[int]*kernel.Step{},
	}
}

func (n *notes) bound(f *kernel.Term) *kernel.Bound {
	b, ok := n.bounds[f]
	if !ok {
		b = kernel.LinearBound(f)
		n.bounds[f] = b
	}
	return b
}

func (n *notes) cases(f *kernel.Term) []*kernel.Term {
	c, ok := n.parts[f]
	if !ok {
		c = kernel.Cases(f)
		n.parts[f] = c
	}
	return c
}

func (n *notes) not(f *kernel.Term) *kernel.Term {
	g, ok := n.nots[f]
	if !ok {
		g = kernel.Not(f)
		n.nots[f] = g
	}
	return g
}

// Invalid is what a search panics with when it takes a step that the kernel refuses.
type Invalid struct{ Why error }

func (i Invalid) Error() string { return "the search took a step that is none: " + i.Why.Error() }

// apply gives the facts that follow by a step without cases.
func (s *search) apply(step *kernel.Step) []*kernel.Term {
	var p premise
	switch {
	case len(step.Hyps) == 0 && len(step.Terms) == 1:
		p = premise{step.Rule, nil, step.Terms[0]}
	case len(step.Hyps) == 1 && (step.Rule == kernel.Inst || step.Rule == kernel.Conj):
		p = premise{step.Rule, s.scope[step.Hyps[0]], nil}
		if step.Rule == kernel.Inst {
			p.term = step.Terms[0]
		}
	}
	if known, ok := s.follows[p]; ok {
		return known
	}
	branches, err := kernel.Apply(s.env, s.scope, step)
	if err != nil {
		panic(Invalid{err})
	}
	if p != (premise{}) {
		s.follows[p] = branches[0]
	}
	return branches[0]
}
