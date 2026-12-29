package prover

import (
	"github.com/saru-lang/saru/pkg/kernel"
)

// notes remember what the kernel says about terms while one claim is worked on.
// All tries at the claim share them. They go by the very same term and not by
// its key, because terms that mean the same may differ in what is said of them,
// such as a == b and b == a.
type notes struct {
	*said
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
	loops   map[string]bool // which defs call themselves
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

// said is what the kernel says of terms whatever else is known. The claims of a function mostly know
// the same facts, so what follows from these is asked for once and is then the very same terms.
//
// It changes the course of no search: what a search finds here it pays for as if it had asked.
type said struct {
	bounds  map[*kernel.Term]*kernel.Bound
	parts   map[*kernel.Term][]*kernel.Term
	nots    map[*kernel.Term]*kernel.Term
	plains  map[*kernel.Term]bool // which speak of arithmetic alone
	follows map[premise][]*kernel.Term
	about   map[*kernel.Term][]int // the terms that a fact speaks of, or none if it tells nothing
	// ofAllLists has the laws of lists, see showLaw.
	ofAllLists map[int]shownLaw
	// circles says of the defs that were asked for which call themselves, be it through others.
	circles map[string]bool
}

// shownLaw is the proof of a law, and what it takes to find it.
type shownLaw struct {
	proof *kernel.Step
	took  int
}

func newSaid() *said {
	return &said{
		bounds: map[*kernel.Term]*kernel.Bound{}, parts: map[*kernel.Term][]*kernel.Term{}, nots: map[*kernel.Term]*kernel.Term{}, plains: map[*kernel.Term]bool{},
		follows: map[premise][]*kernel.Term{}, about: map[*kernel.Term][]int{}, ofAllLists: map[int]shownLaw{}, circles: map[string]bool{},
	}
}

// Memory keeps what the kernel says of terms from one claim to the next. It is for claims that are
// worked on one after the other, and nil keeps nothing.
type Memory struct{ of map[*kernel.Env]*said }

const (
	// mostSaid is how many facts are kept. To hold more takes more from the collector of garbage
	// than it gives.
	mostSaid = 20000
	// mostEnvs is for the claims of a function with and without the lemmas that no step calls.
	mostEnvs = 2
)

// at gives what is kept for an environment. What follows from a def is another matter in each.
func (m *Memory) at(env *kernel.Env) *said {
	if m == nil {
		return newSaid()
	}
	s := m.of[env]
	if s != nil && len(s.follows)+len(s.nots) <= mostSaid {
		return s
	}
	if m.of == nil || len(m.of) == mostEnvs {
		m.of = map[*kernel.Env]*said{}
	}
	s = newSaid()
	m.of[env] = s
	return s
}

func newNotes(s *said) *notes {
	return &notes{
		said: s, loops: map[string]bool{}, names: map[string]bool{}, counts: map[int]bool{}, rounds: map[string]*rounds{}, alone: map[int]*kernel.Step{},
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
