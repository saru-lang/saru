package prover

import (
	"fmt"
	"math/big"

	"github.com/saltbo/attest/pkg/kernel"
)

type fact struct {
	f   *kernel.Term
	gen int
}

type known struct {
	t   *kernel.Term
	gen int
}

type result struct {
	step *kernel.Step
	uses map[int]bool
}

type pending struct {
	step  *kernel.Step
	facts int
}

// search is a tableau prover. Every step it takes is computed by the kernel's
// own Apply, so what it returns can be replayed by kernel.Check.
type search struct {
	env      *kernel.Env
	scope    map[int]*kernel.Term
	gens     map[int]int
	byKey    map[int]int
	terms    []known
	termSeen map[int]bool
	alls     []int
	ors      []int
	closed   map[int]bool
	lemmas   map[string]bool
	arith    *simplex
	eq       *classes
	// nonlinear holds the products that linear facts treat as unknowns.
	nonlinear map[int]known
	thorough  bool
	// hasty says that no simpler form of a count is worth waiting for.
	hasty  bool
	folded bool
	goal   map[int]bool
	differ []int
	needed map[int]bool
	// computed holds the terms whose value is known, and telling says that the
	// next fact is what the kernel computed.
	computed map[int]bool
	telling  bool
	// patient lets the kernel compute for long.
	patient bool
	loops   map[string]bool // which defs call themselves
	undo    []func()
	steps   []pending
	next    int
	limit   int
	held    bool // whether the limit kept anything back
	bounds  map[*kernel.Term]*kernel.Bound
	parts   map[*kernel.Term][]*kernel.Term
	out     map[int]bool
	// budget is spent by the work done: looks counts what was looked at since
	// it was last charged.
	budget int
	looks  int
	given  map[[3]int]bool
	counts map[int]bool
	solved map[solving]*kernel.Term
	cuts   int
}

// A unit of effort takes about a microsecond.
const (
	maxGeneration = 4
	quickEffort   = 30000
	effortLimit   = 500000
	maxCuts       = 40
)

// Quick searches for a proof with little effort, which is enough for most
// claims that hold.
func Quick(env *kernel.Env, sq kernel.Sequent) *kernel.Step {
	return deepen(env, sq, usual, quickEffort)
}

// Prove tries much harder.
func Prove(env *kernel.Env, sq kernel.Sequent) *kernel.Step {
	if p := deepen(env, sq, thorough, quickEffort); p != nil {
		return p
	}
	if p := deepen(env, sq, usual, effortLimit); p != nil {
		return p
	}
	if p := deepen(env, sq, thorough, effortLimit); p != nil {
		return p
	}
	return deepen(env, sq, usual, 4*effortLimit)
}

// deepen looks at the arithmetic facts alone when the goal is arithmetic, then
// at everything with ever deeper unfolding.
func deepen(env *kernel.Env, sq kernel.Sequent, m mode, effort int) *kernel.Step {
	if m == usual && plain(sq.Goal) {
		if p, _ := attempt(env, sq, 1, plainOnly, effort); p != nil {
			return p
		}
	}
	if m == usual {
		if p, _ := attempt(env, sq, 2, sealed, effort/3); p != nil {
			return p
		}
		for limit := 1; limit <= 2; limit++ {
			p, more := attempt(env, sq, limit, folded, effort/3)
			if p != nil {
				return p
			}
			if !more {
				break
			}
		}
	}
	for limit := 1; limit <= maxGeneration; limit++ {
		p, more := attempt(env, sq, limit, m, effort)
		if p != nil {
			return p
		}
		if !more {
			break
		}
	}
	return nil
}

type mode uint8

const (
	usual mode = iota
	// plainOnly looks at the arithmetic facts alone.
	plainOnly
	// folded takes apart no def but the one the goal is about. It is quick to
	// see what follows from facts that speak of the same defs.
	folded
	// sealed takes apart no def at all: what defs promise is often enough.
	sealed
	// thorough also finds that products of equal factors are equal and looks
	// for elements of joined lists, and computes calls that could be unfolded
	// just as well. This matters seldom and takes effort away from other steps.
	thorough
)

func plain(t *kernel.Term) bool {
	if t.Op == kernel.OpApp || t.Op == kernel.OpForall || t.Op == kernel.OpEq && t.Args[0].Sort != kernel.Int {
		return false
	}
	for _, a := range t.Args {
		if !plain(a) {
			return false
		}
	}
	return true
}

// attempt also says whether a higher limit would make a difference.
func attempt(env *kernel.Env, sq kernel.Sequent, limit int, m mode, effort int) (*kernel.Step, bool) {
	s := &search{
		env: env, scope: map[int]*kernel.Term{}, gens: map[int]int{}, byKey: map[int]int{},
		termSeen: map[int]bool{}, closed: map[int]bool{}, lemmas: map[string]bool{},
		arith: newSimplex(), eq: newClasses(), bounds: map[*kernel.Term]*kernel.Bound{}, parts: map[*kernel.Term][]*kernel.Term{}, out: map[int]bool{}, nonlinear: map[int]known{}, needed: map[int]bool{}, computed: map[int]bool{}, loops: map[string]bool{}, patient: effort >= effortLimit/3, limit: limit, budget: effort, given: map[[3]int]bool{}, counts: map[int]bool{}, solved: map[solving]*kernel.Term{}, thorough: m == thorough, folded: m == folded || m == sealed,
	}
	if m == folded {
		s.goal = map[int]bool{sq.Goal.Key(): true}
		for _, a := range sq.Goal.Args {
			s.goal[a.Key()] = true
		}
	}
	as := sq.Assumptions()
	s.next = len(as)
	var end *result
	for i, h := range as {
		if m == plainOnly && !plain(h) {
			continue
		}
		if end = s.add(i, h, 0); end != nil {
			break
		}
	}
	if end == nil {
		end = s.run()
	}
	if end == nil {
		return nil, s.held
	}
	return s.wrap(0, end).step, false
}

func leaf(step *kernel.Step, uses ...int) *result {
	r := &result{step, map[int]bool{}}
	for _, u := range uses {
		r.uses[u] = true
	}
	return r
}

func linearLeaf(why []kernel.Coef) *result {
	r := leaf(&kernel.Step{Rule: kernel.Linear, Coefs: why})
	for _, c := range why {
		r.uses[c.Hyp] = true
	}
	return r
}

func (s *search) wrap(mark int, r *result) *result {
	for i := len(s.steps) - 1; i >= mark; i-- {
		p := s.steps[i]
		used := false
		for id := p.step.Out; id < p.step.Out+p.facts; id++ {
			used = used || r.uses[id]
			delete(r.uses, id)
		}
		if !used {
			continue
		}
		step := *p.step
		step.Next = []*kernel.Step{r.step}
		r.step = &step
		for _, h := range step.Hyps {
			if h >= 0 {
				r.uses[h] = true
			}
		}
	}
	s.steps = s.steps[:mark]
	return r
}

func (s *search) take(step *kernel.Step, gen int) *result {
	var facts []*kernel.Term
	if s.telling = step.Rule == kernel.Compute; s.telling {
		facts = []*kernel.Term{s.fact(step.Terms[0])}
	} else {
		branches, err := kernel.Apply(s.env, s.scope, step)
		if err != nil {
			panic(fmt.Sprintf("prover took an invalid step: %v", err))
		}
		facts = branches[0]
	}
	s.budget -= 5
	step.Out = s.next
	s.next += len(facts)
	s.steps = append(s.steps, pending{step, len(facts)})
	for i, f := range facts {
		if r := s.add(step.Out+i, f, gen); r != nil {
			return r
		}
	}
	return nil
}

func (s *search) add(id int, f *kernel.Term, gen int) *result {
	told := s.telling
	s.telling = false
	if f.Op == kernel.OpTrue {
		return nil
	}
	key := f.Key()
	if _, dup := s.byKey[key]; dup {
		return nil
	}
	s.scope[id], s.gens[id], s.byKey[key] = f, gen, id
	s.undo = append(s.undo, func() {
		delete(s.scope, id)
		delete(s.gens, id)
		delete(s.byKey, key)
	})
	if f.Op == kernel.OpFalse {
		return leaf(&kernel.Step{Rule: kernel.Contradiction, Hyps: []int{id}}, id)
	}
	if other, ok := s.byKey[kernel.Not(f).Key()]; ok {
		return leaf(&kernel.Step{Rule: kernel.Contradiction, Hyps: []int{id, other}}, id, other)
	}
	if told {
		if f.Op != kernel.OpEq || f.Args[1].Op == kernel.OpNum && f.Args[0].Op == kernel.OpNum {
			return nil // it was said of the whole fact, or of a condition
		}
	} else if done, r := s.settle(f, gen); done {
		return r
	}
	if r := s.collect(f, gen); r != nil {
		return r
	}
	if b := s.bound(f); b != nil {
		for _, k := range termKeys(b.Atoms) {
			if t := b.Atoms[k]; t.Op == kernel.OpMul {
				if old, ok := s.nonlinear[k]; !ok || gen < old.gen {
					s.nonlinear[k] = known{t, gen}
				}
				if s.thorough {
					if r := s.product(t, gen); r != nil {
						return r
					}
				}
			}
		}
		if why := s.arith.assert(id, b); why != nil {
			return linearLeaf(why)
		}
	}
	if r := s.relate(id, f, gen); r != nil {
		return r
	}
	negated := f.Op == kernel.OpNot
	inner := f
	if negated {
		inner = f.Args[0]
	}
	switch {
	case !negated && f.Op == kernel.OpAnd, negated && inner.Op == kernel.OpOr:
		return s.take(&kernel.Step{Rule: kernel.Conj, Hyps: []int{id}}, gen)
	case !negated && f.Op == kernel.OpForall:
		s.alls = append(s.alls, id)
		s.undo = append(s.undo, func() { s.alls = s.alls[:len(s.alls)-1] })
	case negated && inner.Op == kernel.OpForall:
		w := kernel.Var(fmt.Sprintf("sk!%d", s.next), inner.Args[0].Sort)
		return s.take(&kernel.Step{Rule: kernel.Skolem, Hyps: []int{id}, Terms: []*kernel.Term{w}}, gen)
	case s.cases(f) != nil:
		s.ors = append(s.ors, id)
		s.undo = append(s.undo, func() { s.ors = s.ors[:len(s.ors)-1] })
	}
	return nil
}

func (s *search) collect(t *kernel.Term, gen int) *result {
	s.looks++
	atom := t.Sort != kernel.Bool || t.Op == kernel.OpApp || t.Op == kernel.OpAt || t.Op == kernel.OpField
	if atom && s.termSeen[t.Key()] {
		return nil // its parts have been seen too
	}
	if atom && len(t.Free()) == 0 {
		if done, r := s.compute(t, gen); done {
			return r
		}
	}
	for _, a := range t.Args {
		if r := s.collect(a, gen); r != nil {
			return r
		}
	}
	if !atom || !t.Closed() || t.Op == kernel.OpNum || t.Op == kernel.OpAdd || t.Op == kernel.OpMul {
		return nil
	}
	return s.see(t, gen)
}

// see puts a term in play.
func (s *search) see(t *kernel.Term, gen int) *result {
	key := t.Key()
	s.termSeen[key] = true
	s.terms = append(s.terms, known{t, gen})
	s.undo = append(s.undo, func() {
		delete(s.termSeen, key)
		s.terms = s.terms[:len(s.terms)-1]
	})
	return s.sign(t, gen)
}

// product makes sure that products of equal factors are found equal.
func (s *search) product(t *kernel.Term, gen int) *result {
	if s.termSeen[t.Key()] {
		return nil
	}
	if t.Args[0].Op == kernel.OpMul {
		if r := s.product(t.Args[0], gen); r != nil {
			return r
		}
	}
	s.termSeen[t.Key()] = true
	s.undo = append(s.undo, func() { delete(s.termSeen, t.Key()) })
	return s.sign(t, gen)
}

// bound and cases remember what the kernel says of a fact. Facts that mean the
// same may differ in it, such as a == b and b == a.
func (s *search) bound(f *kernel.Term) *kernel.Bound {
	b, ok := s.bounds[f]
	if !ok {
		b = kernel.LinearBound(f)
		s.bounds[f] = b
	}
	return b
}

func (s *search) cases(f *kernel.Term) []*kernel.Term {
	c, ok := s.parts[f]
	if !ok {
		c = kernel.Cases(f)
		s.parts[f] = c
	}
	return c
}

// refuted says whether what is known rules f out. That stays so for all that
// is learned later.
func (s *search) refuted(f *kernel.Term) bool {
	key := f.Key()
	if s.out[key] {
		return true
	}
	if !s.contradicts(f) {
		return false
	}
	s.out[key] = true
	s.undo = append(s.undo, func() { delete(s.out, key) })
	return true
}

func (s *search) contradicts(f *kernel.Term) bool {
	s.looks++
	if f.Op == kernel.OpFalse {
		return true
	}
	if _, ok := s.byKey[kernel.Not(f).Key()]; ok {
		return true
	}
	if b := s.bound(f); b != nil {
		if s.arith.holds(b) {
			return false
		}
		mark := s.arith.mark()
		bad := s.arith.assert(-1, b) != nil || s.arith.check() != nil
		s.arith.reset(mark)
		return bad
	}
	if f.Op == kernel.OpAnd {
		for _, a := range f.Args {
			if s.refuted(a) {
				return true
			}
		}
	}
	if f.Op == kernel.OpOr {
		for _, a := range f.Args {
			if !s.refuted(a) {
				return false
			}
		}
		return true
	}
	if f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpOr {
		for _, a := range f.Args[0].Args {
			if s.refuted(kernel.Not(a)) {
				return true
			}
		}
	}
	if f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpAnd {
		for _, a := range f.Args[0].Args {
			if !s.refuted(kernel.Not(a)) {
				return false
			}
		}
		return true
	}
	if f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpEq {
		e := f.Args[0]
		if s.eq.find(e.Args[0]) == s.eq.find(e.Args[1]) {
			return true
		}
		if e.Args[0].Sort != kernel.Int {
			return false
		}
		return s.refuted(kernel.Lt(e.Args[0], e.Args[1])) && s.refuted(kernel.Lt(e.Args[1], e.Args[0]))
	}
	return false
}

// satisfied says whether the current model of the arithmetic already makes f
// true, so that nothing is learned by assuming it.
func (s *search) satisfied(f *kernel.Term) bool {
	s.looks++
	if _, ok := s.byKey[f.Key()]; ok || f.Op == kernel.OpTrue {
		return true
	}
	if b := s.bound(f); b != nil {
		return s.arith.holds(b)
	}
	if f.Op == kernel.OpAnd {
		for _, a := range f.Args {
			if !s.satisfied(a) {
				return false
			}
		}
		return true
	}
	for _, c := range s.cases(f) {
		if s.satisfied(c) {
			return true
		}
	}
	return false
}

func (s *search) run() *result {
	mark := len(s.steps)
	for s.budget > 0 {
		s.arith.left = s.budget * 100
		if why := s.arith.check(); why != nil {
			return s.wrap(mark, linearLeaf(why))
		}
		s.budget -= s.arith.work/160 + s.looks/7
		s.arith.work, s.looks = 0, 0
		best, bestOpen := -1, 0
		for _, id := range s.ors {
			if s.closed[id] {
				continue
			}
			open, met, known := 0, false, false
			for _, d := range s.cases(s.scope[id]) {
				if _, ok := s.byKey[d.Key()]; ok || d.Op == kernel.OpTrue {
					known = true
					break
				}
				if s.satisfied(d) {
					met = true
					open++
				} else if !s.refuted(d) {
					open++
				}
			}
			if known {
				continue
			}
			if open <= 1 {
				best, bestOpen = id, open
				break
			}
			if !met && (best < 0 || open < bestOpen) {
				best, bestOpen = id, open
			}
		}
		if best >= 0 && bestOpen <= 1 {
			return s.wrapOrNil(mark, s.split(best))
		}
		added, end := s.lemmaRound()
		if end != nil {
			return s.wrap(mark, end)
		}
		if added {
			continue
		}
		if best < 0 {
			best = s.unmet()
		}
		if best < 0 {
			step := s.fraction()
			if step == nil {
				return nil
			}
			if r := s.take(step, 0); r != nil {
				return s.wrap(mark, r)
			}
			continue
		}
		return s.wrapOrNil(mark, s.split(best))
	}
	return nil
}

// unmet finds an alternative that one model of the arithmetic leaves open.
// Asking what is refuted moves the model, so it is not asked here.
func (s *search) unmet() int {
	if s.arith.check() != nil {
		return -1
	}
	for _, id := range s.ors {
		met := s.closed[id]
		for _, c := range s.cases(s.scope[id]) {
			met = met || s.satisfied(c)
		}
		if !met {
			return id
		}
	}
	return -1
}

// fraction finds an unknown that the arithmetic model gives no whole value and
// splits its range there.
func (s *search) fraction() *kernel.Step {
	if s.cuts == maxCuts {
		return nil
	}
	for _, id := range sortedKeys(s.scope) {
		b := s.bound(s.scope[id])
		if b == nil {
			continue
		}
		for _, k := range termKeys(b.Coef) {
			v, ok := s.arith.atoms[k]
			if !ok || s.arith.val[v].isInt() {
				continue
			}
			x := s.arith.val[v].rat()
			floor := new(big.Int).Div(x.Num(), x.Denom())
			if s.once(fmt.Sprintf("cut:%d:%s", k, floor)) {
				s.cuts++
				return &kernel.Step{Rule: kernel.Decide, Terms: []*kernel.Term{b.Atoms[k], kernel.BigNum(floor)}}
			}
		}
	}
	return nil
}

func (s *search) wrapOrNil(mark int, r *result) *result {
	if r == nil {
		return nil
	}
	return s.wrap(mark, r)
}

func (s *search) split(id int) *result {
	s.budget -= 5
	step := &kernel.Step{Rule: kernel.Split, Hyps: []int{id}}
	cases := s.cases(s.scope[id])
	step.Out = s.next
	s.next += len(cases)
	uses := map[int]bool{id: true}
	gen := s.gens[id]
	for i, c := range cases {
		mark, arith, steps := len(s.undo), s.arith.mark(), len(s.steps)
		s.closed[id] = true
		s.undo = append(s.undo, func() { delete(s.closed, id) })
		r := s.add(step.Out+i, c, gen)
		if r != nil {
			r = s.wrap(steps, r)
		} else if r = s.run(); r != nil {
			r = s.wrap(steps, r)
		}
		s.steps = s.steps[:steps]
		for len(s.undo) > mark {
			s.undo[len(s.undo)-1]()
			s.undo = s.undo[:len(s.undo)-1]
		}
		s.arith.reset(arith)
		if r == nil {
			return nil
		}
		if !r.uses[step.Out+i] {
			return r
		}
		delete(r.uses, step.Out+i)
		for u := range r.uses {
			uses[u] = true
		}
		step.Next = append(step.Next, r.step)
	}
	return &result{step, uses}
}
