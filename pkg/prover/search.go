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
	nonlinear map[int]*kernel.Term
	differ    []int
	needed    map[int]bool
	undo      []func()
	steps     []pending
	next      int
	limit     int
	budget    int
	cuts      int
}

const (
	maxGeneration = 4
	quickEffort   = 3000
	effortLimit   = 100000
	maxCuts       = 40
)

// Quick searches for a proof with little effort, which is enough for most
// claims that hold. Prove tries much harder.
func Quick(env *kernel.Env, sq kernel.Sequent) *kernel.Step { return deepen(env, sq, quickEffort) }

func Prove(env *kernel.Env, sq kernel.Sequent) *kernel.Step {
	if p := Quick(env, sq); p != nil {
		return p
	}
	return deepen(env, sq, effortLimit)
}

// deepen looks at the arithmetic facts alone when the goal is arithmetic, then
// at everything with ever deeper unfolding.
func deepen(env *kernel.Env, sq kernel.Sequent, effort int) *kernel.Step {
	if plain(sq.Goal) {
		if p := attempt(env, sq, 1, true, effort); p != nil {
			return p
		}
	}
	for limit := 1; limit <= maxGeneration; limit++ {
		if p := attempt(env, sq, limit, false, effort); p != nil {
			return p
		}
	}
	return nil
}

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

func attempt(env *kernel.Env, sq kernel.Sequent, limit int, arithmetic bool, effort int) *kernel.Step {
	s := &search{
		env: env, scope: map[int]*kernel.Term{}, gens: map[int]int{}, byKey: map[int]int{},
		termSeen: map[int]bool{}, closed: map[int]bool{}, lemmas: map[string]bool{},
		arith: newSimplex(), eq: newClasses(), nonlinear: map[int]*kernel.Term{}, needed: map[int]bool{}, limit: limit, budget: effort,
	}
	as := sq.Assumptions()
	s.next = len(as)
	var end *result
	for i, h := range as {
		if arithmetic && !plain(h) {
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
		return nil
	}
	return s.wrap(0, end).step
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
	branches, err := kernel.Apply(s.env, s.scope, step)
	if err != nil {
		panic(fmt.Sprintf("prover took an invalid step: %v", err))
	}
	s.budget--
	facts := branches[0]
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
	if r := s.collect(f, gen); r != nil {
		return r
	}
	if b := kernel.LinearBound(f); b != nil {
		for _, k := range sortedKeys(b.Atoms) {
			if t := b.Atoms[k]; t.Op == kernel.OpMul {
				s.nonlinear[k] = t
				if r := s.product(t, gen); r != nil {
					return r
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
	case kernel.Cases(f) != nil:
		s.ors = append(s.ors, id)
		s.undo = append(s.undo, func() { s.ors = s.ors[:len(s.ors)-1] })
	}
	return nil
}

func (s *search) collect(t *kernel.Term, gen int) *result {
	for _, a := range t.Args {
		if r := s.collect(a, gen); r != nil {
			return r
		}
	}
	atom := t.Sort != kernel.Bool || t.Op == kernel.OpApp || t.Op == kernel.OpAt || t.Op == kernel.OpField
	if !atom || !t.Closed() || t.Op == kernel.OpNum || t.Op == kernel.OpAdd || t.Op == kernel.OpMul {
		return nil
	}
	key := t.Key()
	if s.termSeen[key] {
		return nil
	}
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

func (s *search) refuted(f *kernel.Term) bool {
	if f.Op == kernel.OpFalse {
		return true
	}
	if _, ok := s.byKey[kernel.Not(f).Key()]; ok {
		return true
	}
	if b := kernel.LinearBound(f); b != nil {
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
	if _, ok := s.byKey[f.Key()]; ok || f.Op == kernel.OpTrue {
		return true
	}
	if b := kernel.LinearBound(f); b != nil {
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
	for _, c := range kernel.Cases(f) {
		if s.satisfied(c) {
			return true
		}
	}
	return false
}

func (s *search) run() *result {
	mark := len(s.steps)
	for s.budget > 0 {
		if why := s.arith.check(); why != nil {
			return s.wrap(mark, linearLeaf(why))
		}
		s.budget -= s.arith.work / 50
		s.arith.work = 0
		best, bestOpen := -1, 0
		for _, id := range s.ors {
			if s.closed[id] {
				continue
			}
			open, met, known := 0, false, false
			for _, d := range kernel.Cases(s.scope[id]) {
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
		for _, c := range kernel.Cases(s.scope[id]) {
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
		b := kernel.LinearBound(s.scope[id])
		if b == nil {
			continue
		}
		for _, k := range sortedKeys(b.Coef) {
			v, ok := s.arith.atoms[k]
			if !ok || s.arith.val[v].IsInt() {
				continue
			}
			x := s.arith.val[v]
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
	s.budget--
	step := &kernel.Step{Rule: kernel.Split, Hyps: []int{id}}
	cases := kernel.Cases(s.scope[id])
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
