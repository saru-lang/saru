package prover

import (
	"fmt"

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
	env      kernel.Env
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
	undo     []func()
	steps    []pending
	next     int
	limit    int
	budget   int
}

const (
	maxGeneration = 4
	stepBudget    = 60000
)

func Prove(env kernel.Env, sq kernel.Sequent) *kernel.Step {
	for limit := 1; limit <= maxGeneration; limit++ {
		s := &search{
			env: env, scope: map[int]*kernel.Term{}, gens: map[int]int{}, byKey: map[int]int{},
			termSeen: map[int]bool{}, closed: map[int]bool{}, lemmas: map[string]bool{},
			arith: newSimplex(), limit: limit, budget: stepBudget,
		}
		as := sq.Assumptions()
		s.next = len(as)
		var end *result
		for i, h := range as {
			if end = s.add(i, h, 0); end != nil {
				break
			}
		}
		if end == nil {
			end = s.run()
		}
		if end != nil {
			return s.wrap(0, end).step
		}
	}
	return nil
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
		if needsHyp(step.Rule) {
			r.uses[step.Hyp] = true
		}
	}
	s.steps = s.steps[:mark]
	return r
}

func needsHyp(r kernel.Rule) bool {
	return r == kernel.Conj || r == kernel.Split || r == kernel.Inst || r == kernel.Skolem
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
		return leaf(&kernel.Step{Rule: kernel.Contradiction, Hyp: id}, id)
	}
	if other, ok := s.byKey[kernel.Not(f).Key()]; ok {
		return leaf(&kernel.Step{Rule: kernel.Contradiction, Hyp: id, Other: other}, id, other)
	}
	s.collect(f, gen)
	if b := kernel.LinearBound(f); b != nil {
		if why := s.arith.assert(id, b); why != nil {
			return linearLeaf(why)
		}
		return nil
	}
	negated := f.Op == kernel.OpNot
	inner := f
	if negated {
		inner = f.Args[0]
	}
	switch {
	case !negated && f.Op == kernel.OpAnd, negated && inner.Op == kernel.OpOr:
		return s.take(&kernel.Step{Rule: kernel.Conj, Hyp: id}, gen)
	case !negated && f.Op == kernel.OpForall:
		s.alls = append(s.alls, id)
		s.undo = append(s.undo, func() { s.alls = s.alls[:len(s.alls)-1] })
	case negated && inner.Op == kernel.OpForall:
		w := kernel.Var(fmt.Sprintf("sk!%d", s.next), inner.Args[0].Sort)
		return s.take(&kernel.Step{Rule: kernel.Skolem, Hyp: id, Term: w}, gen)
	case f.Op == kernel.OpOr, negated && (inner.Op == kernel.OpAnd || inner.Op == kernel.OpEq):
		s.ors = append(s.ors, id)
		s.undo = append(s.undo, func() { s.ors = s.ors[:len(s.ors)-1] })
	}
	return nil
}

func (s *search) collect(t *kernel.Term, gen int) {
	if t.Closed() && len(t.Args) > 0 && (t.Sort != kernel.Bool || t.Op == kernel.OpApp) {
		key := t.Key()
		if t.Sort == kernel.Int && (t.Op == kernel.OpAdd || t.Op == kernel.OpMul) {
			key = 0
		}
		if key != 0 && !s.termSeen[key] {
			s.termSeen[key] = true
			s.terms = append(s.terms, known{t, gen})
			s.undo = append(s.undo, func() {
				delete(s.termSeen, key)
				s.terms = s.terms[:len(s.terms)-1]
			})
		}
	}
	for _, a := range t.Args {
		s.collect(a, gen)
	}
}

func (s *search) disjuncts(id int) []*kernel.Term {
	f := s.scope[id]
	if f.Op == kernel.OpOr {
		return f.Args
	}
	in := f.Args[0]
	if in.Op == kernel.OpEq {
		return []*kernel.Term{kernel.Lt(in.Args[0], in.Args[1]), kernel.Lt(in.Args[1], in.Args[0])}
	}
	out := make([]*kernel.Term, len(in.Args))
	for i, a := range in.Args {
		out[i] = kernel.Not(a)
	}
	return out
}

func (s *search) refuted(f *kernel.Term) bool {
	if f.Op == kernel.OpFalse {
		return true
	}
	if _, ok := s.byKey[kernel.Not(f).Key()]; ok {
		return true
	}
	if b := kernel.LinearBound(f); b != nil {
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
		return s.refuted(kernel.Lt(e.Args[0], e.Args[1])) && s.refuted(kernel.Lt(e.Args[1], e.Args[0]))
	}
	return false
}

func (s *search) run() *result {
	mark := len(s.steps)
	for s.budget > 0 {
		if why := s.arith.check(); why != nil {
			return s.wrap(mark, linearLeaf(why))
		}
		best, bestOpen, satisfied := -1, 0, false
		for _, id := range s.ors {
			if s.closed[id] {
				continue
			}
			open := 0
			satisfied = false
			for _, d := range s.disjuncts(id) {
				if _, ok := s.byKey[d.Key()]; ok || d.Op == kernel.OpTrue {
					satisfied = true
					break
				}
				if !s.refuted(d) {
					open++
				}
			}
			if satisfied {
				continue
			}
			if best < 0 || open < bestOpen {
				best, bestOpen = id, open
			}
			if open <= 1 {
				break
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
			return nil
		}
		return s.wrapOrNil(mark, s.split(best))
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
	step := &kernel.Step{Rule: kernel.Split, Hyp: id}
	cases := s.disjuncts(id)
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
