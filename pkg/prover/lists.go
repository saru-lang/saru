package prover

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

func joins(t *kernel.Term) bool {
	return t.Op == kernel.OpEmpty || t.Op == kernel.OpPush || t.Op == kernel.OpConcat
}

// joined finds a term equal to t that says how t is put together.
func (s *search) joined(t *kernel.Term) *kernel.Term {
	if joins(t) {
		return t
	}
	for _, m := range s.eq.group(s.eq.rootOf(t)) {
		if joins(m) {
			return m
		}
	}
	return nil
}

// pieces lists what t is joined from, up to known equalities. Negative numbers
// stand for single elements. busy holds the lists being taken apart.
func (s *search) pieces(t *kernel.Term, busy map[int]bool) []int {
	k := s.eq.find(t)
	m := s.joined(t)
	if m == nil || busy[k] {
		return []int{k}
	}
	busy[k] = true
	defer delete(busy, k)
	switch m.Op {
	case kernel.OpPush:
		return append(s.pieces(m.Args[0], busy), -s.eq.find(m.Args[1]))
	case kernel.OpConcat:
		return append(s.pieces(m.Args[0], busy), s.pieces(m.Args[1], busy)...)
	}
	return nil
}

// takeApart derives that t equals a term joined from its pieces.
func (s *search) takeApart(t *kernel.Term, gen int, busy map[int]bool) (*kernel.Term, *result) {
	k := s.eq.find(t)
	m := s.joined(t)
	if m == nil || busy[k] {
		root := s.eq.rootOf(t)
		_, r := s.link(t, root, gen)
		return root, r
	}
	busy[k] = true
	defer delete(busy, k)
	out := m
	if m.Op != kernel.OpEmpty {
		first, r := s.takeApart(m.Args[0], gen, busy)
		if r != nil {
			return nil, r
		}
		second := s.eq.rootOf(m.Args[1])
		if m.Op == kernel.OpConcat {
			if second, r = s.takeApart(m.Args[1], gen, busy); r != nil {
				return nil, r
			}
			out = kernel.Concat(first, second)
		} else if second.Sort == kernel.Bool {
			second = m.Args[1]
			out = kernel.Push(first, second)
		} else {
			out = kernel.Push(first, second)
		}
		if out.Key() != m.Key() {
			hyps := []int{-1, -1}
			for i, a := range out.Args {
				if a.Key() != m.Args[i].Key() {
					id, r := s.link(m.Args[i], a, gen)
					if r != nil {
						return nil, r
					}
					hyps[i] = id
				}
			}
			if r := s.take(&kernel.Step{Rule: kernel.Congruence, Hyps: hyps, Terms: []*kernel.Term{m, out}}, gen); r != nil {
				return nil, r
			}
		}
	}
	_, r := s.link(t, out, gen)
	return out, r
}

// link derives a == b unless they are one term.
func (s *search) link(a, b *kernel.Term, gen int) (int, *result) {
	if a.Key() == b.Key() {
		return -1, nil
	}
	return s.equate(a, b, gen)
}

// regroup shows that two lists said to differ are joined from the same pieces.
func (s *search) regroup(id int) *result {
	e := s.scope[id].Args[0]
	a, b := e.Args[0], e.Args[1]
	if a.Sort.Elem() == "" || !slices.Equal(s.pieces(a, map[int]bool{}), s.pieces(b, map[int]bool{})) {
		return nil
	}
	gen := s.gens[id]
	x, r := s.takeApart(a, gen, map[int]bool{})
	if r != nil {
		return r
	}
	y, r := s.takeApart(b, gen, map[int]bool{})
	if r != nil {
		return r
	}
	step := &kernel.Step{Rule: kernel.Regroup, Terms: []*kernel.Term{x, y}}
	if _, err := kernel.Apply(s.env, s.scope, step); err != nil {
		return nil
	}
	return s.take(step, gen)
}

// whole says whether t is put together from a list equal to t itself, such as
// xs[:len(xs)]. Going from one to the other would never end.
func (s *search) whole(t *kernel.Term) bool {
	k := s.eq.find(t)
	return s.eq.find(t.Args[0]) == k || t.Op == kernel.OpConcat && s.eq.find(t.Args[1]) == k
}

// spelledMost is the most elements that spelled looks for.
const spelledMost = 2

// spelled says how many elements t has if they are known one by one, or 0.
func (s *search) spelled(t *kernel.Term) int {
	for _, m := range s.eq.group(s.eq.rootOf(t)) {
		n := 0
		for m.Op == kernel.OpPush && n <= spelledMost {
			m, n = m.Args[0], n+1
		}
		if m.Op == kernel.OpEmpty && n <= spelledMost {
			return n
		}
	}
	return 0
}

// slice relates a slice to the list it is cut from and to the slices it meets.
func (s *search) slice(k known, try maker) *result {
	t := k.t
	l, from, to := t.Args[0], t.Args[1], t.Args[2]
	give := func(t *kernel.Term, gen int) *result {
		return try(fmt.Sprintf("slice:%d", t.Key()), gen, &kernel.Step{Rule: kernel.Sliced, Terms: []*kernel.Term{t}})
	}
	if r := give(t, k.gen); r != nil {
		return r
	}
	// Only for slices that the claim itself names: elsewhere there are too many.
	for i := range s.spelled(t) {
		if k.gen > 0 {
			break
		}
		at := kernel.At(t, kernel.Num(int64(i)))
		if r := try(fmt.Sprintf("spelled:%d", at.Key()), k.gen, &kernel.Step{Rule: kernel.ListRead, Terms: []*kernel.Term{at}}); r != nil {
			return r
		}
	}
	if !s.deep(k.gen) {
		for _, m := range s.eq.group(s.eq.rootOf(l)) {
			if m.Key() != l.Key() && (m.Op == kernel.OpPush || m.Op == kernel.OpConcat || m.Op == kernel.OpSlice) && !s.whole(m) {
				if r := give(kernel.Slice(m, from, to), k.gen+1); r != nil {
					return r
				}
			}
		}
	}
	for _, o := range s.terms[:len(s.terms):len(s.terms)] {
		u := o.t
		if u.Op != kernel.OpSlice || u.Key() == t.Key() || u.Args[0].Key() != l.Key() || u.Args[1].Key() != to.Key() {
			continue
		}
		if !s.termSeen[kernel.Concat(t, u).Key()] && !s.termSeen[kernel.Slice(l, from, u.Args[2]).Key()] {
			continue
		}
		name := fmt.Sprintf("adjoin:%d:%d", t.Key(), u.Key())
		if r := try(name, max(k.gen, o.gen), &kernel.Step{Rule: kernel.Adjoin, Terms: []*kernel.Term{t, u}}); r != nil {
			return r
		}
	}
	return nil
}
