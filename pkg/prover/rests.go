package prover

import (
	"fmt"

	"github.com/saru-lang/saru/pkg/kernel"
)

// restsMost is how many rests by the same number are compared with each other.
const restsMost = 6

// sameRests finds how two rests x % d and y % d by an unknown d belong together. Each is its
// number without d times its quotient. If all that is left of the difference of both is d times
// something, that can only be 0, because both rests lie between 0 and d. The arithmetic does not
// see this, since d times a quotient is an unknown to it.
func (s *search) sameRests() (added bool, end *result) {
	by := map[int][]known{}
	var order []int
	for _, k := range s.terms {
		if k.t.Op != kernel.OpMod || k.t.Args[1].Op == kernel.OpNum || len(k.t.Args[1].Factors()) != 1 || len(k.t.Args[1].Poly().Parts) != 1 {
			continue
		}
		d := k.t.Args[1].Key()
		if by[d] == nil {
			order = append(order, d)
		}
		if len(by[d]) < restsMost {
			by[d] = append(by[d], k)
		}
	}
	take := func(name string, gen int, step *kernel.Step) *result {
		if !s.once(name) {
			return nil
		}
		added = true
		return s.take(step, gen)
	}
	for _, of := range order {
		for i, a := range by[of] {
			for _, b := range by[of][:i] {
				if s.looks++; s.eq.find(a.t) == s.eq.find(b.t) {
					continue
				}
				times := timesOf(a.t, b.t)
				if times == nil {
					continue
				}
				if r := s.onlyNone(a.t.Args[1], times, max(a.gen, b.gen), take); r != nil || added {
					return added, r
				}
			}
		}
	}
	return added, nil
}

// onlyNone shows that a number is 0 if d times it is smaller than d, whatever its sign.
func (s *search) onlyNone(d, times *kernel.Term, gen int, take func(string, int, *kernel.Step) *result) *result {
	none, less := kernel.Num(0), kernel.Num(-1)
	above, ok := s.byKey[kernel.Lt(none, d).Key()]
	if !ok {
		if !s.refuted(kernel.Le(d, none)) {
			return nil
		}
		return take(fmt.Sprintf("rest:%d", d.Key()), gen, &kernel.Step{Rule: kernel.Decide, Terms: []*kernel.Term{d, none}})
	}
	for _, at := range []*kernel.Term{none, less} {
		if r := take(fmt.Sprintf("rest:%d:%d", times.Key(), at.Key()), gen, &kernel.Step{Rule: kernel.Decide, Terms: []*kernel.Term{times, at}}); r != nil {
			return r
		}
	}
	for _, f := range []*kernel.Term{kernel.Le(times, none), kernel.Lt(none, times), kernel.Le(times, less), kernel.Lt(less, times)} {
		if id, ok := s.byKey[f.Key()]; ok {
			if r := take(fmt.Sprintf("rest:%d by %d", f.Key(), d.Key()), gen, &kernel.Step{Rule: kernel.Product, Hyps: []int{above, id}}); r != nil {
				return r
			}
		}
	}
	return nil
}

// timesOf gives how many times d the rests x % d and y % d differ, if that can be told, with
// each rest by d in x and y written as its number without d times its quotient.
func timesOf(a, b *kernel.Term) *kernel.Term {
	d := a.Args[1]
	left := kernel.Sub(a.Args[0], b.Args[0])
	for range 3 {
		var rest *kernel.Part
		for _, x := range left.Poly().Parts {
			if x.Atom.Op == kernel.OpMod && x.Atom.Args[1].Key() == d.Key() {
				rest = &x
				break
			}
		}
		if rest == nil {
			break
		}
		x := rest.Atom
		more := kernel.Sub(kernel.Sub(x.Args[0], kernel.Mul(d, kernel.Div(x.Args[0], d))), x)
		left = kernel.Add(left, kernel.Mul(kernel.BigNum(rest.By), more))
	}
	sum := left.Poly()
	if sum.Const.Sign() != 0 {
		return nil
	}
	times := kernel.Sub(kernel.Div(b.Args[0], d), kernel.Div(a.Args[0], d))
	for _, x := range sum.Parts {
		others, found := kernel.BigNum(x.By), false
		for _, f := range x.Atom.Factors() {
			if !found && f.Key() == d.Key() {
				found = true
				continue
			}
			others = kernel.Mul(others, f)
		}
		if !found {
			return nil
		}
		times = kernel.Add(times, others)
	}
	return times
}
