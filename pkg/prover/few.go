package prover

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// A claim about each number of a range that is written in numbers is one claim for each of them, and
// so is one about each element of a list that is written out. A number that is known to be one of
// these has to be the first, the second and so on for them to say something of it, so each is a case.

// callOf names an argument of a def.
type callOf struct {
	name string
	arg  int
}

// numbersOf gives for each argument of a def the numbers that it has in the facts and the claim, if
// they are few.
func (s *search) numbersOf() map[callOf][]*big.Int {
	if s.fewOf != nil {
		return s.fewOf
	}
	s.fewOf = map[callOf][]*big.Int{}
	been := map[*kernel.Term]bool{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if been[t] {
			return
		}
		been[t] = true
		for i, a := range t.Args {
			if t.Op == kernel.OpApp && a.Op == kernel.OpNum {
				k := callOf{t.Name, i}
				if ns := s.fewOf[k]; len(ns) <= few && !slices.ContainsFunc(ns, func(n *big.Int) bool { return n.Cmp(a.Num) == 0 }) {
					s.fewOf[k] = append(ns, a.Num)
				}
			}
			in(a)
		}
	}
	for _, f := range s.facts {
		in(f)
	}
	for k, ns := range s.fewOf {
		slices.SortFunc(ns, (*big.Int).Cmp)
		if len(ns) < 2 || len(ns) > few || new(big.Int).Sub(ns[len(ns)-1], ns[0]).Cmp(big.NewInt(few)) >= 0 {
			delete(s.fewOf, k)
		}
	}
	return s.fewOf
}

// nextOfFew gives the next case of a number with which the claim calls a def, or what the claim leads
// to, where it is known to be between numbers for which the same is known.
func (s *search) nextOfFew() *kernel.Step {
	if !slices.ContainsFunc(s.terms, func(k known) bool {
		return k.t.Op == kernel.OpApp && s.native[k.t.Key()] && slices.ContainsFunc(k.t.Args, func(a *kernel.Term) bool { return a.Sort == kernel.Int && kernel.Constant(a) == nil })
	}) {
		return nil
	}
	of := s.numbersOf()
	if len(of) == 0 {
		return nil
	}
	for _, k := range s.terms {
		if k.t.Op != kernel.OpApp || !s.native[k.t.Key()] {
			continue
		}
		for i, a := range k.t.Args {
			ns := of[callOf{k.t.Name, i}]
			if ns == nil || kernel.Constant(a) != nil || !s.atMost(kernel.BigNum(ns[0]), a) || !s.atMost(a, kernel.BigNum(ns[len(ns)-1])) {
				continue
			}
			for _, n := range ns {
				at := kernel.BigNum(n)
				if s.eq.find(a) != s.eq.find(at) && s.agreeOn(a, at) && s.once(fmt.Sprintf("only:%d:%s", a.Key(), n)) {
					// So far only the arithmetic knows it, and a call is computed for what its argument equals.
					return &kernel.Step{Rule: kernel.IteCases, Terms: []*kernel.Term{kernel.Ite(kernel.Eq(a, at), kernel.Num(1), kernel.Num(0))}}
				}
				if s.refuted(kernel.Le(a, at)) || s.refuted(kernel.Lt(at, a)) || !s.once(fmt.Sprintf("few:%d:%s", a.Key(), n)) {
					continue
				}
				return &kernel.Step{Rule: kernel.Decide, Terms: []*kernel.Term{a, at}}
			}
		}
	}
	return nil
}

// oneOfFew finds a fact that says of one value which few it may be.
func (s *search) oneOfFew() int {
	for _, id := range s.ors {
		f := s.scope[id]
		if s.closed[id] || f.Op != kernel.OpOr || len(f.Args) > few || s.gens[id] > 0 {
			continue
		}
		var of *kernel.Term
		if !slices.ContainsFunc(f.Args, func(a *kernel.Term) bool {
			if a.Op != kernel.OpEq || s.isKnown(a) {
				return true
			}
			x, n := a.Args[0], a.Args[1]
			if x.Op == kernel.OpNum {
				x, n = n, x
			}
			if len(n.Free()) > 0 || of != nil && of.Key() != x.Key() {
				return true
			}
			of = x
			return false
		}) {
			return id
		}
	}
	return -1
}

func (s *search) isKnown(f *kernel.Term) bool {
	_, is := s.byKey[f.Key()]
	return is
}
