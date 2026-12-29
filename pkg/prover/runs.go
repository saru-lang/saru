package prover

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// A sum or a list made with for is a call that says how many rounds it goes and through what. A def
// that gives no more than such a call, as total(xs) does, is one to whoever speaks of it. So the
// rules for steps that are written out take how a list is joined, cut or changed for what the call
// gives, by the lemmas that the def has.

// isRun says that t is such a call.
func (s *search) isRun(t *kernel.Term) bool {
	d := s.env.Defs[t.Name]
	return t.Op == kernel.OpApp && d != nil && d.Body != nil && len(t.Args) > 1 && t.Args[0].Sort == kernel.Int &&
		len(d.Lemmas) > 0 && !d.Lemmas[0].Tells
}

// isSummed says that the claim speaks of such a sum, by the def that gives it.
func (s *search) isSummed(name string) bool { return s.summed[name] }

// endsWithin says that a call is known to stop ahead of the end of its list. One that lacks the last
// round of xs + [x] gives what it gives for xs, and one for a list in which an element is replaced
// may still go through that one. Of any other list it leads to nothing that a claim speaks of,
// unless the claim cuts one.
func (s *search) endsWithin(t *kernel.Term) bool {
	if !s.isRun(t) || len(s.cutParts()) > 0 {
		return false
	}
	list := t.Args[s.goesThrough(t)]
	return list.Op != kernel.OpPush && list.Op != kernel.OpSet && s.atMost(kernel.Add(t.Args[0], kernel.Num(1)), lengthOf(list))
}

// cutParts gives the parts of lists that the claim itself speaks of.
func (s *search) cutParts() map[int]bool {
	if s.partsOf == nil {
		s.partsOf = map[int]bool{}
		has(s.facts[s.givens-1], func(t *kernel.Term) bool {
			if t.Op == kernel.OpSlice {
				s.partsOf[t.Key()] = true
			}
			return false
		})
	}
	return s.partsOf
}

// sums notes the defs for a sum or a list that the claim speaks of. What is known of others is
// left as it is, since a claim may stand among hundreds of facts.
func (s *search) sums(claim *kernel.Term) {
	s.summed = map[string]bool{}
	has(claim, func(t *kernel.Term) bool {
		if d := s.env.Defs[t.Name]; t.Op == kernel.OpApp && d != nil && len(d.Lemmas) > 0 {
			s.summed[t.Name] = true
		}
		return false
	})
}

// asks takes a call for one of the claim, which is unfolded.
func (s *search) asks(t *kernel.Term) {
	if key := t.Key(); !s.goal[key] {
		s.goal[key] = true
		s.undo = append(s.undo, func() { delete(s.goal, key) })
	}
}

// alsoAsked does so for a call that is another way to write one of the claim.
func (s *search) alsoAsked(t, u *kernel.Term) {
	if s.written && s.goal[t.Key()] {
		s.asks(u)
	}
}

// sumsUp looks at what a call of the claim gives. If it is a sum or a list made with for, that is
// what the claim is about. An if in what the last round adds is one of the claim, so each of its
// cases is shown apart.
func (s *search) sumsUp(call, f *kernel.Term) {
	if call.Op != kernel.OpApp || !s.goal[call.Key()] {
		return
	}
	for f.Op == kernel.OpOr || f.Op == kernel.OpAnd && len(f.Args) == 1 { // what a lemma requires comes first
		f = f.Args[len(f.Args)-1]
	}
	is := meaning(call, f)
	if s.isRun(is) {
		// A list is one of its own pieces, so it is only taken apart where what it goes through is.
		if is.Sort == kernel.Int || s.composed(is.Args[s.goesThrough(is)]) {
			s.asks(is)
		}
		if s.isSummed(call.Name) && !s.summed[is.Name] {
			s.summed[is.Name] = true
			s.undo = append(s.undo, func() { delete(s.summed, is.Name) })
		}
	}
	if is.Op == kernel.OpIte { // whether there is a round
		is = is.Args[2]
	}
	if is.Op == kernel.OpAdd {
		s.claimsIfs(is, map[int]bool{})
	}
}

// claimsIfs takes the ifs that a sum has as parts for those of the claim, up to mostLast.
func (s *search) claimsIfs(sum *kernel.Term, been map[int]bool) {
	if been[sum.Key()] {
		return
	}
	been[sum.Key()] = true
	for _, x := range sum.Args {
		if x.Op == kernel.OpMul && len(x.Args) == 2 && x.Args[0].Op == kernel.OpNum {
			x = x.Args[1]
		}
		if x.Op == kernel.OpAdd {
			s.claimsIfs(x, been)
		}
		if x.Op != kernel.OpIte || s.claimed[x.Key()] {
			continue
		}
		if s.refuted(x.Args[0]) || s.refuted(s.not(x.Args[0])) { // it leaves no case
			s.claims(x)
		} else if s.lastIfs < mostLast {
			s.lastIfs++
			s.undo = append(s.undo, func() { s.lastIfs-- })
			s.claims(x)
		}
	}
}

// mostLast is for how many such ifs a claim is shown in cases, as each of them doubles the cases.
const mostLast = 4

// fewest is how many rounds are gone through one by one where it is known how many there are.
const fewest = 2

// fewRounds says that a sum or a list goes through so few elements.
func (s *search) fewRounds(t *kernel.Term) bool {
	return s.isRun(t) && isFew(kernel.Constant(t.Args[0]))
}

// isChanged says that a list is another one in which some elements are replaced.
func (s *search) isChanged(t *kernel.Term) bool {
	for _, m := range s.eq.group(s.eq.rootOf(t)) {
		if m.Op == kernel.OpSet {
			return true
		}
	}
	return false
}

// mostChanged is how many places of a list a claim is shown apart for.
const mostChanged = 4

// changedAt gives the places of the elements that are replaced in the lists that all reads at the
// number that it is about.
func changedAt(all *kernel.Term) (out []*kernel.Term) {
	bound := all.Args[0].Name
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if !t.Free()[bound] {
			return
		}
		if t.Op == kernel.OpAt && t.Args[1].Op == kernel.OpVar && t.Args[1].Name == bound {
			for l := t.Args[0]; l.Op == kernel.OpSet && len(out) < mostChanged; l = l.Args[0] {
				if !l.Args[1].Free()[bound] {
					out = append(out, l.Args[1])
				}
			}
		}
		for _, a := range t.Args {
			in(a)
		}
	}
	in(all.Args[1])
	return out
}

// inTwo joins a list again that is cut in two, where the claim has the sum of all of it and that
// of its second part, as in total(xs) == f(xs[0]) + total(xs[1:]).
func (s *search) inTwo(terms []known, try maker) *result {
	cuts := s.cutParts()
	if len(cuts) == 0 {
		return nil
	}
	for _, k := range terms {
		t := k.t
		if t.Op != kernel.OpSlice || k.gen > 0 || t.Args[1].Op == kernel.OpNum && t.Args[1].Num.Sign() == 0 {
			continue
		}
		list := t.Args[0]
		if !cuts[t.Key()] || !s.isRunThrough(list, terms) || !s.isRunThrough(t, terms) || s.eq.find(t.Args[2]) != s.eq.find(kernel.Len(list)) {
			continue
		}
		start := kernel.Slice(list, kernel.Num(0), t.Args[1])
		for _, c := range terms { // what the few elements ahead of the cut give is seen from each
			if at := s.goesThrough(c.t); at >= 0 && s.goal[c.t.Key()] && c.t.Args[at].Key() == list.Key() && !s.isRun(c.t) {
				args := slices.Clone(c.t.Args)
				args[at] = start
				s.asks(kernel.App(c.t.Name, c.t.Sort, args...))
			}
		}
		if r := try(fmt.Sprintf("inTwo:%d", t.Key()), k.gen, &kernel.Step{Rule: kernel.Adjoin, Terms: []*kernel.Term{start, t}}); r != nil {
			return r
		}
		all := kernel.Slice(list, kernel.Num(0), t.Args[2])
		if r := try(fmt.Sprintf("%d:%d", kernel.Sliced, all.Key()), k.gen, &kernel.Step{Rule: kernel.Sliced, Terms: []*kernel.Term{all}}); r != nil {
			return r
		}
	}
	return nil
}

// goesThrough gives the argument of a call that is the list which a sum or a list made with for goes
// through, also where a def gives that alone, or -1.
func (s *search) goesThrough(t *kernel.Term) int {
	if d := s.env.Defs[t.Name]; t.Op == kernel.OpApp && d != nil && len(d.Lemmas) > 0 {
		return d.Lemmas[0].Arg
	}
	return -1
}

// isRunThrough says that such a call for a list is known.
func (s *search) isRunThrough(list *kernel.Term, terms []known) bool {
	for _, k := range terms {
		if at := s.goesThrough(k.t); at >= 0 && k.t.Args[at].Key() == list.Key() {
			return true
		}
	}
	return false
}

func isFew(n *big.Int) bool { return n != nil && n.Cmp(big.NewInt(fewest)) <= 0 }
