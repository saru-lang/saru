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
	if s.summed == nil {
		s.summed = map[string]bool{}
	}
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
// what the claim is about, and so is one whose length it gives. An if in what the last round adds is
// one of the claim, so each of its cases is shown apart.
func (s *search) sumsUp(call, f *kernel.Term) {
	if call.Op != kernel.OpApp || !s.goal[call.Key()] && !s.close {
		return
	}
	for f.Op == kernel.OpOr || f.Op == kernel.OpAnd && len(f.Args) == 1 { // what a lemma requires comes first
		f = f.Args[len(f.Args)-1]
	}
	is := meaning(call, f)
	if !s.goal[call.Key()] {
		if s.isRun(is) && s.saysOfPieces(call) {
			s.leaveAside(is)
		}
		return
	}
	if is.Op == kernel.OpLen && s.isRun(is.Args[0]) {
		if r := s.counting(is.Args[0].Name); r != nil && r.skips {
			s.asks(is.Args[0])
			s.measures(is)
		}
	}
	if s.isRun(is) {
		// A list is one of its own pieces, so it is only taken apart where what it goes through is.
		if list := is.Args[s.goesThrough(is)]; s.close && s.saysOfPieces(call) && !s.isChanged(list) {
			s.leaveAside(is)
		} else if is.Sort == kernel.Int || s.composed(list) {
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

// claimsIfs takes the ifs that a sum or a joined list has as parts for those of the claim, up to mostLast.
func (s *search) claimsIfs(sum *kernel.Term, been map[int]bool) {
	if been[sum.Key()] {
		return
	}
	been[sum.Key()] = true
	for _, x := range sum.Args {
		if x.Op == kernel.OpMul && len(x.Args) == 2 && x.Args[0].Op == kernel.OpNum {
			x = x.Args[1]
		}
		if x.Op == kernel.OpAdd || x.Op == kernel.OpConcat {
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
		if s.lemmas[cutUp(list)] {
			continue
		}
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

// cutWithin cuts a part of a list that the claim goes through where the claim cuts that list too, as
// xs[i:] at i + 1 in f(xs[i:]) == [xs[i]] + f(xs[i + 1:]).
func (s *search) cutWithin(terms []known, try maker) *result {
	cuts := s.cutParts()
	if len(cuts) == 0 {
		return nil
	}
	for _, k := range terms {
		if s.isRun(k.t) && s.goal[k.t.Key()] {
			if r := s.throughStart(k, terms, try); r != nil {
				return r
			}
		}
		if k.t.Op != kernel.OpSlice || !cuts[k.t.Key()] || !s.isRunThrough(k.t, terms) {
			continue
		}
		list, from, to := k.t.Args[0], k.t.Args[1], k.t.Args[2]
		if places := s.placesOfCuts(terms, cuts, list, list, from, to); len(places) > 0 {
			if r := s.cutAt(k.t, places, k.gen, try); r != nil {
				return r
			}
		}
	}
	return nil
}

// throughStart joins the start of a list, where a sum or a list made with for goes through that and the
// claim has a part that ends where it does, as in f(xs[:j]) == f(xs[:i]) + f(xs[i:j]).
func (s *search) throughStart(run known, terms []known, try maker) *result {
	at, n := s.goesThrough(run.t), run.t.Args[0]
	list := run.t.Args[at]
	for _, k := range terms {
		if k.t.Op != kernel.OpSlice || k.t.Args[0].Key() != list.Key() || !s.cutParts()[k.t.Key()] || !s.isRunThrough(k.t, terms) || !s.agreeOn(k.t.Args[2], n) {
			continue
		}
		first := kernel.Slice(list, kernel.Num(0), k.t.Args[1])
		if r := try(fmt.Sprintf("start:%d:%d", first.Key(), k.t.Key()), k.gen, &kernel.Step{Rule: kernel.Adjoin, Terms: []*kernel.Term{first, k.t}}); r != nil {
			return r
		}
		args := slices.Clone(run.t.Args)
		args[at] = kernel.Slice(list, kernel.Num(0), k.t.Args[2])
		same := kernel.App(run.t.Name, run.t.Sort, args...)
		s.asks(same)
		if r := s.collect(same, k.gen); r != nil {
			return r
		}
	}
	return nil
}

// mostCuts is at how many places a list is cut for the parts of what is made from it.
const mostCuts = 4

// cutAlike cuts a list where the claim cuts what a call makes from it with an element for each of
// its own, as in ids(xs)[:i]: what the call gives is joined from what it gives of the parts of xs, and
// each has as many elements as its part.
func (s *search) cutAlike(terms []known, try maker) *result {
	cuts := s.cutParts()
	if len(cuts) == 0 {
		return nil
	}
	been := map[int]bool{}
	for _, k := range terms {
		if k.t.Op != kernel.OpSlice || !cuts[k.t.Key()] {
			continue
		}
		made := k.t.Args[0]
		list := made
		if at := s.goesThrough(made); at >= 0 && made.Args[at].Sort.Elem() != "" && !s.isRunThrough(made, terms) {
			list = made.Args[at]
		} else if !s.isRunThrough(made, terms) {
			continue
		}
		if been[list.Key()] || !s.agreeOn(kernel.Len(made), kernel.Len(list)) {
			continue
		}
		been[list.Key()] = true
		places := s.placesOfCuts(terms, cuts, made, list, kernel.Num(0), kernel.Len(list))
		if len(places) == 0 {
			continue
		}
		all := kernel.Slice(list, kernel.Num(0), kernel.Len(list))
		if r := try(fmt.Sprintf("%d:%d", kernel.Sliced, all.Key()), k.gen, &kernel.Step{Rule: kernel.Sliced, Terms: []*kernel.Term{all}}); r != nil {
			return r
		}
		if r := s.cutAt(all, places, k.gen, try); r != nil {
			return r
		}
		s.once(cutUp(list))
	}
	return nil
}

// cutAt cuts a part of a list at places, of which the first comes first.
func (s *search) cutAt(part *kernel.Term, places []*kernel.Term, gen int, try maker) *result {
	list, from, to := part.Args[0], part.Args[1], part.Args[2]
	for _, at := range slices.Backward(places) {
		first, second := kernel.Slice(list, from, at), kernel.Slice(list, at, to)
		if r := try(fmt.Sprintf("cut:%d:%d", first.Key(), second.Key()), gen, &kernel.Step{Rule: kernel.Adjoin, Terms: []*kernel.Term{first, second}}); r != nil {
			return r
		}
		if r := s.oneLong(at, to, second, gen); r != nil {
			return r
		}
		to = at
	}
	return s.oneLong(from, to, kernel.Slice(list, from, to), gen)
}

// cutUp names that a list was cut at all places where the claim cuts it.
func cutUp(list *kernel.Term) string { return fmt.Sprintf("cutUp:%d", list.Key()) }

// oneLong says of a part of a list with one element that this is its length, so that what a call gives
// of it is seen from the element.
func (s *search) oneLong(from, to, part *kernel.Term, gen int) *result {
	one := kernel.Num(1)
	if n := kernel.Constant(simplify(kernel.Sub(to, from))); n == nil || n.Cmp(one.Num) != 0 || !s.once(fmt.Sprintf("one:%d", part.Key())) {
		return nil
	}
	_, end := s.showEqual(kernel.Len(part), one, gen)
	return end
}

// placesOfCuts gives the places between two others at which the claim cuts one of two lists of the same
// length, from the first to the last, as far as it is known which comes first.
func (s *search) placesOfCuts(terms []known, cuts map[int]bool, a, b, from, to *kernel.Term) (places []*kernel.Term) {
	for _, k := range terms {
		if k.t.Op != kernel.OpSlice || !cuts[k.t.Key()] || k.t.Args[0].Key() != a.Key() && k.t.Args[0].Key() != b.Key() {
			continue
		}
	next:
		for _, x := range k.t.Args[1:] {
			if len(places) == mostCuts || !s.atMost(from, x) || !s.atMost(x, to) || s.agreeOn(x, from) || s.agreeOn(x, to) {
				continue
			}
			at := 0
			for _, p := range places {
				switch {
				case s.agreeOn(x, p):
					continue next
				case s.atMost(p, x):
					at++
				case !s.atMost(x, p):
					continue next
				}
			}
			places = slices.Insert(places, at, x)
		}
	}
	return places
}

// leaveAside notes a sum or a list of which the lemmas of the call that gives it say all.
func (s *search) leaveAside(run *kernel.Term) {
	if key := run.Key(); !s.byPieces[key] {
		s.byPieces[key] = true
		s.undo = append(s.undo, func() { delete(s.byPieces, key) })
	}
}

// isAside says that nobody needs to look at how a sum or a list is put together: what it gives of a
// list that is joined is known of the call that gives it, or it stops in the middle of a piece. Each
// list that is cut in several ways would lead to such calls, for as many rounds as each piece has.
func (s *search) isAside(t *kernel.Term) bool {
	if !s.isRun(t) || isFew(kernel.Constant(s.eq.rootOf(t.Args[0]))) {
		return false
	}
	if s.byPieces[t.Key()] {
		return true
	}
	list := t.Args[s.goesThrough(t)]
	if s.goal[t.Key()] || s.agreeOn(t.Args[0], lengthOf(list)) {
		return false
	}
	return !slices.ContainsFunc(s.eq.group(s.eq.rootOf(list)), func(m *kernel.Term) bool {
		return (m.Op == kernel.OpPush || m.Op == kernel.OpConcat) && s.agreeOn(t.Args[0], lengthOf(m.Args[0])) || m.Op == kernel.OpSet
	})
}

// isJoined says that a sum or a list goes through a list that is joined from others, or has another
// element somewhere. What its lemmas say of that is all there is to say.
func (s *search) isJoined(t *kernel.Term) bool {
	list := t.Args[s.goesThrough(t)]
	return slices.ContainsFunc(s.eq.group(s.eq.rootOf(list)), func(m *kernel.Term) bool {
		return m.Op == kernel.OpConcat
	})
}

// endsWithOne says that a sum or a list goes through one that is another list and an element. What its
// last round gives is what it gives of that.
func (s *search) endsWithOne(t *kernel.Term) bool {
	return s.isRun(t) && slices.ContainsFunc(s.eq.group(s.eq.rootOf(t.Args[s.goesThrough(t)])), func(m *kernel.Term) bool {
		return m.Op == kernel.OpPush && s.agreeOn(t.Args[0], lengthOf(m))
	})
}

// hasFew says that a call which is no run itself goes through a list of so few elements.
func (s *search) hasFew(t *kernel.Term) bool {
	at := s.goesThrough(t)
	return at >= 0 && t.Args[at].Sort.Elem() != "" && !s.isRun(t) && isFew(kernel.Constant(s.eq.rootOf(kernel.Len(t.Args[at]))))
}

// addsFew says of a sum that it is known to have so few parts, though its length is not written so.
func (s *search) addsFew(t *kernel.Term) bool {
	return t.Sort == kernel.Int && s.isRun(t) && isFew(kernel.Constant(s.eq.rootOf(t.Args[0])))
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
