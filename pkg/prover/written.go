package prover

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// Written decides a claim that is a step written out in full, by rules that whoever writes it can
// know. It never guesses, and neither names nor the order of what is known nor facts about something
// else decide what it shows. It gives nil for a claim that does not follow by these rules:
//
//   - Each call that the claim speaks of is taken for what it means once, and so is each known
//     fact that is a call. The calls that this leads to stay as they are, but for one of a nameless
//     function, which only puts values into its text.
//   - What is known to be equal may take each other's place, also within calls and values. Values
//     are equal if they are made in the same way from equal parts.
//   - Of an alternative, be it a condition, a case or an or, what is left when all others are ruled
//     out is known. None is tried but for what the claim itself is put together from: each part of
//     an and is shown apart, two truths are equal if each leads to the other, and where a side of
//     the claim is an if or a match, each of its cases is shown apart.
//   - Linear arithmetic, with a < b for whole numbers as a + 1 <= b.
//   - Lists are equal if they are joined from the same pieces, as far as the order of the places
//     where they are cut is known.
//   - What is known of all is known of the terms that are there from the beginning.
//   - What has no variables is computed.
//
// names has calls that the claim does not speak of by themselves, as it has their meaning in their
// place. They count as if it did.
//
// It ends for each claim that is known, and may still take too long for one with hundreds of facts.
// So it gives up after writtenMost, and leaves the claim to the search.
func Written(env *kernel.Env, sq kernel.Sequent, names ...*kernel.Term) *kernel.Step {
	step, _ := WrittenOrNot(nil, env, sq, names...)
	return step
}

// WrittenOrNot is Written with what is kept from other claims, and says whether it gave up.
func WrittenOrNot(m *Memory, env *kernel.Env, sq kernel.Sequent, names ...*kernel.Term) (step *kernel.Step, gaveUp bool) {
	s := prepared(m.at(env), env, sq, names)
	s.most = writtenMost
	if step = s.goes(); step != nil {
		return step, false
	}
	if s.putsTogether(sq.Goal) {
		step = writtenAgain(m.at(env), env, sq, names, closeEarly)
	}
	return step, step == nil && s.worked() >= writtenMost
}

// WrittenOfClaim is what WrittenOrNot does with only what is known of the values of the claim, see
// writtenAgain. It is there for a claim that nothing else has shown.
func WrittenOfClaim(m *Memory, env *kernel.Env, sq kernel.Sequent, names ...*kernel.Term) *kernel.Step {
	return writtenAgain(m.at(env), env, sq, names, closeMost)
}

// writtenMost is how many steps Written may take for a claim, counted as a search counts them, so it
// is the same on every machine. That is some hundredths of a second for most claims, and half a second
// where hundreds of facts are known. Of 100 claims of the library that it shows, 99 take less.
const writtenMost = 15000

// nearFirst is how many facts Written looks at first where there are many.
const nearFirst = 10

// inParts gives the facts in the order in which Written looks at them. Where there are many,
// most proofs need the few that are nearest, and all others take time. What follows from some
// follows from all, so it is no matter which come first, and what these have led to is still known
// when the next ones come.
func (n *said) inParts(as []*kernel.Term) (parts [][]int) {
	all := make([]int, len(as))
	for i := range all {
		all[i] = i
	}
	if len(as) <= mostNear { // to find out which are near takes longer than to look at all
		return [][]int{all}
	}
	near := n.nearest(as, nil, mostNear)
	first := slices.Clone(near[:min(nearFirst, len(near))])
	rest := slices.DeleteFunc(all, func(i int) bool { return slices.Contains(near, i) })
	for _, part := range [][]int{first, near[len(first):], rest} {
		if len(part) > 0 {
			slices.Sort(part) // so the claim comes after the facts that are near it
			parts = append(parts, part)
		}
	}
	return parts
}

// prepared gives a search that knows what a claim is about, and none of its facts yet.
func prepared(said *said, env *kernel.Env, sq kernel.Sequent, names []*kernel.Term) *search {
	as := sq.Assumptions()
	s := newSearch(env, newNotes(said), try{mode: folded, limit: 1, effort: boundless})
	s.written = true
	s.arith.exact = true
	s.goal, s.asked = map[int]bool{}, map[int]bool{sq.Goal.Key(): true}
	s.leadsTo(sq.Goal)
	for _, t := range names {
		s.leadsTo(t)
	}
	s.native = map[int]bool{}
	for _, t := range names {
		s.speaks(t)
	}
	s.claimed, s.truths, s.joinedHere = map[int]bool{}, map[int]int{}, map[int]bool{}
	s.claims(sq.Goal)
	s.sums(sq.Goal)
	s.measured = map[int]bool{}
	s.measures(sq.Goal)
	s.next, s.givens = len(as), len(as)
	s.facts, s.later, s.calls = as, said.inParts(as), names
	return s
}

// learns takes the next part of the facts.
func (s *search) learns() *result {
	part := s.later[0]
	was := s.later
	s.later = s.later[1:]
	s.undo = append(s.undo, func() { s.later = was })
	for _, i := range part {
		if i < s.givens-1 {
			s.saysItself(s.facts[i])
		}
		s.speaks(s.facts[i])
	}
	for _, i := range part {
		if end := s.add(i, s.facts[i], 0); end != nil {
			return end
		}
	}
	if s.hasty { // what is known now may give simpler forms
		s.hasty = false
		s.undo = append(s.undo, func() { s.hasty = true })
	}
	return nil
}

func (s *search) goes() *kernel.Step {
	end := s.learns()
	for _, t := range s.calls {
		if end == nil {
			end = s.collect(t, 0)
		}
	}
	if end == nil {
		end = s.decide()
	}
	if end == nil {
		return nil
	}
	return s.wrap(0, end).step
}

// worked is how many steps it took so far, as a search counts them.
func (s *search) worked() int { return boundless - s.budget + s.looks/7 + s.arith.work/160 }

func (s *search) tooLong() bool { return s.written && s.worked() >= s.most }

// speaks notes the terms that a fact speaks of.
func (s *search) speaks(f *kernel.Term) {
	if !s.written {
		return
	}
	has(f, func(t *kernel.Term) bool {
		if key := t.Key(); s.joinedHere[key] { // it is there by itself now
			delete(s.joinedHere, key)
			s.undo = append(s.undo, func() { s.joinedHere[key] = true })
		}
		if key := t.Key(); t.Sort != kernel.Bool && t.Closed() && !s.native[key] {
			s.native[key] = true
			was := s.numbers
			if t.Sort == kernel.Int {
				s.numbers = append(was[:len(was):len(was)], known{t: t})
			}
			s.undo = append(s.undo, func() { delete(s.native, key); s.numbers = was })
		}
		return false
	})
}

// boundless is more than any claim takes.
const boundless = 1 << 40

// writtenEffort is what it may take to show that two lists with the same pieces are equal.
const writtenEffort = 1 << 20

// saysItself has the calls taken apart that a fact is, or that it is put together from.
func (s *search) saysItself(f *kernel.Term) {
	switch f.Op {
	case kernel.OpApp:
		if key := f.Key(); !s.goal[key] && (!s.sayAlike || s.saysAlike(f)) {
			s.goal[key] = true
			s.undo = append(s.undo, func() { delete(s.goal, key) })
		}
	case kernel.OpAnd, kernel.OpOr, kernel.OpNot:
		for _, a := range f.Args {
			s.saysItself(a)
		}
	}
}

// puts says that a call only puts values into the text of a function that is known, or into the
// comparison of two numbers that a def is, as int.before(a, b) is a < b.
func (s *search) puts(t *kernel.Term) bool {
	if !s.written {
		return false
	}
	d := s.env.Defs[t.Name]
	return d.Nameless && t.Args[0].Op == kernel.OpCon && !s.circular(t.Name) || s.compares(t.Name)
}

// compares says that a def is no more than the order of two numbers that it is given.
func (s *search) compares(name string) (is bool) {
	is, known := s.orders[name]
	if known {
		return is
	}
	if s.orders == nil {
		s.orders = map[string]bool{}
	}
	defer func() { s.orders[name] = is }()
	f := s.env.Defs[name].Body
	if f.Op == kernel.OpNot {
		f = f.Args[0]
	}
	if f.Op != kernel.OpLe {
		return false
	}
	ps := kernel.Sub(f.Args[0], f.Args[1]).Poly().Parts
	return len(ps) == 2 && ps[0].Atom.Op == kernel.OpVar && ps[1].Atom.Op == kernel.OpVar
}

// decide goes on until nothing new follows.
func (s *search) decide() *result {
	mark := len(s.steps)
	for {
		if s.tooLong() && !s.goesOn() {
			return nil
		}
		s.arith.left = s.arith.work + max(s.most-s.worked(), 0)*160
		if why := s.arith.check(); why != nil {
			return s.wrap(mark, linearLeaf(why))
		}
		if id := s.leftOver(); id >= 0 {
			return s.wrapOrNil(mark, s.split(id))
		}
		added, end := s.lemmaRound()
		if end == nil && !added {
			added, end = s.byTag()
		}
		if end == nil && !added {
			added, end = s.samePlaces()
		}
		if s.close && end == nil && !added {
			if id := s.leftByCase(); id >= 0 {
				return s.wrapOrNil(mark, s.split(id))
			}
			added, end = s.further()
		}
		if end == nil && !added {
			added, end = s.agreeByRule()
		}
		if end != nil {
			return s.wrap(mark, end)
		}
		if added {
			continue
		}
		if r := s.byCases(); r != nil {
			return s.wrap(mark, r)
		}
		if s.goesOn() {
			continue
		}
		if s.tooLong() || s.inCase {
			return nil
		}
		if len(s.later) == 0 {
			if id := s.leftByCase(); id >= 0 {
				return s.wrapOrNil(mark, s.split(id))
			}
			return nil
		}
		if end := s.learns(); end != nil {
			return s.wrap(mark, end)
		}
	}
}

// casesEarly is how many steps the cases of a claim may take while there are facts that nobody has
// looked at. These may settle which case it is, or what each of them lacks, and to go through all
// cases without them would leave too little for the time when they are known.
const casesEarly = 1000

// placesMost is how many steps the cases of where an element stands may take, from the first one on.
// Nearly all claims that are shown by such cases take less, and one that is not shown could take all
// that there is.
const placesMost = 3200

// byCases shows each case of the claim apart, where nothing new follows, or gives nil, and then all is
// as it was. No case takes in more facts, since each would do so again: they are for the claim as a
// whole.
func (s *search) byCases() *result {
	if !s.inCase && len(s.later) > 0 {
		most := s.most
		early := casesEarly
		if s.byPlace {
			early *= 4
		}
		s.most = min(most, s.worked()+early)
		defer func() { s.most = most }()
	}
	was := s.inCase
	s.inCase = true
	defer func() { s.inCase = was }()
	if id := s.ofClaim(); id >= 0 {
		return s.split(id)
	}
	return s.aside(func() *result {
		step := s.nextPlace()
		if step == nil {
			if added, end := s.atLast(); end != nil {
				return end
			} else if added {
				return s.decide()
			}
			if added, end := s.inPieces(); end != nil {
				return end
			} else if added {
				return s.decide()
			}
			step = s.nextPiece()
		}
		if step == nil {
			if id := s.eitherAny(); id >= 0 {
				return s.split(id)
			}
			if id := s.oneOfFew(); id >= 0 {
				return s.split(id)
			}
			if s.stuck != nil && len(s.later) == 0 {
				s.stuck()
			}
			return nil
		}
		if s.placing && !s.placedOnce {
			most := s.most
			s.most, s.placedOnce = min(most, s.worked()+placesMost), true
			defer func() { s.most, s.placedOnce = most, false }()
		}
		if r := s.take(step, 0); r != nil {
			return r
		}
		return s.split(s.ors[len(s.ors)-1])
	})
}

// ranged is a number that stands for any of which all says something.
type ranged struct{ any, all *kernel.Term }

// few is how many numbers all may speak of for it to be taken for what it says of each.
const few = 16

// between gives the numbers that all speaks of, from the first to before the last, if they are
// known and few.
func (s *search) between(all *kernel.Term) (int64, int64) {
	i, says := all.Args[0], all.Args[1]
	if i.Sort != kernel.Int {
		return 0, 0
	}
	var from, to *big.Int
	for _, a := range s.either(says) {
		var p *kernel.Poly // which is not below 0 where a holds
		switch {
		case a.Op == kernel.OpLe:
			p = kernel.Sub(a.Args[1], a.Args[0]).Poly()
		case a.Op == kernel.OpNot && a.Args[0].Op == kernel.OpLe:
			p = kernel.Sub(kernel.Sub(a.Args[0].Args[0], a.Args[0].Args[1]), kernel.Num(1)).Poly()
		default:
			continue
		}
		rest, by := kernel.BigNum(p.Const), int64(0)
		for _, x := range p.Parts {
			if x.Atom.Key() == i.Key() && x.By.IsInt64() {
				by = x.By.Int64()
			} else {
				rest = kernel.Add(rest, kernel.Mul(kernel.BigNum(x.By), x.Atom))
			}
		}
		if by != 1 && by != -1 {
			continue
		}
		n := s.amount(rest)
		if n == nil {
			continue
		}
		if by < 0 { // it holds up to n
			if first := new(big.Int).Add(n.Num, big.NewInt(1)); from == nil || first.Cmp(from) > 0 {
				from = first
			}
		} else if last := new(big.Int).Neg(n.Num); to == nil || last.Cmp(to) < 0 {
			to = last
		}
	}
	if from == nil || to == nil || !from.IsInt64() || !to.IsInt64() || new(big.Int).Sub(to, from).Cmp(big.NewInt(few)) > 0 {
		return 0, 0
	}
	return from.Int64(), to.Int64()
}

// either gives the truths of which f says that one holds.
func (s *search) either(f *kernel.Term) (out []*kernel.Term) {
	switch {
	case f.Op == kernel.OpOr:
		for _, a := range f.Args {
			out = append(out, s.either(a)...)
		}
	case f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpAnd:
		for _, a := range f.Args[0].Args {
			out = append(out, s.either(s.not(a))...)
		}
	default:
		out = []*kernel.Term{f}
	}
	return out
}

// each gives the numbers that all speaks of, if it is known which they are.
func (s *search) each(all *kernel.Term, _ []known) (out []known) {
	from, to := s.between(all)
	for n := from; n < to; n++ {
		out = append(out, known{kernel.Num(n), 0})
	}
	return out
}

// named gives the numbers that something speaks of for a claim about all numbers that only
// compares these, as in all(x < d for d in range(n)): no call and no list tells which are meant.
// Hundreds may be known, so it takes one of those that are equal, and only where what is said of it
// leaves one case at most.
func (s *search) named(all *kernel.Term, _ []known) (out []known) {
	i, says := all.Args[0], all.Args[1]
	if i.Sort != kernel.Int || has(says, func(t *kernel.Term) bool {
		return (t.Op == kernel.OpAt || t.Op == kernel.OpApp || t.Op == kernel.OpSlice) && t.Free()[i.Name]
	}) {
		return nil
	}
	seen := map[int]bool{}
	for _, k := range s.numbers {
		if s.tooLong() {
			return nil
		}
		if same := s.eq.find(k.t); !seen[same] {
			seen[same] = true
			if s.oneOpen(s.either(says.Subst(map[string]*kernel.Term{i.Name: k.t}))) {
				out = append(out, k)
			}
		}
	}
	return out
}

// oneOpen says that all of some truths but one at most are ruled out, and none is known.
func (s *search) oneOpen(cases []*kernel.Term) bool {
	if slices.ContainsFunc(cases, func(c *kernel.Term) bool {
		_, is := s.byKey[c.Key()]
		return is || c.Op == kernel.OpTrue
	}) {
		return false
	}
	open := 0
	for _, c := range cases {
		if !s.refuted(c) {
			if open++; open == 2 {
				return false
			}
		}
	}
	return true
}

// nextPlace takes the next number for which the claim has to be shown apart, where it is about
// each of a few, or about each place of a list of which some elements are replaced.
func (s *search) nextPlace() *kernel.Step {
	for _, r := range s.ranges {
		for _, at := range changedAt(r.all) {
			is := kernel.Eq(r.any, at)
			if !s.refuted(is) && !s.refuted(s.not(is)) && s.eq.find(r.any) != s.eq.find(at) && s.once(fmt.Sprintf("changed:%d", is.Key())) {
				return &kernel.Step{Rule: kernel.IteCases, Terms: []*kernel.Term{kernel.Ite(is, kernel.Num(1), kernel.Num(0))}}
			}
		}
		from, to := s.between(r.all)
		for n := from; n < to-1; n++ {
			at := kernel.Num(n)
			if s.refuted(kernel.Le(r.any, at)) || s.refuted(kernel.Lt(at, r.any)) || !s.once(fmt.Sprintf("place:%d:%d", r.any.Key(), n)) {
				continue
			}
			return &kernel.Step{Rule: kernel.Decide, Terms: []*kernel.Term{r.any, at}}
		}
	}
	return s.nextOfFew()
}

// leftOver finds an alternative of which all cases but one are ruled out, or all.
func (s *search) leftOver() int {
	// The new ones come first. So a case that is ruled out ends with what rules it out, and does
	// not go through all else that follows, which for cases within cases would never end. Those
	// that were asked for are the last to be asked again.
	was := s.waiting
	row := make([]int, 0, len(s.ors))
	for i := len(s.ors) - 1; i >= was.of; i-- {
		row = append(row, s.ors[i])
	}
	row = append(row, was.row...)
	for i, id := range row {
		if s.tooLong() {
			return -1
		}
		if s.isLeftOver(id) {
			s.waiting = waiting{append(row[i+1:], row[:i]...), len(s.ors)}
			s.undo = append(s.undo, func() { s.waiting = was })
			return id
		}
	}
	return -1
}

// waiting has the alternatives in the order in which leftOver asks for them, but for those that
// came after the first of so many.
type waiting struct {
	row []int
	of  int
}

func (s *search) isLeftOver(id int) bool {
	if s.closed[id] {
		return false
	}
	return s.oneOpen(s.cases(s.scope[id]))
}

// claims notes what a part of the claim is put together from.
func (s *search) claims(t *kernel.Term) {
	key := t.Key()
	if s.claimed[key] {
		return
	}
	s.claimed[key] = true
	s.undo = append(s.undo, func() { delete(s.claimed, key) })
	switch t.Op {
	case kernel.OpAnd, kernel.OpOr, kernel.OpNot, kernel.OpEq:
		for _, a := range t.Args {
			s.claims(a)
		}
	case kernel.OpIte:
		s.claims(t.Args[1])
		s.claims(t.Args[2])
	case kernel.OpAdd, kernel.OpConcat:
		s.claimsIfs(t, map[int]bool{})
	}
}

// claimsWithin takes what a claim about all says of all or of some in turn for a part of the claim, as
// all(any(x == y for y in ys) for x in xs) does. What else it is put together from is not shown case
// by case: of ten conditions on each element, a few are what is left to show.
func (s *search) claimsWithin(t *kernel.Term, been map[int]bool) {
	if been[t.Key()] {
		return
	}
	been[t.Key()] = true
	switch t.Op {
	case kernel.OpForall:
		s.claims(t)
	case kernel.OpAnd, kernel.OpOr, kernel.OpNot:
		for _, a := range t.Args {
			s.claimsWithin(a, been)
		}
	}
}

// meaning gives what a call is, from the fact that says so.
func meaning(call, f *kernel.Term) *kernel.Term {
	if a, b, both := bothOrNone(f); both {
		if a.Key() == call.Key() {
			return b
		}
		return a
	}
	if f.Op == kernel.OpEq && f.Args[0].Key() == call.Key() {
		return f.Args[1]
	}
	return f
}

// isClaimed says that a value is known to be that of a part of the claim.
func (s *search) isClaimed(t *kernel.Term) bool {
	return slices.ContainsFunc(s.eq.group(s.eq.rootOf(t)), func(m *kernel.Term) bool { return s.claimed[m.Key()] })
}

// ofClaim finds an alternative that the claim itself has.
func (s *search) ofClaim() int {
	for _, id := range s.ors {
		if s.closed[id] {
			continue
		}
		f := s.scope[id]
		if f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpAnd && s.claimed[f.Args[0].Key()] ||
			twoValues(f) && s.isClaimed(f.Args[0].Args[1].Args[0]) {
			if !slices.ContainsFunc(s.cases(f), func(c *kernel.Term) bool {
				_, is := s.byKey[c.Key()]
				return is || c.Op == kernel.OpTrue
			}) {
				return id
			}
		}
	}
	return -1
}

// joinTruths learns that two truths are the same. If a fact says that two of one group differ,
// it is taken for a part of the claim, so that both ways in which they might are looked at.
func (s *search) joinTruths(f *kernel.Term) {
	if f.Op == kernel.OpNot {
		if _, _, denies := bothOrNone(f.Args[0]); !denies {
			return
		}
		if s.sameTruths(f) {
			s.claims(f)
			return
		}
		was := s.denied
		s.denied = append(was[:len(was):len(was)], f)
		s.undo = append(s.undo, func() { s.denied = was })
		return
	}
	a, b, same := bothOrNone(f)
	if !same {
		return
	}
	if x, y := s.truth(a), s.truth(b); x != y {
		s.truths[x] = y
		s.undo = append(s.undo, func() { delete(s.truths, x) })
		for _, d := range s.denied {
			if a, b, _ := bothOrNone(d.Args[0]); s.truth(a) == s.truth(b) {
				s.claims(d)
			}
		}
	}
}

func (s *search) truth(t *kernel.Term) int {
	k := t.Key()
	for next, more := s.truths[k]; more; next, more = s.truths[k] {
		k = next
	}
	return k
}

// sameTruths says that f denies that two truths are the same which are known to be.
func (s *search) sameTruths(f *kernel.Term) bool {
	if f.Op != kernel.OpNot {
		return false
	}
	a, b, both := bothOrNone(f.Args[0])
	return both && (s.truth(a) == s.truth(b) || s.refuted(a) && s.refuted(b) || s.refuted(s.not(a)) && s.refuted(s.not(b)))
}

// differs says that two values are known not to be equal, by whatever names. Arithmetic does not
// take in that numbers differ.
func (s *search) differs(a, b *kernel.Term) bool {
	x, y := s.eq.find(a), s.eq.find(b)
	if len(s.eq.foes[y]) < len(s.eq.foes[x]) {
		x, y = y, x
	}
	return slices.ContainsFunc(s.eq.foes[x], func(id int) bool {
		e := s.scope[id].Args[0]
		p, q := s.eq.find(e.Args[0]), s.eq.find(e.Args[1])
		return p == x && q == y || p == y && q == x
	})
}

// leftByCase is leftOver, where the case that a value is known to be of rules out others. That is
// asked for last, as what it leads to can take longer than any other way.
func (s *search) leftByCase() (id int) {
	s.tagged = true
	defer func() { s.tagged = false }()
	s.freely(func() bool { id = s.leftOver(); return id >= 0 })
	return id
}

// freely looks for what the rules show only in some claims. If it finds nothing, it leaves the
// others what they may take, so that no claim lacks the steps for it.
func (s *search) freely(look func() bool) {
	looks, work := s.looks, s.arith.work
	if !look() {
		s.looks, s.arith.work = looks, work
	}
}

// otherCase says that a value is made as one case of its type and another one is known to be of a
// different case, be it made as that or only said to be.
func (s *search) otherCase(made, x *kernel.Term) bool {
	if made.Op != kernel.OpCon {
		return false
	}
	if slices.ContainsFunc(s.eq.group(s.eq.rootOf(x)), func(m *kernel.Term) bool { return m.Op == kernel.OpCon && m.Variant != made.Variant }) {
		return true
	}
	is := kernel.Num(int64(made.Variant))
	return slices.ContainsFunc(s.eq.users[s.eq.find(x)], func(u known) bool {
		if u.t.Op != kernel.OpTag {
			return false
		}
		root := s.eq.rootOf(u.t)
		return root.Op == kernel.OpNum && root.Key() != is.Key() || s.differs(u.t, is)
	})
}
