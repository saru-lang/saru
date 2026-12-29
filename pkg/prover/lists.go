package prover

import (
	"fmt"
	"slices"
	"strconv"

	"github.com/saru-lang/saru/pkg/kernel"
)

func joins(t *kernel.Term) bool {
	return t.Op == kernel.OpEmpty || t.Op == kernel.OpPush || t.Op == kernel.OpConcat
}

// joined finds a term equal to t that says how t is put together. That "a" is
// [] + "a" says nothing of it.
func (s *search) joined(t *kernel.Term) *kernel.Term {
	says := func(m *kernel.Term) bool { return joins(m) && (m.Op == kernel.OpEmpty || !s.whole(m)) }
	if says(t) {
		return t
	}
	for _, m := range s.eq.group(s.eq.rootOf(t)) {
		if says(m) {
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

// tooMany is how many pieces a list may have for them to be compared. One that is joined from the
// same list again and again has more than there is memory for.
const tooMany = 1 << 16

// hasPieces counts what pieces lists, up to one more than tooMany. been has the lists that are
// counted, and those that are taken apart as one piece.
func (s *search) hasPieces(t *kernel.Term, been map[int]int) (n int) {
	k := s.eq.find(t)
	if n = been[k]; n > 0 {
		return n
	}
	been[k] = 1
	n = 1
	if m := s.joined(t); m != nil {
		switch m.Op {
		case kernel.OpPush:
			n += s.hasPieces(m.Args[0], been)
		case kernel.OpConcat:
			n = s.hasPieces(m.Args[0], been) + s.hasPieces(m.Args[1], been)
		}
	}
	been[k] = min(n, tooMany+1)
	return been[k]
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
	if a.Sort.Elem() == "" || s.hasPieces(a, map[int]int{}) > tooMany || s.hasPieces(b, map[int]int{}) > tooMany || !slices.Equal(s.pieces(a, map[int]bool{}), s.pieces(b, map[int]bool{})) {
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
	if !s.written && !s.deep(k.gen) && !s.whole(t) {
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

// mostJoined is how deep ownParts looks into a list.
const mostJoined = 4

// ownParts says that a list is joined from slices of itself, as xs is where
// xs == [xs[0]] + xs[1:]. A read of it leads to one of the slice and that to one of
// the list, at the same place under a longer name, and so on for ever.
func (s *search) ownParts(list *kernel.Term) bool {
	if list.Op != kernel.OpPush && list.Op != kernel.OpConcat {
		return false
	}
	var seen []int // few, so that a map would cost more
	own, level := s.eq.find(list), []*kernel.Term{list}
	for range mostJoined {
		var next []*kernel.Term
		for _, t := range level {
			if t.Op != kernel.OpPush && t.Op != kernel.OpConcat {
				continue
			}
			for _, a := range t.Args {
				root := s.eq.rootOf(a)
				if a.Sort != t.Sort || slices.Contains(seen, root.Key()) { // the element that is pushed, or a part again
					continue
				}
				seen = append(seen, root.Key())
				for _, m := range s.eq.group(root) {
					if m.Op == kernel.OpSlice && s.eq.find(m.Args[0]) == own {
						return true
					}
					next = append(next, m)
				}
			}
		}
		level = next
	}
	return false
}

// known writes a sum with the numbers that its parts are known to be, which tells
// that two names are for one place.
func (s *search) known(t *kernel.Term) *kernel.Term {
	p := t.Poly()
	parts, changed := make([]*kernel.Term, 0, len(p.Parts)+1), false
	for _, x := range p.Parts {
		n := x.Atom
		for _, m := range s.eq.group(s.eq.rootOf(n)) {
			if m.Op == kernel.OpNum || m.Op == kernel.OpAdd {
				if is := s.amount(m); is != nil {
					n, changed = is, true
					break
				}
			}
		}
		parts = append(parts, kernel.Mul(kernel.BigNum(x.By), n))
	}
	if !changed {
		return t
	}
	return kernel.Add(append(parts, kernel.BigNum(p.Const))...)
}

// read notes that t reads the list l at a place.
func (s *search) read(l *kernel.Term, at int, t *kernel.Term) {
	k := [2]int{l.Key(), at}
	s.reads[k] = t
	s.undo = append(s.undo, func() { delete(s.reads, k) })
}

// sameRead says that two reads of equal lists at one place, for which they have other
// names, give the same.
func (s *search) sameRead(a, b *kernel.Term, gen int, try maker) *result {
	if s.eq.find(a) == s.eq.find(b) || a.Sort == kernel.Bool {
		return nil
	}
	name := fmt.Sprintf("eq:%d:%d", a.Key(), b.Key())
	if s.lemmas[name] {
		return nil
	}
	id, r := s.link(a.Args[0], b.Args[0], gen)
	if r != nil {
		return r
	}
	return try(name, gen, &kernel.Step{Rule: kernel.Congruence, Hyps: []int{id, -1}, Terms: []*kernel.Term{a, b}})
}

// mostParts is how many parts of a list within looks at.
const mostParts = 12

// part is a list whose elements are those of another: its element i is at i + from
// there. It is a part of m, or m is a part of it, and up is where m belongs to.
type part struct {
	t, from, m *kernel.Term
	up         *part
}

// inParts says what is known of all elements of a list for those that are known as
// elements of its parts. It leads away from other proofs, so it is for a branch that
// has nothing else left to do, and once is enough there.
func (s *search) inParts() (added bool, end *result) {
	if !s.once("parts") {
		return false, nil
	}
	terms := s.terms[:len(s.terms):len(s.terms)]
	give := func(gen int, step *kernel.Step, a, b int) *result {
		if !s.once(fmt.Sprintf("%d:%d:%d", step.Rule, a, b)) {
			return nil
		}
		added = true
		return s.take(step, gen)
	}
	for _, id := range s.alls[:len(s.alls):len(s.alls)] {
		f := s.scope[id]
		bound := f.Args[0].Name
		for _, p := range readsOf(f.Args[1], bound, nil) {
			s.within(p.Args[0], terms, func(at *kernel.Term, gen int, way []*kernel.Term) {
				w := s.solve(p.Args[1], at, bound)
				if w == nil || end != nil || s.deep(gen) || s.lemmas[fmt.Sprintf("all:%d:%d", f.Key(), w.Key())] {
					return
				}
				end = give(gen+1, &kernel.Step{Rule: kernel.Inst, Hyps: []int{id}, Terms: []*kernel.Term{w}}, f.Key(), w.Key())
				for _, r := range way {
					if end == nil {
						end = give(gen, &kernel.Step{Rule: kernel.ListRead, Terms: []*kernel.Term{r}}, r.Key(), 0)
					}
				}
			})
			if end != nil {
				return true, end
			}
		}
	}
	return added, nil
}

// inEqualSlices reads a slice that is known to be another list where an element in play
// of the list that it is cut from is: a[k] is a[:n][k], and that is b[:n][k] where the two
// slices are equal. It names no element that is not in play yet.
func (s *search) inEqualSlices() (added bool, end *result) {
	if !s.ofLists || !s.once(fmt.Sprintf("slices:%d", len(s.terms))) {
		return false, nil
	}
	var cuts, reads []known
	for _, k := range s.terms {
		switch {
		case k.t.Op == kernel.OpAt && k.gen <= 1 && !s.deep(k.gen):
			reads = append(reads, k)
		case k.t.Op == kernel.OpSlice && k.gen == 0:
			cuts = append(cuts, k)
		}
	}
	s.looks += len(cuts) * len(reads)
	if len(reads) == 0 {
		return false, nil
	}
	for _, cut := range cuts {
		m := cut.t
		if s.whole(m) || !s.elsewhere(m) {
			continue
		}
		for _, k := range reads {
			t := kernel.At(m, simplify(kernel.Sub(k.t.Args[1], m.Args[1])))
			if s.eq.find(k.t.Args[0]) != s.eq.find(m.Args[0]) || s.termSeen[t.Key()] || !s.once("slice"+strconv.Itoa(t.Key())) {
				continue
			}
			added = true
			if end := s.take(&kernel.Step{Rule: kernel.ListRead, Terms: []*kernel.Term{t}}, k.gen+1); end != nil {
				return true, end
			}
		}
	}
	return added, nil
}

// elsewhere says whether a slice is known to be one of another list.
func (s *search) elsewhere(m *kernel.Term) bool {
	return slices.ContainsFunc(s.eq.group(s.eq.rootOf(m)), func(o *kernel.Term) bool {
		return o.Op == kernel.OpSlice && s.eq.find(o.Args[0]) != s.eq.find(m.Args[0])
	})
}

// readsOf adds to out the reads in t of a list at a place that bound tells.
func readsOf(t *kernel.Term, bound string, out []*kernel.Term) []*kernel.Term {
	if !t.Free()[bound] {
		return out
	}
	if t.Op == kernel.OpAt && t.Args[0].Closed() && !slices.ContainsFunc(out, func(o *kernel.Term) bool { return o.Key() == t.Key() }) {
		out = append(out, t)
	}
	for _, a := range t.Args {
		out = readsOf(a, bound, out)
	}
	return out
}

// within names the places in a list of the elements in play that are known by
// other names: those of the lists that it is joined from, however deep, those of
// the slices of it that are joined from others, and those of the list that it is a
// slice of. It looks
// at each list once, so it ends however the lists are put together. The reads say
// for each list on the way that it has the element.
func (s *search) within(list *kernel.Term, terms []known, see func(at *kernel.Term, gen int, reads []*kernel.Term)) {
	seen := map[int]*part{}
	var parts []*part
	also := func(up *part, t, by, m *kernel.Term) {
		if k := s.eq.find(t); seen[k] == nil && len(parts) < mostParts {
			p := &part{t: t, from: kernel.Num(0), m: m, up: up}
			if up != nil {
				p.from = simplify(kernel.Add(up.from, by))
			}
			seen[k], parts = p, append(parts, p)
		}
	}
	also(nil, list, nil, nil)
	var last []*part
	joined := false
	for i := 0; i < len(parts); i++ {
		p := parts[i]
		for _, m := range s.eq.group(s.eq.rootOf(p.t)) {
			switch m.Op {
			case kernel.OpPush:
				if p.m != nil && p.m.Op == kernel.OpPush {
					continue // of elements written one after the other, the last one will do
				}
				last = append(last, &part{t: m, from: simplify(kernel.Add(p.from, kernel.Len(m.Args[0]))), up: p})
				also(p, m.Args[0], kernel.Num(0), m)
			case kernel.OpConcat:
				joined = true
				also(p, m.Args[0], kernel.Num(0), m)
				also(p, m.Args[1], kernel.Len(m.Args[0]), m)
			case kernel.OpSlice:
				also(p, m.Args[0], kernel.Mul(kernel.Num(-1), m.Args[1]), m)
			}
		}
		s.looks += len(terms)
		for _, k := range terms {
			if k.t.Op == kernel.OpSlice && s.eq.find(k.t.Args[0]) == s.eq.find(p.t) && s.joined(k.t) != nil {
				also(p, k.t, k.t.Args[1], k.t)
			}
		}
	}
	for _, p := range last {
		see(p.from, 0, s.way(p.up, p.from, p.t))
	}
	if !joined && len(last) == 0 {
		return // what is known of a slice is known of the list as well
	}
	s.looks += len(terms)
	for _, k := range terms {
		if k.t.Op != kernel.OpAt {
			continue
		}
		if p := seen[s.eq.find(k.t.Args[0])]; p != nil && p.up != nil {
			at := simplify(kernel.Add(p.from, k.t.Args[1]))
			see(at, k.gen, s.way(p, at, nil))
		}
	}
}

// way lists the reads of the lists between p and the list that it is a part of, all
// of the element that is at a place there.
func (s *search) way(p *part, at, first *kernel.Term) (reads []*kernel.Term) {
	if first != nil {
		reads = append(reads, kernel.At(first, simplify(kernel.Sub(at, p.from))))
	}
	for ; p.up != nil; p = p.up {
		in := p.up
		if p.m == p.t {
			in = p // a slice of the list above it, which is read itself
		}
		reads = append(reads, kernel.At(p.m, simplify(kernel.Sub(at, in.from))))
	}
	return reads
}
