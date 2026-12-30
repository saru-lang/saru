package prover

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// readThrough says of an element that is read which one that is of a list that the one read is
// put together from. It is for Written, so it has no limit and yet comes to an end:
//
//   - It goes on only where it is known in which part the place is, and that it is within the
//     list. Whoever writes a proof says so where it is not, as a case of its own.
//   - One list is read at one place once. Two places are the same if arithmetic says so, however
//     they are written, and lists are the same if they are known to be equal.
//
// A list can be made of its own parts, as xs is of [xs[0]] + xs[1:]. To go round then leads to the
// same place, which was read, or to another one within the list. There are as many of these as are
// known to be there, which is no end of them only where what is known contradicts itself.
//
// An element is also one of the lists that this one is a part of, or that is a part of it. That
// says more only where such a list is known to be put together in another way too, so it goes there
// only then.
//
// What it finds depends on what is known and neither on names nor on the order, since it asks for
// all lists that are equal to the one that is read, and more knowledge only adds to what is known
// of a place.
func (s *search) readThrough(k known, try maker) *result {
	t := k.t
	root := s.eq.rootOf(t.Args[0])
	i := t.Args[1]
	for _, o := range s.placesRead[root.Key()] {
		if o.Key() == t.Key() {
			break // those after it wait for this one
		}
		if s.agreeOn(o.Args[1], i) {
			return nil // congruence says that the two are equal
		}
	}
	if s.first(readOnce, t.Key(), 0) {
		s.noteRead(root.Key(), t)
	}
	if !s.atMost(kernel.Num(0), i) {
		return nil
	}
	reads := []*kernel.Term{}
	for _, l := range s.eq.group(root) {
		if s.isInOnePart(l, i) {
			reads = append(reads, kernel.At(l, i))
		}
	}
	for _, m := range s.partOfOthers(root) {
		for _, at := range s.placesIn(m, root, i) {
			reads = append(reads, kernel.At(m, at))
		}
	}
	for _, at := range reads {
		if r := try(fmt.Sprintf("through:%d", at.Key()), k.gen, &kernel.Step{Rule: kernel.ListRead, Terms: []*kernel.Term{at}}); r != nil {
			return r
		}
	}
	return nil
}

// partOfOthers gives the lists that are made of a list and are known to be made in another way.
func (s *search) partOfOthers(list *kernel.Term) (out []*kernel.Term) {
	made := func(m *kernel.Term) bool {
		switch m.Op {
		case kernel.OpPush, kernel.OpConcat, kernel.OpSlice, kernel.OpSet:
			return true
		}
		return false
	}
	for _, u := range s.eq.users[list.Key()] {
		if made(u.t) && slices.ContainsFunc(s.eq.group(s.eq.rootOf(u.t)), func(m *kernel.Term) bool { return m.Key() != u.t.Key() && made(m) }) {
			out = append(out, u.t)
		}
	}
	return out
}

// placesIn gives the places in m of the element i of a list that m is made of, as far as it is
// known that m has it.
func (s *search) placesIn(m, list, i *kernel.Term) (out []*kernel.Term) {
	k := s.eq.find(list)
	is := func(l *kernel.Term) bool { return s.eq.find(l) == k }
	see := func(at *kernel.Term) {
		if s.atMost(kernel.Num(0), at) && s.isInOnePart(m, at) {
			out = append(out, at)
		}
	}
	if m.Op == kernel.OpSlice {
		see(simplify(kernel.Sub(i, m.Args[1])))
		return out
	}
	if !s.atMost(kernel.Add(i, kernel.Num(1)), lengthOf(list)) {
		return nil
	}
	if is(m.Args[0]) {
		see(i)
	}
	if m.Op == kernel.OpConcat && is(m.Args[1]) {
		see(simplify(kernel.Add(lengthOf(m.Args[0]), i)))
	}
	return out
}

const readOnce = -5

func (s *search) noteRead(list int, t *kernel.Term) {
	was := s.placesRead[list]
	s.placesRead[list] = append(was[:len(was):len(was)], t)
	s.undo = append(s.undo, func() { s.placesRead[list] = was })
}

// isInOnePart says that it is known which part of a list has the place i, which is not below 0.
func (s *search) isInOnePart(l, i *kernel.Term) bool {
	below := func(n *kernel.Term) bool { return s.atMost(kernel.Add(i, kernel.Num(1)), n) }
	switch l.Op {
	case kernel.OpPush:
		first := lengthOf(l.Args[0])
		return below(first) || s.agreeOn(i, first)
	case kernel.OpConcat:
		first := lengthOf(l.Args[0])
		return below(first) || s.atMost(first, i) && below(kernel.Add(first, lengthOf(l.Args[1])))
	case kernel.OpSlice:
		return s.atMost(kernel.Num(0), l.Args[1]) && below(lengthOf(l))
	case kernel.OpSet:
		return below(lengthOf(l.Args[0])) && (s.agreeOn(i, l.Args[1]) || below(l.Args[1]) || s.atMost(kernel.Add(l.Args[1], kernel.Num(1)), i) || s.differs(i, l.Args[1]) || s.inOtherPlaces(i, l.Args[1]))
	}
	return false
}

// lengthOf writes the length of a list as the sum of the lengths of its parts.
func lengthOf(l *kernel.Term) *kernel.Term {
	n, parts := int64(0), []*kernel.Term{}
	var add func(l *kernel.Term)
	add = func(l *kernel.Term) {
		for ; l.Op == kernel.OpPush; l = l.Args[0] {
			n++
		}
		switch l.Op {
		case kernel.OpEmpty:
		case kernel.OpConcat:
			add(l.Args[0])
			add(l.Args[1])
		case kernel.OpSet:
			add(l.Args[0])
		default:
			parts = append(parts, kernel.Len(l))
		}
	}
	add(l)
	return simplify(kernel.Add(append(parts, kernel.Num(n))...))
}
