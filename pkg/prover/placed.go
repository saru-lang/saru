package prover

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// What is known of all elements of a list is known of those of the lists that it is joined, cut or
// changed from, and the other way round, at the place that the element has there: xs[w] with w < k is
// element w of xs[:k] + [x] + xs[k:], and with k <= w element w + 1. Where the claim is about the one
// or the other, and it is not known in which piece the element is, each piece is a case.

// place is where an element is read.
type place struct {
	read *kernel.Term
	gen  int
}

// mostPlaced is how many elements are looked for in how many lists at once.
const mostPlaced = 400

// placed looks at how each element in play that is read from a list stands in each list that a known
// all is about. It gives see the places there, and cut what it would have to know to tell more: that
// a number is at most another one, or not.
func (s *search) placed(alls []int, terms []known, see func(all, at *kernel.Term, id, gen int) bool, cut func(a, b *kernel.Term) bool) {
	if !s.isAboutElements(alls, terms) {
		return
	}
	j := newJoiner(s)
	if s.placedBy(j, alls, terms, see, cut) && j.divides {
		j = newJoiner(s)
		j.undivided = true
		s.placedBy(j, alls, terms, see, cut)
	}
}

// isAboutElements says that the claim speaks of all or of some elements of a list, or of any one, and
// that there is a list of this kind that is put together.
func (s *search) isAboutElements(alls []int, terms []known) bool {
	lists := map[kernel.Sort]bool{}
	for _, id := range alls {
		for _, p := range readsOf(s.scope[id].Args[1], s.scope[id].Args[0].Name, nil) {
			lists[p.Args[0].Sort] = true
		}
	}
	if len(lists) == 0 || !slices.ContainsFunc(terms, func(k known) bool {
		return lists[k.t.Sort] && (k.t.Op == kernel.OpConcat || k.t.Op == kernel.OpPush || k.t.Op == kernel.OpSlice || k.t.Op == kernel.OpSet)
	}) {
		return false
	}
	return slices.ContainsFunc(alls, func(id int) bool { return s.claimed[s.scope[id].Key()] }) ||
		len(alls) > 0 && slices.ContainsFunc(terms, func(k known) bool {
			return k.t.Op == kernel.OpAt && s.native[k.t.Key()] && s.isAny(k.t.Args[1])
		})
}

// placedBy does so for what one joiner finds, and says whether it went through all.
func (s *search) placedBy(j *joiner, alls []int, terms []known, see func(all, at *kernel.Term, id, gen int) bool, cut func(a, b *kernel.Term) bool) bool {
	var reads []place
	for _, k := range terms {
		if k.t.Op == kernel.OpAt && s.native[k.t.Key()] {
			reads = append(reads, place{k.t, k.gen})
		}
	}
	for _, id := range alls {
		f := s.scope[id]
		if f.Args[0].Sort != kernel.Int {
			continue
		}
		bound := f.Args[0].Name
		for _, p := range readsOf(f.Args[1], bound, nil) {
			list := p.Args[0]
			forms := j.of(list)
			for _, g := range forms {
				if len(g.pieces) == 1 && g.pieces[0].one == nil && len(forms) == 1 && s.eq.find(g.pieces[0].list) == s.eq.find(list) {
					continue // others may be joined from it, which is looked at below
				}
				at := kernel.Num(0)
				for _, q := range g.pieces {
					if s.tooLong() {
						return false
					}
					if q.one != nil {
						if w := s.solve(p.Args[1], at, bound); w != nil && !see(f, w, id, 0) {
							return false
						}
					}
					at = simplify(kernel.Add(at, s.sizeOf(q)))
				}
			}
			for _, r := range reads {
				l := r.read.Args[0]
				if l.Sort != list.Sort || s.eq.find(l) == s.eq.find(list) {
					continue
				}
				if s.claimed[f.Key()] || s.isAny(r.read.Args[1]) {
					if !s.placeOf(j, r.read, forms, func(at *kernel.Term) bool {
						w := s.solve(p.Args[1], at, bound)
						return w == nil || see(f, w, id, r.gen)
					}, cut) {
						return false
					}
				}
			}
		}
	}
	return true
}

// isAny says that a place is that of any element of which the claim says something.
func (s *search) isAny(i *kernel.Term) bool {
	return slices.ContainsFunc(s.ranges, func(r ranged) bool { return i.Free()[r.any.Name] })
}

// placeOf finds an element that is read in a list with these forms. It stops where see or cut says no.
func (s *search) placeOf(j *joiner, read *kernel.Term, forms []form, see func(at *kernel.Term) bool, cut func(a, b *kernel.Term) bool) bool {
	i, one := read.Args[1], kernel.Num(1)
	// within says that a number is from one to before another, or asks for what is not known of that.
	within := func(n, from, to *kernel.Term) (is, goes bool) {
		next := simplify(kernel.Add(n, one))
		if s.atMost(next, from) || s.atMost(to, n) {
			return false, true
		}
		if !s.atMost(from, n) {
			return false, cut(next, from)
		}
		if !s.atMost(next, to) {
			return false, cut(next, to)
		}
		return true, true
	}
	for _, f := range j.of(read.Args[0]) {
		start := kernel.Num(0)
		for _, p := range f.pieces {
			if s.tooLong() {
				return false
			}
			if !s.sharesPiece(p, forms) {
				start = simplify(kernel.Add(start, s.sizeOf(p)))
				continue
			}
			end := simplify(kernel.Add(start, s.sizeOf(p)))
			is, goes := within(i, start, end)
			if !goes {
				return false
			}
			if is && p.one == nil {
				in := simplify(kernel.Add(p.from, kernel.Sub(i, start)))
				for _, g := range forms {
					at, left := kernel.Num(0), (*kernel.Term)(nil)
					for _, q := range g.pieces {
						if q.one == nil && s.eq.find(q.list) == s.eq.find(p.list) {
							if left != nil && s.atMost(left, in) && s.atMost(simplify(kernel.Add(in, one)), q.from) && !s.amongLeftOut(in, left, q.from, cut) {
								return false
							}
							left = q.to
							is, goes := within(in, q.from, q.to)
							if !goes || is && !see(simplify(kernel.Add(at, kernel.Sub(in, q.from)))) {
								return false
							}
						}
						at = simplify(kernel.Add(at, s.sizeOf(q)))
					}
				}
			}
			start = end
		}
	}
	return true
}

// amongLeftOut asks which of the few elements between two pieces of a list one is, where it is one of
// them, since what is known of each of these may say that it is none.
func (s *search) amongLeftOut(i, from, to *kernel.Term, cut func(a, b *kernel.Term) bool) bool {
	n := kernel.Constant(simplify(kernel.Sub(to, from)))
	if n == nil || !n.IsInt64() || n.Int64() > few {
		return true
	}
	for k := int64(1); k < n.Int64(); k++ {
		at := simplify(kernel.Add(from, kernel.Num(k)))
		if s.atMost(at, i) {
			continue
		}
		next := simplify(kernel.Add(i, kernel.Num(1)))
		return s.atMost(next, at) || cut(next, at)
	}
	return true
}

// sharesPiece says that a piece is of a list that these forms have a piece of too.
func (s *search) sharesPiece(p piece, forms []form) bool {
	return p.one == nil && slices.ContainsFunc(forms, func(g form) bool {
		return slices.ContainsFunc(g.pieces, func(q piece) bool { return q.one == nil && s.eq.find(q.list) == s.eq.find(p.list) })
	})
}

// inPieces says what is known of all elements of a list for those that it shares with others.
func (s *search) inPieces() (added bool, end *result) {
	left := mostPlaced
	s.placed(s.alls[:len(s.alls):len(s.alls)], s.terms[:len(s.terms):len(s.terms)], func(all, at *kernel.Term, id, gen int) bool {
		if left--; s.once(fmt.Sprintf("all:%d:%d", all.Key(), at.Key())) {
			added = true
			end = s.take(&kernel.Step{Rule: kernel.Inst, Hyps: []int{id}, Terms: []*kernel.Term{at}}, gen+1)
		}
		return end == nil && left > 0
	}, func(a, b *kernel.Term) bool { return true })
	return added, end
}

// nextPiece gives the next case of where an element of the claim is in a list that is put together.
func (s *search) nextPiece() (step *kernel.Step) {
	s.placed(s.alls, s.terms, func(all, at *kernel.Term, id, gen int) bool { return true }, func(a, b *kernel.Term) bool {
		if s.once(fmt.Sprintf("piece:%d:%d", a.Key(), b.Key())) {
			step = &kernel.Step{Rule: kernel.Decide, Terms: []*kernel.Term{simplify(kernel.Sub(a, b)), kernel.Num(0)}}
		}
		return step == nil
	})
	s.placing = step != nil
	return step
}

// eitherAny finds two anys of which one is known to hold, where the claim is an any too: the element
// that the one or the other speaks of may be the one that is claimed to be there, so each is a case.
func (s *search) eitherAny() int {
	if !slices.ContainsFunc(s.alls, func(id int) bool { return s.claimed[s.scope[id].Key()] }) {
		return -1
	}
	for _, id := range s.ors {
		f := s.scope[id]
		if s.closed[id] || f.Op != kernel.OpOr || len(f.Args) != 2 {
			continue
		}
		if !slices.ContainsFunc(f.Args, func(a *kernel.Term) bool {
			return a.Op != kernel.OpNot || a.Args[0].Op != kernel.OpForall || s.refuted(a) || s.isKnown(a)
		}) {
			return id
		}
	}
	return -1
}
