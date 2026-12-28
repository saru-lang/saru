package prover

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// form is a list as the pieces that it is joined from, with the steps that show it. What the
// steps say is true of any lists, and congruence puts it together, so nothing is searched for.
//
//   - A list that is joined is the pieces of its parts, one after the other.
//   - A part of a list is those pieces that lie between its two ends. A piece that an end is within
//     is cut there. It has to be known where the ends are: an end that may be in one piece or in
//     the next is two cases, which have to be written.
//   - A list with another element at i is what is before i, that element, and what comes after.
//   - An element of a list is the piece from its place to the next.
//   - Pieces that go on in one list where the one before ends are one, and those without elements
//     are none.
//
// A list may be known to be joined in several ways. Each counts, so it is no matter which was
// found first. It ends because a list is not looked into where it turns up in itself again.
type form struct {
	pieces []piece
	todo   []listStep
}

// listStep is a rule of the kernel, or a law of lists for some values.
type listStep struct {
	step *kernel.Step
	law  *kernel.Term
	of   []*kernel.Term
}

// joiner finds the forms of lists as long as nothing new is known.
type joiner struct {
	s    *search
	busy map[int]bool
	// done has the forms of the lists by their class, but not where a list that was busy was met.
	done map[int][]form
	met  bool
}

func newJoiner(s *search) *joiner { return &joiner{s, map[int]bool{}, map[int][]form{}, false} }

func (f form) with(ps []piece, todo ...listStep) form {
	return form{ps, append(f.todo[:len(f.todo):len(f.todo)], todo...)}
}

func rule(r kernel.Rule, ts ...*kernel.Term) listStep {
	return listStep{step: &kernel.Step{Rule: r, Terms: ts}}
}

// of gives all forms of t. What write makes of the pieces is equal to t by the steps.
func (j *joiner) of(t *kernel.Term) []form {
	s := j.s
	k, root := s.eq.find(t), s.eq.rootOf(t)
	itself := []form{{pieces: []piece{{list: root, from: kernel.Num(0), to: kernel.Len(root)}}}}
	if j.busy[k] {
		j.met = true
		return itself
	}
	if done, ok := j.done[k]; ok {
		return done
	}
	met := j.met
	j.busy[k], j.met = true, false
	var out []form
	if s.agreeOn(kernel.Len(root), kernel.Num(0)) {
		out = []form{{[]piece{}, []listStep{{law: emptyLaw(root.Sort), of: []*kernel.Term{root}}}}}
	}
	for _, m := range s.eq.group(root) {
		for _, f := range j.member(m) {
			if !slices.ContainsFunc(out, func(o form) bool { return s.samePieces(o.pieces, f.pieces) }) {
				out = append(out, f)
			}
		}
	}
	delete(j.busy, k)
	if len(out) == 0 {
		out = itself
	}
	if !j.met {
		j.done[k] = out
	}
	j.met = j.met || met
	return out
}

// member gives the forms that m says of itself.
func (j *joiner) member(m *kernel.Term) (out []form) {
	s, none := j.s, kernel.Num(0)
	keep := func(f form, ok bool) {
		if ok {
			out = append(out, f)
		}
	}
	switch m.Op {
	case kernel.OpEmpty:
		return []form{{pieces: []piece{}}}
	case kernel.OpPush, kernel.OpConcat:
		if s.whole(m) {
			return nil
		}
		for _, a := range j.of(m.Args[0]) {
			seconds := []form{}
			if m.Op == kernel.OpPush {
				seconds = j.element(m.Args[1])
			} else {
				seconds = j.of(m.Args[1])
			}
			for _, b := range seconds {
				f := j.together(m.Sort, a, b)
				if m.Op == kernel.OpPush {
					f.todo = append(f.todo, j.pushed(m.Sort, a, m.Args[1]))
				}
				keep(f, true)
			}
		}
	case kernel.OpSet:
		l, i, x := m.Args[0], m.Args[1], m.Args[2]
		if !s.inside(i, l) {
			return nil
		}
		after := simplify(kernel.Add(i, kernel.Num(1)))
		for _, all := range j.of(l) {
			head, ok := j.between(l, all, none, i)
			if !ok {
				continue
			}
			tail, ok := j.between(l, all, after, kernel.Len(l))
			if !ok {
				continue
			}
			for _, one := range j.element(x) {
				f := j.together(m.Sort, j.together(m.Sort, head, one), tail)
				f.todo = append(f.todo, listStep{law: setLaw(l.Sort), of: []*kernel.Term{l, i, x}}, j.pushed(m.Sort, head, x))
				keep(f, true)
			}
		}
	case kernel.OpSlice:
		if s.whole(m) || !s.cutsWell(m) {
			return nil
		}
		for _, all := range j.of(m.Args[0]) {
			keep(j.between(m.Args[0], all, m.Args[1], m.Args[2]))
		}
	}
	return out
}

// element gives the forms of the list with only x: the piece of a list that x is known to be an
// element of, or x itself. Of a list that is made of others the reads say which element of which
// of these it is, so none has to be looked into here.
func (j *joiner) element(x *kernel.Term) []form {
	s, l := j.s, kernel.ListOf(x.Sort)
	alone := form{pieces: []piece{{one: x}}}
	if x.Sort == kernel.Bool {
		return []form{alone}
	}
	var out []form
	for _, m := range s.eq.group(s.eq.rootOf(x)) {
		if m.Op != kernel.OpAt || s.composed(m.Args[0]) || !s.inside(m.Args[1], m.Args[0]) {
			continue
		}
		p := piece{list: s.eq.rootOf(m.Args[0]), from: m.Args[1], to: simplify(kernel.Add(m.Args[1], kernel.Num(1)))}
		if !slices.ContainsFunc(out, func(o form) bool { return s.samePieces(o.pieces, []piece{p}) }) {
			// The list with only x is written so, and the law says that it is the piece.
			out = append(out, form{[]piece{p}, []listStep{link(p), {law: oneLaw(l), of: []*kernel.Term{m.Args[0], m.Args[1]}}}})
		}
	}
	if len(out) == 0 {
		return []form{alone}
	}
	return out
}

// term writes a piece that is none of one element.
func (j *joiner) term(p piece) *kernel.Term {
	if p.one != nil {
		return kernel.Push(kernel.Empty(kernel.ListOf(p.one.Sort)), p.one)
	}
	if j.s.agreeOn(p.from, kernel.Num(0)) && j.s.agreeOn(p.to, kernel.Len(p.list)) {
		return p.list
	}
	return kernel.Slice(p.list, p.from, p.to)
}

// link has a step that says that a part of a list which is all of it is that list.
func link(p piece) listStep { return rule(kernel.Sliced, kernel.Slice(p.list, p.from, p.to)) }

// join writes lists one after the other.
func join(sort kernel.Sort, ts []*kernel.Term) *kernel.Term {
	if len(ts) == 0 {
		return kernel.Empty(sort)
	}
	out := ts[0]
	for _, t := range ts[1:] {
		out = kernel.Concat(out, t)
	}
	return out
}

func (j *joiner) terms(ps []piece) (out []*kernel.Term) {
	for _, p := range ps {
		out = append(out, j.term(p))
	}
	return out
}

// together gives the form of two lists one after the other.
func (j *joiner) together(sort kernel.Sort, a, b form) form {
	f := form{append(append([]piece{}, a.pieces...), b.pieces...), slices.Concat(a.todo, b.todo)}
	both := kernel.Concat(join(sort, j.terms(a.pieces)), join(sort, j.terms(b.pieces)))
	f.todo = append(f.todo, rule(kernel.Regroup, both, join(sort, j.terms(f.pieces))))
	return j.tidy(sort, f)
}

// pushed says that to push x is to join the list with only x.
func (j *joiner) pushed(sort kernel.Sort, f form, x *kernel.Term) listStep {
	first := join(sort, j.terms(f.pieces))
	return rule(kernel.Regroup, kernel.Concat(first, kernel.Push(kernel.Empty(sort), x)), kernel.Push(first, x))
}

// tidy leaves out pieces without elements and makes one of those that go on where the one before
// ends.
func (j *joiner) tidy(sort kernel.Sort, f form) form {
	s := j.s
	for i := 0; i < len(f.pieces); i++ {
		p := f.pieces[i]
		if p.one != nil {
			continue
		}
		ts := j.terms(f.pieces)
		if s.agreeOn(p.from, p.to) {
			f.pieces = slices.Delete(slices.Clone(f.pieces), i, i+1)
			ts[i] = kernel.Empty(sort)
			f.todo = append(f.todo, listStep{law: emptyLaw(sort), of: []*kernel.Term{j.term(p)}}, rule(kernel.Regroup, join(sort, ts), join(sort, j.terms(f.pieces))))
			i--
			continue
		}
		if i == 0 {
			continue
		}
		q := f.pieces[i-1]
		if q.one != nil || s.eq.find(q.list) != s.eq.find(p.list) || !s.agreeOn(q.to, p.from) {
			continue
		}
		all := piece{list: q.list, from: q.from, to: p.to}
		f.todo = append(f.todo, link(q), link(p), link(all),
			rule(kernel.Adjoin, kernel.Slice(q.list, q.from, q.to), kernel.Slice(q.list, q.to, p.to)),
			rule(kernel.Regroup, join(sort, ts), join(sort, slices.Concat(ts[:i-1], []*kernel.Term{kernel.Concat(ts[i-1], ts[i])}, ts[i+1:]))))
		f.pieces = append(append(append([]piece{}, f.pieces[:i-1]...), all), f.pieces[i+1:]...)
		i -= 2
		i = max(i, -1)
	}
	return f
}

// cut divides the pieces of a list at a place, and says how many are before it. It says no if it
// is not known where that is, or if it is within a piece that nobody can cut.
func (j *joiner) cut(sort kernel.Sort, f form, at *kernel.Term) (form, int, bool) {
	s, start := j.s, kernel.Num(0)
	for i, p := range f.pieces {
		if s.agreeOn(at, start) {
			return f, i, true
		}
		end := simplify(kernel.Add(start, s.sizeOf(p)))
		if !s.atMost(end, at) {
			if p.one != nil || !s.atMost(start, at) || !s.atMost(at, end) {
				return f, 0, false
			}
			mid := simplify(kernel.Add(p.from, kernel.Sub(at, start)))
			first, second := piece{list: p.list, from: p.from, to: mid}, piece{list: p.list, from: mid, to: p.to}
			ts := j.terms(f.pieces)
			ts[i] = kernel.Concat(j.term(first), j.term(second))
			out := slices.Concat(f.pieces[:i], []piece{first, second}, f.pieces[i+1:])
			return f.with(out, link(p), link(first), link(second),
				rule(kernel.Adjoin, kernel.Slice(p.list, p.from, mid), kernel.Slice(p.list, mid, p.to)),
				rule(kernel.Regroup, join(sort, ts), join(sort, j.terms(out)))), i + 1, true
		}
		start = end
	}
	return f, len(f.pieces), s.agreeOn(at, start)
}

// between gives the form of l[from:to] where all is one of l.
func (j *joiner) between(l *kernel.Term, all form, from, to *kernel.Term) (form, bool) {
	sort := l.Sort
	if ps := all.pieces; len(ps) == 1 && ps[0].one == nil {
		p := ps[0]
		part := piece{list: p.list, from: simplify(kernel.Add(p.from, from)), to: simplify(kernel.Add(p.from, to))}
		return j.tidy(sort, all.with([]piece{part}, link(p), link(part),
			rule(kernel.Sliced, kernel.Slice(kernel.Slice(p.list, p.from, p.to), from, to)),
			rule(kernel.Sliced, kernel.Slice(l, from, to)))), true
	}
	f, first, ok := j.cut(sort, all, from)
	if !ok {
		return f, false
	}
	f, last, ok := j.cut(sort, f, to)
	if !ok || last < first {
		return f, false
	}
	ts := j.terms(f.pieces)
	head, part, tail := join(sort, ts[:first]), join(sort, ts[first:last]), join(sort, ts[last:])
	front := kernel.Concat(head, part)
	whole := kernel.Concat(front, tail)
	start, end := kernel.Len(head), kernel.Len(front)
	return f.with(append([]piece{}, f.pieces[first:last]...), rule(kernel.Regroup, join(sort, ts), whole),
		rule(kernel.Sliced, kernel.Slice(whole, kernel.Num(0), end)),
		rule(kernel.Sliced, kernel.Slice(front, start, end)),
		rule(kernel.Sliced, kernel.Slice(kernel.Slice(whole, kernel.Num(0), end), start, end)),
		rule(kernel.Sliced, kernel.Slice(l, from, to))), true
}

// The laws of lists that no rule of the kernel says. Each is about all lists, and is shown by
// itself, so that nothing else that is known has a part in that.

func forAll(claim *kernel.Term, vs ...*kernel.Term) *kernel.Term {
	for i := len(vs) - 1; i >= 0; i-- {
		claim = kernel.Forall(vs[i], claim)
	}
	return claim
}

// emptyLaw says that a list without elements is the empty one.
func emptyLaw(sort kernel.Sort) *kernel.Term {
	l := kernel.Var("#l", sort)
	return forAll(kernel.Or(kernel.Lt(kernel.Num(0), kernel.Len(l)), kernel.Eq(l, kernel.Empty(sort))), l)
}

func notWithin(i, l *kernel.Term) []*kernel.Term {
	return []*kernel.Term{kernel.Lt(i, kernel.Num(0)), kernel.Le(kernel.Len(l), i)}
}

// oneLaw says that an element of a list alone is a part of it.
func oneLaw(sort kernel.Sort) *kernel.Term {
	l, i := kernel.Var("#l", sort), kernel.Var("#i", kernel.Int)
	alone := kernel.Push(kernel.Empty(sort), kernel.At(l, i))
	return forAll(kernel.Or(append(notWithin(i, l), kernel.Eq(alone, kernel.Slice(l, i, kernel.Add(i, kernel.Num(1)))))...), l, i)
}

// setLaw says that a list with another element at a place is three parts.
func setLaw(sort kernel.Sort) *kernel.Term {
	l, i, x := kernel.Var("#l", sort), kernel.Var("#i", kernel.Int), kernel.Var("#x", sort.Elem())
	parts := kernel.Concat(kernel.Push(kernel.Slice(l, kernel.Num(0), i), x), kernel.Slice(l, kernel.Add(i, kernel.Num(1)), kernel.Len(l)))
	return forAll(kernel.Or(append(notWithin(i, l), kernel.Eq(kernel.Set(l, i, x), parts))...), l, i, x)
}

// lawEffort is what a law may take. It is the same for each, whatever a claim is about.
const lawEffort = 200000

// showForm adds what the steps of a form say.
func (s *search) showForm(f form, gen int) *result {
	for _, t := range f.todo {
		if t.law == nil {
			name := fmt.Sprintf("joins:%d", t.step.Rule)
			for _, x := range t.step.Terms {
				name += fmt.Sprintf(":%d", x.Key())
			}
			if t.step.Rule == kernel.Regroup && t.step.Terms[0].Key() == t.step.Terms[1].Key() || !s.once(name) {
				continue
			}
			step := *t.step
			if r := s.take(&step, gen); r != nil {
				return r
			}
			continue
		}
		says := t.law
		for _, x := range t.of {
			id := s.byKey[says.Key()]
			if r := s.take(&kernel.Step{Rule: kernel.Inst, Hyps: []int{id}, Terms: []*kernel.Term{x}}, gen); r != nil {
				return r
			}
			says = says.Args[1].Subst(map[string]*kernel.Term{says.Args[0].Name: x})
		}
	}
	return nil
}

// sameJoined shows that two lists are equal if some way in which the one is joined has the same
// pieces as one of the other. It says whether it has added something, and whether that is all.
func (s *search) sameJoined(j *joiner, a, b *kernel.Term, gen int) (added, all bool, end *result) {
	for _, f := range j.of(a) {
		for _, g := range j.of(b) {
			if !s.samePieces(f.pieces, g.pieces) {
				continue
			}
			// The laws come first. What they say is known once the next round has begun.
			for _, t := range slices.Concat(f.todo, g.todo) {
				if _, known := s.byKey[keyOf(t.law)]; t.law == nil || known {
					continue
				}
				ok, end := s.showAlone(t.law, gen, folded, lawEffort)
				if !ok {
					panic(Invalid{fmt.Errorf("a law of lists is not shown: %v", t.law)})
				}
				if added = true; end != nil {
					return true, false, end
				}
			}
			if added {
				return true, false, nil
			}
			if end := s.showForm(f, gen); end != nil {
				return true, true, end
			}
			return true, true, s.showForm(g, gen)
		}
	}
	return false, false, nil
}

func keyOf(t *kernel.Term) int {
	if t == nil {
		return 0
	}
	return t.Key()
}
