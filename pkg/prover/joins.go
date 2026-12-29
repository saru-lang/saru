package prover

import (
	"fmt"
	"slices"
	"sync"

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
//   - An element is the piece of a list from its place to the next, where a piece of that list is
//     next to it or is compared with it.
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

// longestForm is how many pieces or steps the form of a list that two others are joined to may have. A
// list that is joined to itself again and again would have more than anybody can wait for.
const longestForm = 256

// joiner finds the forms of lists as long as nothing new is known.
type joiner struct {
	s    *search
	busy map[int]bool
	// done has the forms of the lists by their class, but not where a list that was busy was met.
	done map[int][]form
	met  bool
	// undivided takes a list of which there is a part for one piece, though it is known to be joined.
	// Of xs = ys + [x] it is known where xs[:i + 1] ends, and not whether that is within ys. divides
	// says that it would make a difference, and other is the joiner that does it.
	undivided, divides bool
	other              *joiner
}

func newJoiner(s *search) *joiner {
	return &joiner{s: s, busy: map[int]bool{}, done: map[int][]form{}}
}

// onePiece is the form of a list as one piece.
func onePiece(l *kernel.Term) form {
	return form{pieces: []piece{{list: l, from: kernel.Num(0), to: kernel.Len(l)}}}
}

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
	itself := []form{onePiece(root)}
	if j.busy[k] || s.tooLong() {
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
		if s.joinedHere[m.Key()] {
			continue
		}
		for _, f := range j.member(m) {
			if s.tooLong() {
				break
			}
			out = j.also(root.Sort, out, f)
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

// also adds a form, but not if it can be cut into the same pieces as another one. Of the two, the
// one with fewer pieces stays, since more is known of where that can be cut.
func (j *joiner) also(sort kernel.Sort, fs []form, f form) []form {
	for i, o := range fs {
		if j.s.tooLong() {
			return fs
		}
		if _, _, same := j.alike(sort, o, f); same {
			if len(f.pieces) < len(o.pieces) {
				fs[i] = f
			}
			return fs
		}
	}
	return append(fs, f)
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
		if s.whole(m) || s.ofItself(m, s.eq.find(m), nil) {
			return nil
		}
		for _, a := range j.of(m.Args[0]) {
			if s.tooLong() {
				return out
			}
			if m.Op == kernel.OpPush {
				f := j.together(m.Sort, a, alone(m.Args[1]))
				f.todo = append(f.todo, j.pushed(m.Sort, a, m.Args[1]))
				keep(f, true)
				continue
			}
			for _, b := range j.of(m.Args[1]) {
				if len(a.pieces)+len(b.pieces) > longestForm || len(a.todo)+len(b.todo) > longestForm {
					continue
				}
				keep(j.together(m.Sort, a, b), true)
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
			f := j.together(m.Sort, j.together(m.Sort, head, alone(x)), tail)
			f.todo = append(f.todo, listStep{law: setLaw(l.Sort), of: []*kernel.Term{l, i, x}}, j.pushed(m.Sort, head, x))
			keep(f, true)
		}
	case kernel.OpSlice:
		if s.whole(m) || !s.cutsWell(m) {
			return nil
		}
		if j.undivided {
			keep(j.between(m.Args[0], j.asOne(m.Args[0], nil), m.Args[1], m.Args[2]))
			break
		}
		for _, all := range j.of(m.Args[0]) {
			j.divides = j.divides || len(all.pieces) > 1
			keep(j.between(m.Args[0], all, m.Args[1], m.Args[2]))
		}
	}
	return out
}

// asOne gives a list as one piece: a part of the list that it is cut from, or itself.
func (j *joiner) asOne(l *kernel.Term, above []int) form {
	s, k := j.s, j.s.eq.find(l)
	for _, m := range s.eq.group(s.eq.rootOf(l)) {
		if m.Op != kernel.OpSlice || s.joinedHere[m.Key()] || slices.Contains(above, k) || s.whole(m) || !s.cutsWell(m) {
			continue
		}
		if f, ok := j.between(m.Args[0], j.asOne(m.Args[0], append(above[:len(above):len(above)], k)), m.Args[1], m.Args[2]); ok {
			return f
		}
	}
	return onePiece(s.eq.rootOf(l))
}

// ofItself says that nothing is known of t but that it is a part of the list k, or is joined from
// such parts. That k is a[0:1] + a[1:] says nothing of k. If it counted as a form, then a[1:] would
// be a part of a or a list of its own, depending on which of the two is asked for first.
func (s *search) ofItself(t *kernel.Term, k int, above []int) bool {
	switch t.Op {
	case kernel.OpConcat:
		return !slices.ContainsFunc(t.Args, func(part *kernel.Term) bool {
			of := s.eq.find(part)
			return of == k || slices.Contains(above, of) || slices.ContainsFunc(s.eq.group(s.eq.rootOf(part)), func(m *kernel.Term) bool {
				return !s.joinedHere[m.Key()] && !s.ofItself(m, k, append(above[:len(above):len(above)], of))
			})
		})
	case kernel.OpSlice:
		return s.eq.find(t.Args[0]) == k
	}
	return false
}

// alone is the list with only x. It may be a piece of many lists, so which one of these it is is
// only asked where a piece of a list stands next to it or is compared with it.
func alone(x *kernel.Term) form { return form{pieces: []piece{{one: x}}} }

// readAt finds where the element of a list at a place is read, if that is known to be x.
func (s *search) readAt(list, i, x *kernel.Term) *kernel.Term {
	if x.Sort == kernel.Bool {
		return nil
	}
	for _, u := range s.eq.users[s.eq.find(list)] {
		if u.t.Op == kernel.OpAt && s.eq.find(u.t.Args[0]) == s.eq.find(list) && s.eq.find(u.t) == s.eq.find(x) && s.agreeOn(u.t.Args[1], i) && s.inside(i, list) {
			return u.t
		}
	}
	return nil
}

// asPart gives the element that is read as the part of its list that it is.
func (j *joiner) asPart(list, i, read *kernel.Term) (piece, []listStep) {
	p := piece{list: list, from: i, to: simplify(kernel.Add(i, kernel.Num(1)))}
	return p, []listStep{link(p), {law: oneLaw(list.Sort), of: read.Args}}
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
			part, todo, ok := j.goesOn(f.pieces, i)
			if !ok {
				continue
			}
			p = part
			f.pieces = slices.Clone(f.pieces)
			f.pieces[i], f.todo = p, append(f.todo, todo...)
		}
		ts := j.terms(f.pieces)
		if s.agreeOn(p.from, p.to) {
			f.pieces = slices.Delete(slices.Clone(f.pieces), i, i+1)
			ts[i] = kernel.Empty(sort)
			f.todo = append(f.todo, listStep{law: emptyLaw(sort), of: []*kernel.Term{j.term(p)}}, rule(kernel.Regroup, join(sort, ts), join(sort, j.terms(f.pieces))))
			i = max(i-2, -1)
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
		i = max(i-2, -1)
	}
	return f
}

// goesOn gives the element i as a part of the list that the piece before it or behind it is of, if
// that is where it stands in it.
func (j *joiner) goesOn(ps []piece, i int) (piece, []listStep, bool) {
	try := func(list, at *kernel.Term) (piece, []listStep, bool) {
		read := j.s.readAt(list, at, ps[i].one)
		if read == nil {
			return piece{}, nil, false
		}
		p, todo := j.asPart(list, at, read)
		return p, todo, true
	}
	if i > 0 && ps[i-1].one == nil {
		if p, todo, ok := try(ps[i-1].list, ps[i-1].to); ok {
			return p, todo, true
		}
	}
	if i+1 < len(ps) && ps[i+1].one == nil {
		return try(ps[i+1].list, simplify(kernel.Sub(ps[i+1].from, kernel.Num(1))))
	}
	return piece{}, nil, false
}

// divide cuts a piece of a list at a place of that list.
func (j *joiner) divide(sort kernel.Sort, f form, i int, mid *kernel.Term) form {
	p := f.pieces[i]
	first, second := piece{list: p.list, from: p.from, to: mid}, piece{list: p.list, from: mid, to: p.to}
	ts := j.terms(f.pieces)
	ts[i] = kernel.Concat(j.term(first), j.term(second))
	out := slices.Concat(f.pieces[:i], []piece{first, second}, f.pieces[i+1:])
	return f.with(out, link(p), link(first), link(second),
		rule(kernel.Adjoin, kernel.Slice(p.list, p.from, mid), kernel.Slice(p.list, mid, p.to)),
		rule(kernel.Regroup, join(sort, ts), join(sort, j.terms(out))))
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
			return j.divide(sort, f, i, mid), i + 1, true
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

// lawsOf keeps the laws for each sort of lists, since a search asks for them at every turn.
type lawsOf struct{ of sync.Map }

func (l *lawsOf) get(sort kernel.Sort, law func(sort kernel.Sort) *kernel.Term) *kernel.Term {
	if t, ok := l.of.Load(sort); ok {
		return t.(*kernel.Term)
	}
	t := law(sort)
	t.Settle() // others may look at it
	is, _ := l.of.LoadOrStore(sort, t)
	return is.(*kernel.Term)
}

var emptyLaws, oneLaws, setLaws lawsOf

func emptyLaw(sort kernel.Sort) *kernel.Term { return emptyLaws.get(sort, emptyLawOf) }
func oneLaw(sort kernel.Sort) *kernel.Term   { return oneLaws.get(sort, oneLawOf) }
func setLaw(sort kernel.Sort) *kernel.Term   { return setLaws.get(sort, setLawOf) }

// emptyLawOf says that a list without elements is the empty one.
func emptyLawOf(sort kernel.Sort) *kernel.Term {
	l := kernel.Var("#l", sort)
	return forAll(kernel.Or(kernel.Lt(kernel.Num(0), kernel.Len(l)), kernel.Eq(l, kernel.Empty(sort))), l)
}

func notWithin(i, l *kernel.Term) []*kernel.Term {
	return []*kernel.Term{kernel.Lt(i, kernel.Num(0)), kernel.Le(kernel.Len(l), i)}
}

// oneLawOf says that an element of a list alone is a part of it.
func oneLawOf(sort kernel.Sort) *kernel.Term {
	l, i := kernel.Var("#l", sort), kernel.Var("#i", kernel.Int)
	alone := kernel.Push(kernel.Empty(sort), kernel.At(l, i))
	return forAll(kernel.Or(append(notWithin(i, l), kernel.Eq(alone, kernel.Slice(l, i, kernel.Add(i, kernel.Num(1)))))...), l, i)
}

// setLawOf says that a list with another element at a place is three parts.
func setLawOf(sort kernel.Sort) *kernel.Term {
	l, i, x := kernel.Var("#l", sort), kernel.Var("#i", kernel.Int), kernel.Var("#x", sort.Elem())
	parts := kernel.Concat(kernel.Push(kernel.Slice(l, kernel.Num(0), i), x), kernel.Slice(l, kernel.Add(i, kernel.Num(1)), kernel.Len(l)))
	return forAll(kernel.Or(append(notWithin(i, l), kernel.Eq(kernel.Set(l, i, x), parts))...), l, i, x)
}

// lawEffort is what a law may take. It is the same for each, whatever a claim is about.
const lawEffort = 200000

// showForm adds what the steps of a form say.
//
// The lists that the steps write are made of others by what is true of any lists. They say nothing
// new of these, so nothing looks into them for another form.
func (s *search) showForm(f form, gen int) *result {
	before := len(s.terms)
	defer func() {
		for _, k := range s.terms[min(before, len(s.terms)):] {
			if key := k.t.Key(); k.t.Sort.Elem() != "" && !s.joinedHere[key] {
				s.joinedHere[key] = true
				s.undo = append(s.undo, func() { delete(s.joinedHere, key) })
			}
		}
	}()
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

// alike cuts the pieces of two forms so that each is the same as the one in its place of the other,
// and says whether that is possible.
func (j *joiner) alike(sort kernel.Sort, f, g form) (form, form, bool) {
	s, one := j.s, kernel.Num(1)
	// first cuts off the element with which a piece begins, where that is known to be x.
	first := func(f form, i int, x *kernel.Term) (form, bool) {
		p := f.pieces[i]
		if p.one != nil {
			return f, s.eq.find(p.one) == s.eq.find(x)
		}
		next := simplify(kernel.Add(p.from, one))
		read := s.readAt(p.list, p.from, x)
		if read == nil || !s.atMost(next, p.to) {
			return f, false
		}
		if !s.agreeOn(next, p.to) {
			f = j.divide(sort, f, i, next)
		}
		_, todo := j.asPart(p.list, p.from, read)
		return f.with(f.pieces, todo...), true
	}
	i := 0
	for ; i < len(f.pieces) && i < len(g.pieces); i++ {
		if s.tooLong() {
			return f, g, false
		}
		p, q := f.pieces[i], g.pieces[i]
		if p.one == nil && q.one == nil && s.eq.find(p.list) == s.eq.find(q.list) && s.agreeOn(p.from, q.from) {
			switch {
			case s.agreeOn(p.to, q.to):
			case s.atMost(p.to, q.to):
				g = j.divide(sort, g, i, p.to)
			case s.atMost(q.to, p.to):
				f = j.divide(sort, f, i, q.to)
			default:
				return f, g, false
			}
			continue
		}
		both := func(x *kernel.Term) bool {
			a, ok := first(f, i, x)
			if !ok {
				return false
			}
			b, ok := first(g, i, x)
			if ok {
				f, g = a, b
			}
			return ok
		}
		switch {
		case p.one != nil:
			if !both(p.one) {
				return f, g, false
			}
		case q.one != nil:
			if !both(q.one) {
				return f, g, false
			}
		case !slices.ContainsFunc(s.eq.users[s.eq.find(p.list)], func(u known) bool {
			return u.t.Op == kernel.OpAt && s.eq.find(u.t.Args[0]) == s.eq.find(p.list) && s.agreeOn(u.t.Args[1], p.from) && both(u.t)
		}):
			return f, g, false
		}
	}
	return f, g, i == len(f.pieces) && i == len(g.pieces)
}

// sameJoined shows that two lists are equal if some way in which the one is joined can be cut
// into the same pieces as one of the other. It says whether it has added something, and whether that is all.
func (s *search) sameJoined(j *joiner, a, b *kernel.Term, gen int, said bool) (added, all bool, end *result) {
	if added, all, end = s.sameForms(j, a, b, gen); added || !said || !j.divides {
		return added, all, end
	}
	if j.other == nil {
		j.other = newJoiner(s)
		j.other.undivided = true
	}
	s.freely(func() bool {
		added, all, end = s.sameForms(j.other, a, b, gen)
		return added
	})
	return added, all, end
}

func (s *search) sameForms(j *joiner, a, b *kernel.Term, gen int) (added, all bool, end *result) {
	for _, f := range j.of(a) {
		for _, g := range j.of(b) {
			if s.tooLong() {
				return false, false, nil
			}
			f, g, same := j.alike(a.Sort, f, g)
			if !same {
				continue
			}
			// The laws come first. What they say is known once the next round has begun.
			for _, t := range slices.Concat(f.todo, g.todo) {
				if _, known := s.byKey[keyOf(t.law)]; t.law == nil || known {
					continue
				}
				ok, end := s.showLaw(t.law, gen)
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
