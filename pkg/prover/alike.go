package prover

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// piece is a stretch of a list that is not joined from others, or a single element.
type piece struct {
	list, from, to *kernel.Term
	one            *kernel.Term
}

const (
	// mostPieces is how many pieces of a list are looked at.
	mostPieces = 12
	// alikeEffort bounds what it costs to show that two lists with the same pieces are equal.
	alikeEffort = 4000
	// partsEffort bounds what it costs to show what a def says of the parts of a list.
	partsEffort = 8000
	// nothingEffort bounds what it costs to show that a list with a condition gives a def nothing.
	nothingEffort = 2500
)

// spread lists the pieces that t is joined from, up to known equalities: a slice and a list
// with another element in one place are looked into, and what goes on in one list where the
// piece before it ends is one piece with that. It gives nil if these are too many. busy has
// the lists that are being looked into.
func (s *search) spread(t *kernel.Term, busy map[int]bool) []piece {
	k := s.eq.find(t)
	itself := []piece{{list: s.eq.rootOf(t), from: kernel.Num(0), to: kernel.Len(t)}}
	if busy[k] || len(busy) > mostPieces {
		return itself
	}
	busy[k] = true
	defer delete(busy, k)
	if m := s.joined(t); m != nil {
		if m.Op == kernel.OpEmpty {
			return []piece{}
		}
		first, second := s.spread(m.Args[0], busy), []piece(nil)
		if m.Op == kernel.OpPush {
			second = s.single(m.Args[1], busy)
		} else {
			second = s.spread(m.Args[1], busy)
		}
		return s.together(first, second)
	}
	for _, m := range s.eq.group(s.eq.rootOf(t)) {
		switch {
		case m.Op == kernel.OpSet && s.inside(m.Args[1], m.Args[0]):
			l, i, after := m.Args[0], m.Args[1], simplify(kernel.Add(m.Args[1], kernel.Num(1)))
			all := s.spread(l, busy)
			if head, tail := s.part(all, kernel.Num(0), i), s.part(all, after, kernel.Len(l)); head != nil && tail != nil {
				return s.together(s.together(head, s.single(m.Args[2], busy)), tail)
			}
		case m.Op == kernel.OpSlice && !s.whole(m) && s.cutsWell(m):
			if ps := s.part(s.spread(m.Args[0], busy), m.Args[1], m.Args[2]); ps != nil {
				return ps
			}
		}
	}
	return itself
}

func (s *search) atMost(a, b *kernel.Term) bool { return s.refuted(kernel.Lt(b, a)) }

func (s *search) inside(i, l *kernel.Term) bool {
	return s.atMost(kernel.Num(0), i) && s.refuted(kernel.Le(kernel.Len(l), i))
}

func (s *search) cutsWell(m *kernel.Term) bool {
	return s.atMost(kernel.Num(0), m.Args[1]) && s.atMost(m.Args[1], m.Args[2]) && s.atMost(m.Args[2], kernel.Len(m.Args[0]))
}

// single is the piece for one element, which may be known as that of a list at a place.
func (s *search) single(x *kernel.Term, busy map[int]bool) []piece {
	if x.Sort != kernel.Bool {
		for _, m := range s.eq.group(s.eq.rootOf(x)) {
			if m.Op == kernel.OpAt && s.inside(m.Args[1], m.Args[0]) {
				if ps := s.part(s.spread(m.Args[0], busy), m.Args[1], simplify(kernel.Add(m.Args[1], kernel.Num(1)))); ps != nil {
					return ps
				}
			}
		}
	}
	return []piece{{one: x}}
}

// part gives what is between two places of a list with these pieces, or nil if it is not
// known in which pieces these are.
func (s *search) part(ps []piece, from, to *kernel.Term) []piece {
	out, at := []piece{}, kernel.Num(0)
	for _, p := range ps {
		end := simplify(kernel.Add(at, s.sizeOf(p)))
		switch {
		case s.atMost(end, from):
		case s.atMost(to, at):
			return out
		case p.one != nil:
			if !s.atMost(from, at) || !s.atMost(end, to) {
				return nil
			}
			out = append(out, p)
		default:
			q := p
			if !s.atMost(from, at) {
				if !s.atMost(at, from) {
					return nil
				}
				q.from = simplify(kernel.Add(p.from, kernel.Sub(from, at)))
			}
			if !s.atMost(end, to) {
				if !s.atMost(to, end) {
					return nil
				}
				q.to = simplify(kernel.Add(p.from, kernel.Sub(to, at)))
			}
			out = append(out, q)
		}
		at = end
	}
	return out
}

func (s *search) sizeOf(p piece) *kernel.Term {
	if p.one != nil {
		return kernel.Num(1)
	}
	return simplify(kernel.Sub(p.to, p.from))
}

func (s *search) together(a, b []piece) []piece {
	if a == nil || b == nil || len(a)+len(b) > mostPieces {
		return nil
	}
	out := []piece{}
	for _, p := range slices.Concat(a, b) {
		if p.one == nil && s.agreeOn(p.from, p.to) {
			continue
		}
		if n := len(out) - 1; n >= 0 && p.one == nil && out[n].one == nil &&
			s.eq.find(p.list) == s.eq.find(out[n].list) && s.agreeOn(out[n].to, p.from) {
			out[n].to = p.to
			continue
		}
		out = append(out, p)
	}
	return out
}

func (s *search) agreeOn(a, b *kernel.Term) bool {
	return a.Key() == b.Key() || s.eq.find(a) == s.eq.find(b) || s.atMost(a, b) && s.atMost(b, a)
}

func (s *search) samePieces(a, b []piece) bool {
	return a != nil && b != nil && slices.EqualFunc(a, b, func(p, q piece) bool {
		if p.one != nil || q.one != nil {
			return p.one != nil && q.one != nil && s.eq.find(p.one) == s.eq.find(q.one)
		}
		return s.eq.find(p.list) == s.eq.find(q.list) && s.agreeOn(p.from, q.from) && s.agreeOn(p.to, q.to)
	})
}

// samePlaces finds lists that are joined from the same pieces in different ways and stand in the
// same place of two calls or of a claim that they differ, and shows that they are equal.
func (s *search) samePlaces() (added bool, end *result) {
	if s.bare {
		return false, nil
	}
	type pair struct {
		a, b *kernel.Term
		gen  int
		said bool // to differ, as a claim that they are equal does, and not only read in the same place
	}
	var pairs []pair
	pieces := map[int][]piece{}
	of := func(t *kernel.Term) []piece {
		k := s.eq.find(t)
		ps, ok := pieces[k]
		if !ok {
			ps = s.spread(t, map[int]bool{})
			pieces[k] = ps
		}
		return ps
	}
	groups := map[string][]known{}
	for _, id := range s.differ {
		if e := s.scope[id].Args[0]; e.Args[0].Sort.Elem() != "" {
			pairs = append(pairs, pair{e.Args[0], e.Args[1], s.gens[id], true})
		}
	}
	for _, k := range s.terms {
		if k.t.Op != kernel.OpApp {
			continue
		}
		kind := string(appendKind(nil, k.t))
		for _, o := range groups[kind] {
			for i, a := range k.t.Args {
				if b := o.t.Args[i]; a.Sort.Elem() != "" && s.eq.find(a) != s.eq.find(b) {
					pairs = append(pairs, pair{o.t.Args[i], a, max(k.gen, o.gen), false})
				}
			}
		}
		groups[kind] = append(groups[kind], k)
	}
	s.looks += len(pairs)
	forms := newJoiner(s)
	for _, p := range pairs {
		i, j := s.eq.find(p.a), s.eq.find(p.b)
		if i == j || !s.composed(p.a) && !s.composed(p.b) {
			continue
		}
		if s.written {
			name := fmt.Sprintf("joined:%d:%d", min(i, j), max(i, j))
			if s.lemmas[name] {
				continue
			}
			if added, all, end := s.sameJoined(forms, p.a, p.b, p.gen, p.said); added {
				if all {
					s.once(name)
				}
				return true, end
			}
			continue
		}
		name := fmt.Sprintf("alike:%d:%d", min(i, j), max(i, j))
		if s.lemmas[name] {
			continue
		}
		if s.spent() {
			return false, nil
		}
		x, y := p.a, p.b
		if !s.samePieces(of(x), of(y)) {
			if more := s.oneMore(x, of(x), y, of(y)); more != nil {
				x = more
			} else if more := s.oneMore(y, of(y), x, of(x)); more != nil {
				y = more
			} else {
				continue
			}
		}
		if !s.once(name) {
			continue
		}
		if ok, end := s.showEqual(x, y, p.gen); ok || end != nil {
			return true, end
		}
	}
	return false, nil
}

// oneMore writes b as the list a with one more element, as a loop goes from xs[:i] to
// xs[:i + 1], if it is that and nothing says so yet.
func (s *search) oneMore(a *kernel.Term, as []piece, b *kernel.Term, bs []piece) *kernel.Term {
	if as == nil || len(bs) == 0 {
		return nil
	}
	size := kernel.Num(0)
	for _, p := range as {
		size = simplify(kernel.Add(size, s.sizeOf(p)))
	}
	all := size
	for i, p := range bs {
		if i == 0 {
			all = kernel.Num(0)
		}
		all = simplify(kernel.Add(all, s.sizeOf(p)))
	}
	if by := kernel.Constant(kernel.Sub(all, size)); by == nil || by.Cmp(big.NewInt(1)) != 0 {
		return nil
	}
	for _, m := range s.eq.group(s.eq.rootOf(b)) {
		if m.Op == kernel.OpPush && s.eq.find(m.Args[0]) == s.eq.find(a) {
			return nil
		}
	}
	if !s.samePieces(s.part(bs, kernel.Num(0), size), as) {
		return nil
	}
	last := bs[len(bs)-1]
	x := last.one
	if x == nil {
		x = kernel.At(last.list, simplify(kernel.Sub(last.to, kernel.Num(1))))
	}
	return kernel.Push(a, x)
}

func (s *search) composed(t *kernel.Term) bool {
	return slices.ContainsFunc(s.eq.group(s.eq.rootOf(t)), func(m *kernel.Term) bool {
		return m.Op == kernel.OpPush || m.Op == kernel.OpConcat || m.Op == kernel.OpSlice || m.Op == kernel.OpSet
	})
}

// byTag finds values that are known to be of a variant without fields, and shows that they are
// that one, since what a call gives for it is only known of its name.
func (s *search) byTag() (added bool, end *result) {
	if s.bare || s.lone {
		return false, nil
	}
	for _, k := range s.terms[:len(s.terms):len(s.terms)] {
		if k.t.Op != kernel.OpTag || s.env.Data[k.t.Args[0].Sort] == nil {
			continue
		}
		x, tag := k.t.Args[0], kernel.Constant(s.known(k.t))
		if tag == nil || slices.ContainsFunc(s.eq.group(s.eq.rootOf(x)), func(m *kernel.Term) bool { return m.Op == kernel.OpCon }) {
			continue
		}
		variants := s.env.Data[x.Sort].Variants
		if !tag.IsInt64() || tag.Int64() < 0 || tag.Int64() >= int64(len(variants)) || len(variants[tag.Int64()].Fields) > 0 {
			continue
		}
		if !s.once(fmt.Sprintf("tag:%d", x.Key())) {
			continue
		}
		if ok, end := s.showEqual(x, kernel.Con(x.Sort, int(tag.Int64())), k.gen); ok || end != nil {
			return true, end
		}
	}
	return false, nil
}

// madeAgain finds calls that are said to differ, though the one is only given a value where the
// other is given what is put together from all the fields of that value again, as after a match
// that took it apart. It shows that these two are one, of which nothing else tells. Most claims
// are proved without that, and sooner, so a search only notes it unless it is there for this.
func (s *search) madeAgain() (added bool, end *result) {
	if s.bare || s.lone || s.sawAgain && !s.again {
		return false, nil
	}
	if !s.again { // a look that finds nothing leaves the others what they may spend
		looks, work := s.looks, s.arith.work
		defer func() { s.looks, s.arith.work = looks, work }()
	}
	calls := func(t *kernel.Term) (out []*kernel.Term) {
		for t.Op == kernel.OpIte {
			switch {
			case s.refuted(t.Args[0]):
				t = t.Args[2]
			case s.refuted(s.not(t.Args[0])):
				t = t.Args[1]
			default:
				return nil
			}
		}
		for _, m := range s.eq.group(s.eq.rootOf(t)) {
			if m.Op == kernel.OpApp && len(m.Args) > 0 {
				out = append(out, m)
			}
		}
		return out
	}
	for _, id := range s.differ[:len(s.differ):len(s.differ)] {
		sides := s.scope[id].Args[0].Args
		for _, x := range calls(sides[0]) {
			for _, y := range calls(sides[1]) {
				if x.Name != y.Name || s.eq.find(x) == s.eq.find(y) {
					continue
				}
				again, only := s.onlyMadeAgain(x, y)
				if !only {
					continue
				}
				if s.sawAgain = true; !s.again {
					return false, nil
				}
				if !s.once(fmt.Sprintf("again:%d:%d", x.Key(), y.Key())) {
					continue
				}
				for _, both := range again {
					if ok, end := s.showEqual(both[0], both[1], s.gens[id]); end != nil {
						return true, end
					} else if ok {
						added = true
					}
				}
				if added {
					return true, nil
				}
			}
		}
	}
	return false, nil
}

// onlyMadeAgain says whether a and b, which are calls or values of one case, differ only in values
// of which the one is put together again from the other, and gives these. They may stand within
// other values.
func (s *search) onlyMadeAgain(a, b *kernel.Term) (again [][2]*kernel.Term, only bool) {
	for i, x := range a.Args {
		y := b.Args[i]
		switch {
		case s.eq.find(x) == s.eq.find(y):
		case s.isWholeOf(x, y), s.isWholeOf(y, x):
			again = append(again, [2]*kernel.Term{x, y})
		case x.Op == kernel.OpCon && y.Op == kernel.OpCon && x.Variant == y.Variant && x.Sort == y.Sort:
			within, only := s.onlyMadeAgain(x, y)
			if !only {
				return nil, false
			}
			again = append(again, within...)
		default:
			return nil, false
		}
	}
	return again, true
}

// isWholeOf says that t is put together from all the fields of x.
func (s *search) isWholeOf(t, x *kernel.Term) bool {
	return slices.ContainsFunc(s.eq.group(s.eq.rootOf(t)), func(m *kernel.Term) bool {
		if m.Op != kernel.OpCon || len(m.Args) == 0 {
			return false
		}
		of := s.takenFrom(m)
		return of != nil && s.eq.find(of) == s.eq.find(x)
	})
}

// takenFrom gives the value that has each argument of the constructor t in the field of the
// same place, and is known to be of that variant, or has no other, or nil.
func (s *search) takenFrom(t *kernel.Term) *kernel.Term {
	for _, m := range s.eq.group(s.eq.rootOf(t.Args[0])) {
		if m.Op != kernel.OpField || m.Variant != t.Variant || m.Index != 0 || m.Args[0].Sort != t.Sort {
			continue
		}
		x := m.Args[0]
		if tag := kernel.Constant(s.known(kernel.Tag(x))); len(s.env.Data[t.Sort].Variants) > 1 && (tag == nil || !tag.IsInt64() || tag.Int64() != int64(t.Variant)) {
			continue
		}
		same := true
		for i, a := range t.Args {
			same = same && s.eq.find(kernel.Field(x, t.Variant, i, a.Sort)) == s.eq.find(a)
		}
		if same {
			return x
		}
	}
	return nil
}

// showEqual shows it of two values by their elements or fields.
func (s *search) showEqual(a, b *kernel.Term, gen int) (bool, *result) {
	return s.show(kernel.Eq(a, b), gen, func(first int, not *kernel.Term) *result {
		left := s.budget
		most := alikeEffort
		if s.written {
			most = writtenEffort
		}
		s.budget = min(left, most)
		left -= s.budget
		was := *s
		if s.written {
			s.limit = maxGeneration
		}
		s.folded, s.outward, s.goal, s.alls, s.ors, s.helping, s.thorough, s.bare, s.written = true, false, nil, nil, nil, false, false, true, false
		other := s.branch(func() *result { return s.add(first+1, not, 0) })
		s.folded, s.outward, s.goal, s.alls, s.ors, s.helping, s.thorough, s.bare, s.written = was.folded, was.outward, was.goal, was.alls, was.ors, was.helping, was.thorough, was.bare, was.written
		s.limit = was.limit
		s.budget += left
		return other
	})
}

// show proves a claim on the way and goes on with it, or is nothing if by finds no proof. That
// begins with the facts from first on, of which the second is that the claim is wrong.
func (s *search) show(claim *kernel.Term, gen int, by func(first int, not *kernel.Term) *result) (bool, *result) {
	k, w := kernel.Var("#alike", kernel.Int), kernel.Var(s.unused("alike"), kernel.Int)
	step := &kernel.Step{Rule: kernel.Least, Terms: []*kernel.Term{kernel.Forall(k, claim), w}}
	branches, err := kernel.Apply(s.env, s.scope, step)
	if err != nil {
		panic(Invalid{err})
	}
	step.Out = s.next
	first := step.Out + len(branches[0])
	s.next = first + len(branches[1])
	s.matched = true
	other := by(first, branches[1][1])
	if other == nil {
		return false, nil
	}
	for i := range branches[1] {
		delete(other.uses, first+i)
	}
	s.steps = append(s.steps, pending{step, len(branches[0]), other})
	if r := s.add(step.Out, branches[0][0], gen); r != nil {
		return true, r
	}
	id := s.byKey[branches[0][0].Key()] // it may have been known, by another number
	return true, s.take(&kernel.Step{Rule: kernel.Inst, Hyps: []int{id}, Terms: []*kernel.Term{kernel.Num(0)}}, gen)
}

// showAlone shows a claim that holds whatever else is known. It looks into no calls but those
// that the claim is put together from, unless the lemmas of m say more of them.
func (s *search) showAlone(claim *kernel.Term, gen int, m mode, most int) (bool, *result) {
	proof, known := s.alone[claim.Key()]
	if !known {
		n := newNotes(s.said)
		n.lone = true
		var used int
		proof, _, _, used = attempt(s.env, kernel.Sequent{Goal: claim}, n, try{m, 1, min(s.budget, most), 0, false})
		s.budget -= used
		s.alone[claim.Key()] = proof
	}
	return s.takeAlone(claim, proof, gen)
}

// showLaw shows a law of lists. It is the same proof for each claim, and counts as if it was looked
// for each time.
func (s *search) showLaw(law *kernel.Term, gen int) (bool, *result) {
	of, known := s.ofAllLists[law.Key()]
	if !known {
		n := newNotes(s.said)
		n.lone = true
		of.proof, _, _, of.took = attempt(s.env, kernel.Sequent{Goal: law}, n, try{folded, 1, lawEffort, 0, false})
		s.ofAllLists[law.Key()] = of
	}
	if _, asked := s.alone[law.Key()]; !asked {
		s.budget -= of.took
		s.alone[law.Key()] = of.proof
	}
	return s.takeAlone(law, of.proof, gen)
}

// takeAlone goes on with a claim that was shown alone, or is nothing if there is no proof.
func (s *search) takeAlone(claim *kernel.Term, proof *kernel.Step, gen int) (bool, *result) {
	if proof == nil {
		return false, nil
	}
	return s.show(claim, gen, func(first int, _ *kernel.Term) *result {
		from, most := s.next, 0
		p := renumbered(proof, func(id int) int {
			most = max(most, id)
			if id == 0 {
				return first + 1
			}
			return from + id
		})
		s.next += most + 1
		return &result{p, map[int]bool{}}
	})
}

// unused names a value that nothing known speaks of. A proof that is made alone becomes a part of
// another one, whose values have names too.
func (s *search) unused(kind string) string {
	if s.lone {
		kind = "lone " + kind
	}
	return fmt.Sprintf("%s!%d", kind, s.next)
}

// renumbered gives a proof with other numbers for its facts.
func renumbered(p *kernel.Step, to func(int) int) *kernel.Step {
	out := *p
	out.Out = to(p.Out)
	out.Hyps = slices.Clone(p.Hyps)
	for i, h := range p.Hyps {
		if h >= 0 {
			out.Hyps[i] = to(h)
		}
	}
	out.Coefs = slices.Clone(p.Coefs)
	for i := range p.Coefs {
		out.Coefs[i].Hyp = to(p.Coefs[i].Hyp)
	}
	out.Next = nil
	for _, n := range p.Next {
		out.Next = append(out.Next, renumbered(n, to))
	}
	return &out
}

// byParts finds calls of defs that say something of all elements of a list, or of any, where
// the list has one more element than another or is two lists together, and shows what the def
// says of the parts. Whoever fills a list in a loop needs just that.
func (s *search) byParts() (added bool, end *result) {
	if s.bare || s.lone {
		return false, nil
	}
	for _, k := range s.terms[:len(s.terms):len(s.terms)] {
		if k.t.Op != kernel.OpApp || k.t.Sort != kernel.Bool || k.gen > s.limit {
			continue
		}
		q := s.quantified(k.t)
		if q == nil {
			continue
		}
		for _, m := range s.eq.group(s.eq.rootOf(k.t.Args[q.arg])) {
			if m.Op != kernel.OpPush && m.Op != kernel.OpConcat || s.whole(m) {
				continue
			}
			if !s.once(fmt.Sprintf("parts:%d:%d", k.t.Key(), m.Key())) {
				continue
			}
			if s.spent() {
				return false, nil
			}
			with := func(l *kernel.Term) *kernel.Term {
				args := slices.Clone(k.t.Args)
				args[q.arg] = l
				return kernel.App(k.t.Name, k.t.Sort, args...)
			}
			longer, first := with(m), with(m.Args[0])
			var second *kernel.Term
			if m.Op == kernel.OpPush {
				second = q.of(m.Args[1])
			} else {
				second = with(m.Args[1])
			}
			says := kernel.And(first, second)
			if q.any {
				says = kernel.Or(first, second)
			}
			if ok, end := s.showAlone(kernel.Iff(longer, says), k.gen, folded, partsEffort); ok || end != nil {
				return true, end
			}
		}
	}
	return false, nil
}

// quantified is what a call says of all elements of the list at arg, or of any.
type quantified struct {
	arg int
	any bool
	of  func(x *kernel.Term) *kernel.Term
}

func (s *search) quantified(t *kernel.Term) *quantified {
	d := s.env.Defs[t.Name]
	if d == nil || d.Body == nil {
		return nil
	}
	body, some := d.Body, false
	if body.Op == kernel.OpNot {
		body, some = body.Args[0], true
	}
	if body.Op != kernel.OpForall || body.Args[1].Op != kernel.OpOr {
		return nil
	}
	v := body.Args[0]
	for i, p := range d.Params {
		if p.Sort.Elem() == "" {
			continue
		}
		in := map[int]bool{
			kernel.Not(kernel.Le(kernel.Num(0), v)).Key(): true, kernel.Not(kernel.Lt(v, kernel.Len(p))).Key(): true,
		}
		var claim []*kernel.Term
		for _, a := range body.Args[1].Args {
			if !in[a.Key()] {
				claim = append(claim, a)
			}
		}
		if len(claim)+len(in) != len(body.Args[1].Args) {
			continue
		}
		read, x := kernel.At(p, v), kernel.Var("x'each", p.Sort.Elem())
		each := instead(kernel.Or(claim...), read.Key(), x)
		if len(claim) == 1 {
			each = each.Args[0]
		}
		if free := each.Free(); free[p.Name] || free[v.Name] {
			continue
		}
		if some {
			each = kernel.Not(each)
		}
		return &quantified{i, some, func(y *kernel.Term) *kernel.Term {
			at := map[string]*kernel.Term{x.Name: y}
			for j, q := range d.Params {
				at[q.Name] = t.Args[j]
			}
			return each.Subst(at)
		}}
	}
	return nil
}

// instead puts x in the place of a term.
func instead(t *kernel.Term, key int, x *kernel.Term) *kernel.Term {
	if t.Key() == key {
		return x
	}
	if len(t.Args) == 0 {
		return t
	}
	if t.Op == kernel.OpForall {
		return kernel.Forall(t.Args[0], instead(t.Args[1], key, x))
	}
	args := make([]*kernel.Term, len(t.Args))
	for i, a := range t.Args {
		args[i] = instead(a, key, x)
	}
	return &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Variant: t.Variant, Index: t.Index, Args: args}
}

// ofPart finds what to say a claim about all of for a call with another list, where the call
// that it speaks of has a list that this one is put together from: a loop that changes the
// last element of a list knows of it what holds of the list before.
func (s *search) ofPart(all *kernel.Term, terms []known) (out []known) {
	bound := all.Args[0].Name
	var calls []*kernel.Term
	var visit func(t *kernel.Term)
	visit = func(t *kernel.Term) {
		if !t.Free()[bound] {
			return
		}
		if t.Op == kernel.OpApp {
			calls = append(calls, t)
		}
		for _, a := range t.Args {
			visit(a)
		}
	}
	visit(all.Args[1])
	for _, p := range calls {
		for _, k := range terms {
			if w := s.matchPart(p, k.t, bound); w != nil {
				out = append(out, known{w, k.gen})
			}
		}
	}
	return out
}

func (s *search) matchPart(p, t *kernel.Term, bound string) (found *kernel.Term) {
	if t.Op != kernel.OpApp || p.Name != t.Name || p.Sort != t.Sort {
		return nil
	}
	s.looks++
	for i, a := range p.Args {
		b := t.Args[i]
		if a.Free()[bound] {
			if a.Sort != kernel.Int {
				return nil
			}
			w := s.solve(a, b, bound)
			if w == nil || found != nil && found.Key() != w.Key() {
				return nil
			}
			found = w
		} else if !s.same(a, b) && !(a.Sort.Elem() != "" && s.madeFrom(b, s.eq.find(a), mostJoined)) {
			return nil
		}
	}
	return found
}

// madeFrom says that a list is put together from another one, or from parts of it.
func (s *search) madeFrom(t *kernel.Term, from, deep int) bool {
	if s.eq.find(t) == from {
		return true
	}
	if deep == 0 {
		return false
	}
	for _, m := range s.eq.group(s.eq.rootOf(t)) {
		s.looks++
		switch m.Op {
		case kernel.OpPush, kernel.OpSet, kernel.OpSlice:
			if s.madeFrom(m.Args[0], from, deep-1) {
				return true
			}
		case kernel.OpConcat:
			if s.madeFrom(m.Args[0], from, deep-1) || s.madeFrom(m.Args[1], from, deep-1) {
				return true
			}
		}
	}
	return false
}
