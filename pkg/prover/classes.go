package prover

import (
	"fmt"
	"slices"
	"strconv"

	"github.com/saru-lang/saru/pkg/kernel"
)

// classes groups terms known to be equal. For each member the search holds a
// proved fact that it equals its class's representative.
type classes struct {
	rep     map[int]*kernel.Term
	members map[int][]*kernel.Term
	users   map[int][]known
	// foes has the facts that say of a member of a class that it differs from something.
	foes    map[int][]int
	signed  map[string]*kernel.Term
	joining map[[2]int]bool
}

func newClasses() *classes {
	return &classes{map[int]*kernel.Term{}, map[int][]*kernel.Term{}, map[int][]known{}, map[int][]int{}, map[string]*kernel.Term{}, map[[2]int]bool{}}
}

func (c *classes) rootOf(t *kernel.Term) *kernel.Term {
	if r := c.rep[t.Key()]; r != nil {
		return r
	}
	return t
}

func (c *classes) find(t *kernel.Term) int { return c.rootOf(t).Key() }

func (c *classes) group(root *kernel.Term) []*kernel.Term {
	if m := c.members[root.Key()]; m != nil {
		return m
	}
	return []*kernel.Term{root}
}

func (c *classes) signature(t *kernel.Term) string {
	b := appendKind(nil, t)
	args := make([]int, len(t.Args))
	for i, a := range t.Args {
		args[i] = c.find(a)
	}
	if t.Op == kernel.OpMul {
		slices.Sort(args)
	}
	for _, a := range args {
		b = strconv.AppendInt(append(b, ','), int64(a), 10)
	}
	return string(b)
}

// appendKind writes all of a term but its arguments.
func appendKind(b []byte, t *kernel.Term) []byte {
	b = strconv.AppendInt(b, int64(t.Op), 10)
	b = append(append(b, ':'), t.Name...)
	b = append(append(b, ':'), t.Sort...)
	b = strconv.AppendInt(append(b, ':'), int64(t.Variant), 10)
	return strconv.AppendInt(append(b, ':'), int64(t.Index), 10)
}

// sign records t under its current signature and joins it with a term that
// already has the same one.
func (s *search) sign(t *kernel.Term, gen int) *result {
	if len(t.Args) == 0 {
		return nil
	}
	for _, a := range t.Args {
		k := s.eq.find(a)
		s.eq.users[k] = append(s.eq.users[k], known{t, gen})
		s.undo = append(s.undo, func() { s.eq.users[k] = s.eq.users[k][:len(s.eq.users[k])-1] })
	}
	return s.resign(t, gen)
}

func (s *search) resign(t *kernel.Term, gen int) *result {
	sig := s.eq.signature(t)
	u := s.eq.signed[sig]
	if u == nil {
		s.eq.signed[sig] = t
		s.undo = append(s.undo, func() { delete(s.eq.signed, sig) })
		return nil
	}
	if s.eq.find(u) == s.eq.find(t) {
		return nil
	}
	if t.Op == kernel.OpMul && s.eq.find(t.Args[0]) != s.eq.find(u.Args[0]) {
		u = kernel.Mul(u.Args[1], u.Args[0])
	}
	hyps := make([]int, len(t.Args))
	for i := range t.Args {
		hyps[i] = -1
		if t.Args[i].Key() == u.Args[i].Key() {
			continue
		}
		if t.Args[i].Sort == kernel.Bool {
			return nil
		}
		id, r := s.equate(t.Args[i], u.Args[i], gen)
		if r != nil {
			return r
		}
		hyps[i] = id
	}
	if !s.once(fmt.Sprintf("cc:%d:%d", t.Key(), u.Key())) {
		return nil
	}
	return s.take(&kernel.Step{Rule: kernel.Congruence, Hyps: hyps, Terms: []*kernel.Term{t, u}}, gen)
}

// equate derives a == b for two members of one class.
func (s *search) equate(a, b *kernel.Term, gen int) (int, *result) {
	if id, ok := s.byKey[kernel.Eq(a, b).Key()]; ok {
		return id, nil
	}
	return s.chain(a, s.eq.rootOf(a), b, gen)
}

func (s *search) chain(a, mid, b *kernel.Term, gen int) (int, *result) {
	goal := kernel.Eq(a, b).Key()
	if id, ok := s.byKey[goal]; ok {
		return id, nil
	}
	left, right := s.byKey[kernel.Eq(a, mid).Key()], s.byKey[kernel.Eq(mid, b).Key()]
	r := s.take(&kernel.Step{Rule: kernel.Chain, Hyps: []int{left, right}, Terms: []*kernel.Term{a, mid, b}}, gen)
	return s.byKey[goal], r
}

// relate updates the classes with a new equality or inequality.
func (s *search) relate(id int, f *kernel.Term, gen int) *result {
	if f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpEq {
		s.differ = append(s.differ, id)
		s.undo = append(s.undo, func() { s.differ = s.differ[:len(s.differ)-1] })
		for _, side := range f.Args[0].Args {
			k := s.eq.find(side)
			s.eq.foes[k] = append(s.eq.foes[k], id)
			s.undo = append(s.undo, func() { s.eq.foes[k] = s.eq.foes[k][:len(s.eq.foes[k])-1] })
		}
		return s.separate(id, gen)
	}
	if f.Op != kernel.OpEq {
		return nil
	}
	a, b := f.Args[0], f.Args[1]
	if a.Op == kernel.OpPush && b.Op == kernel.OpPush {
		if r := s.take(&kernel.Step{Rule: kernel.PushesMatch, Hyps: []int{id}}, gen); r != nil {
			return r
		}
	}
	ra, rb := s.eq.rootOf(a), s.eq.rootOf(b)
	if ra.Key() == rb.Key() {
		return nil
	}
	joining := [2]int{min(ra.Key(), rb.Key()), max(ra.Key(), rb.Key())}
	if s.eq.joining[joining] {
		return nil // this is one of the facts that the two are joined with
	}
	s.eq.joining[joining] = true
	defer delete(s.eq.joining, joining)
	if len(s.eq.group(ra)) < len(s.eq.group(rb)) || ra.Op != kernel.OpNum && rb.Op == kernel.OpNum {
		a, b, ra, rb = b, a, rb, ra
	}
	// The facts added here can join other classes, these two among them.
	moves := func() bool { return s.eq.rootOf(a).Key() != ra.Key() || s.eq.rootOf(b).Key() != rb.Key() }
	var facts []*kernel.Term
	for len(facts) < len(s.eq.group(rb)) && !moves() {
		m := s.eq.group(rb)[len(facts)]
		if m.Key() != b.Key() {
			if _, r := s.equate(m, b, gen); r != nil {
				return r
			}
			if _, r := s.chain(m, b, a, gen); r != nil {
				return r
			}
		}
		if a.Key() != ra.Key() {
			if _, r := s.chain(m, a, ra, gen); r != nil {
				return r
			}
		}
		facts = append(facts, m)
	}
	if moves() {
		delete(s.eq.joining, joining)
		return s.relate(id, f, gen)
	}
	oldA, oldB := s.eq.members[ra.Key()], s.eq.members[rb.Key()]
	// What is added behind a list is gone again before anything else is, so that no list that
	// somebody still has changes.
	joined := append(s.eq.group(ra), facts...)
	s.eq.members[ra.Key()] = joined
	delete(s.eq.members, rb.Key())
	for _, m := range facts {
		k := m.Key()
		old := s.eq.rep[k]
		s.eq.rep[k] = ra
		s.undo = append(s.undo, func() { s.eq.rep[k] = old })
	}
	usersA, usersB := s.eq.users[ra.Key()], s.eq.users[rb.Key()]
	s.eq.users[ra.Key()] = append(usersA, usersB...)
	foesA, foesB := s.eq.foes[ra.Key()], s.eq.foes[rb.Key()]
	s.eq.foes[ra.Key()] = append(foesA, foesB...)
	ka, kb := ra.Key(), rb.Key()
	s.undo = append(s.undo, func() {
		s.eq.members[ka], s.eq.members[kb] = oldA, oldB
		s.eq.users[ka], s.eq.foes[ka] = usersA, foesA
	})
	for _, u := range usersB {
		if r := s.resign(u.t, u.gen); r != nil {
			return r
		}
	}
	apart := s.differ
	if s.written { // the others count their steps, and look at more than they need in this order
		apart = foesB
	}
	for _, d := range apart[:len(apart):len(apart)] {
		if r := s.separate(d, gen); r != nil {
			return r
		}
	}
	if x, y := written(joined[:len(joined)-len(facts)]), written(facts); x != nil && y != nil {
		_, r := s.equate(x, y, gen) // two values written out are compared at once
		return r
	}
	return nil
}

// written gives a member of a class that has no variables, if there is one.
func written(ms []*kernel.Term) *kernel.Term {
	for _, m := range ms {
		if m.Sort != kernel.Int && len(m.Free()) == 0 {
			return m
		}
	}
	return nil
}

func (s *search) separate(id, gen int) *result {
	e := s.scope[id].Args[0]
	a, b := e.Args[0], e.Args[1]
	if a.Key() == b.Key() {
		return leaf(&kernel.Step{Rule: kernel.Contradiction, Hyps: []int{id}}, id)
	}
	if s.eq.find(a) != s.eq.find(b) {
		return nil
	}
	_, r := s.equate(a, b, gen)
	return r
}
