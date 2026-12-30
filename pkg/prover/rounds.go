package prover

import (
	"fmt"

	"github.com/saru-lang/saru/pkg/kernel"
)

// rounds says how a def counts: it gives base when its first argument is at most
// low, and otherwise adds something to what it gives for one less. Each sum and
// each list made with for is such a def.
type rounds struct {
	// low is the place of the parameter that the count begins at, or 0 where it
	// begins at 0.
	low  int
	base *kernel.Term
}

// counting gives how a def counts, or nil if it does not.
func (s *search) counting(name string) *rounds {
	r, ok := s.rounds[name]
	if !ok {
		r = countingOf(s.env.Defs[name])
		s.rounds[name] = r
	}
	return r
}

func countingOf(d *kernel.Def) *rounds {
	if d == nil || d.Body == nil || d.Body.Op != kernel.OpIte || len(d.Params) == 0 || d.Params[0].Sort != kernel.Int {
		return nil
	}
	ends, base, more := d.Body.Args[0], d.Body.Args[1], d.Body.Args[2]
	if ends.Op == kernel.OpOr {
		ends = ends.Args[0] // the others say that there are more rounds than elements
	}
	n := d.Params[0]
	if ends.Op != kernel.OpLe || ends.Args[0].Key() != n.Key() || len(base.Free()) > 0 {
		return nil
	}
	r := &rounds{base: base}
	if low := ends.Args[1]; low.Op != kernel.OpNum || low.Num.Sign() != 0 {
		for i, p := range d.Params[1:] {
			if p.Key() == low.Key() {
				r.low = i + 1
			}
		}
		if r.low == 0 {
			return nil
		}
	}
	args := append([]*kernel.Term{kernel.Sub(n, kernel.Num(1))}, d.Params[1:]...)
	before := kernel.App(d.Name, d.Sort, args...).Key()
	calls, others := false, false
	seen := map[*kernel.Term]bool{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if seen[t] {
			return
		}
		seen[t] = true
		if t.Op == kernel.OpApp && t.Name == d.Name {
			calls, others = calls || t.Key() == before, others || t.Key() != before
		}
		for _, a := range t.Args {
			in(a)
		}
	}
	if in(more); !calls || others {
		return nil
	}
	return r
}

// begins gives the number at which a call of a def that counts begins.
func (r *rounds) begins(call *kernel.Term) *kernel.Term {
	if r.low == 0 {
		return kernel.Num(0)
	}
	return call.Args[r.low]
}

// after gives the call for so many rounds.
func (r *rounds) after(call, n *kernel.Term) *kernel.Term {
	args := append([]*kernel.Term{simplify(kernel.Add(r.begins(call), n))}, call.Args[1:]...)
	return kernel.App(call.Name, call.Sort, args...)
}

// agreementEffort bounds what one try costs to show that two calls agree, and
// agreementTries how often a search fails at the same two, of which each branch
// could try again.
const (
	agreementEffort = 6000
	agreementTries  = 2
)

// agreements shows that two calls of defs that count are equal because each
// round adds the same to both, such as two sums whose terms are equal. Unless
// all is set, it looks only at calls that are said to differ. The tries with the
// lowest limit, which find most proofs, do without it.
func (s *search) agreements(all bool) (added bool, end *result) {
	var calls []known
	for _, k := range s.terms {
		if k.t.Op == kernel.OpApp && s.counting(k.t.Name) != nil && !s.deep(k.gen) {
			calls = append(calls, k)
		}
	}
	if len(calls) < 2 {
		return false, nil
	}
	if s.limit < 2 {
		s.held = true
		return false, nil
	}
	sides := map[[2]int]bool{}
	for _, id := range s.differ {
		e := s.scope[id].Args[0]
		x, y := s.eq.find(e.Args[0]), s.eq.find(e.Args[1])
		sides[[2]int{x, y}], sides[[2]int{y, x}] = true, true
	}
	for i, a := range calls {
		for _, b := range calls[i+1:] {
			x, y := s.eq.find(a.t), s.eq.find(b.t)
			if x == y || !all && !sides[[2]int{x, y}] || !s.level(a.t, b.t) {
				continue
			}
			if ok, end := s.agree(a, b); ok || end != nil {
				return true, end
			}
		}
	}
	return false, nil
}

// level says that two calls count as many rounds in the same way.
func (s *search) level(a, b *kernel.Term) bool {
	p, q := s.counting(a.Name), s.counting(b.Name)
	if a.Sort == kernel.Bool || a.Sort != b.Sort || p.base.Key() != q.base.Key() {
		return false
	}
	x, y := kernel.Sub(a.Args[0], p.begins(a)), kernel.Sub(b.Args[0], q.begins(b))
	if x.Key() == y.Key() {
		return true
	}
	e := s.bound(kernel.Eq(x, y))
	return e != nil && (s.written && !s.arith.feasible || s.arith.holds(e)) && s.refuted(kernel.Lt(x, y)) && s.refuted(kernel.Lt(y, x))
}

// agree shows by induction that two calls give the same after each round. It
// looks at the first round after which they do not, before which they did.
func (s *search) agree(a, b known) (bool, *result) {
	p, q := s.counting(a.t.Name), s.counting(b.t.Name)
	zero := kernel.Num(0)
	pair := [2]int{p.after(a.t, zero).Key(), q.after(b.t, zero).Key()}
	if s.written { // more may be known when it is asked again
		if !s.once(fmt.Sprintf("agree:%d:%d:%d:%d", pair[0], pair[1], len(s.later), s.stage)) {
			return false, nil
		}
	} else if s.apart[pair] == agreementTries || !s.first(agreed, pair[0], pair[1]) {
		return false, nil
	}
	gen := max(a.gen, b.gen)
	n := simplify(kernel.Sub(a.t.Args[0], p.begins(a.t)))
	k, w := kernel.Var("#round", kernel.Int), kernel.Var(s.unused("round"), kernel.Int)
	same := func(at *kernel.Term) *kernel.Term { return kernel.Eq(p.after(a.t, at), q.after(b.t, at)) }
	step := &kernel.Step{Rule: kernel.Least, Terms: []*kernel.Term{kernel.Forall(k, kernel.Or(kernel.Lt(n, k), same(k))), w}}
	branches, err := kernel.Apply(s.env, s.scope, step)
	if err != nil {
		panic(Invalid{err})
	}
	step.Out = s.next
	first := step.Out + len(branches[0])
	s.next = first + len(branches[1])

	begin := func() *result {
		for i, f := range branches[1] {
			if r := s.add(first+i, f, gen); r != nil {
				return r
			}
		}
		last := simplify(kernel.Sub(w, kernel.Num(1)))
		for _, x := range []*kernel.Step{
			{Rule: kernel.Unfold, Terms: []*kernel.Term{p.after(a.t, w)}},
			{Rule: kernel.Unfold, Terms: []*kernel.Term{q.after(b.t, w)}},
			{Rule: kernel.Inst, Hyps: []int{first + len(branches[1]) - 1}, Terms: []*kernel.Term{last}},
		} {
			if r := s.take(x, gen); r != nil {
				return r
			}
		}
		return nil
	}
	var other *result
	if s.written {
		other = s.roundByRule(begin, w, p.after(a.t, w), q.after(b.t, w))
	} else {
		left := s.budget
		s.budget = min(left, agreementEffort)
		left -= s.budget
		other = s.branch(begin)
		s.budget += left
	}
	if other == nil {
		s.apart[pair]++
		return false, nil
	}
	for i := range branches[1] {
		delete(other.uses, first+i)
	}
	s.steps = append(s.steps, pending{step, len(branches[0]), other})
	if r := s.add(step.Out, branches[0][0], gen); r != nil {
		return true, r
	}
	return true, s.take(&kernel.Step{Rule: kernel.Inst, Hyps: []int{step.Out}, Terms: []*kernel.Term{n}}, gen)
}

// roundMost is how many steps the rules may take to show that one round adds the same to two calls.
const roundMost = 4000

// roundByRule closes the branch of the round w, after which two calls would differ for the first
// time, by the rules for steps that are written out. Before the first round both are what they begin
// with. What the round adds is what the claim is about there, so it is known of each element that it
// reads what is known of all, and each if in it is shown in cases.
func (s *search) roundByRule(begin func() *result, w *kernel.Term, calls ...*kernel.Term) *result {
	most, was := s.most, s.inCase
	s.most, s.inCase = min(most, s.worked()+roundMost), true
	defer func() { s.most, s.inCase = most, was }()
	return s.aside(func() *result {
		for _, c := range calls {
			s.claims(c)
			s.speaks(s.env.Defs[c.Name].Body.Subst(argumentsOf(s.env.Defs[c.Name], c)))
		}
		if r := begin(); r != nil {
			return r
		}
		if r := s.take(&kernel.Step{Rule: kernel.Decide, Terms: []*kernel.Term{w, kernel.Num(0)}}, 0); r != nil {
			return r
		}
		return s.split(s.ors[len(s.ors)-1])
	})
}

func argumentsOf(d *kernel.Def, call *kernel.Term) map[string]*kernel.Term {
	at := map[string]*kernel.Term{}
	for i, p := range d.Params {
		at[p.Name] = call.Args[i]
	}
	return at
}

// agreeByRule shows that two sums, or two lists made with for, are equal which the claim says are, or
// which it speaks of, where each round adds the same to both.
func (s *search) agreeByRule() (added bool, end *result) {
	if s.tooLong() {
		return false, nil
	}
	var calls []known
	for _, k := range s.terms {
		if k.t.Op == kernel.OpApp && k.t.Sort != kernel.Bool && s.counting(k.t.Name) != nil && (s.goal[k.t.Key()] || len(s.eq.foes[s.eq.find(k.t)]) > 0) {
			calls = append(calls, k)
		}
	}
	for i, a := range calls {
		for _, b := range calls[i+1:] {
			if a.t.Sort != b.t.Sort || s.eq.find(a.t) == s.eq.find(b.t) || !s.differs(a.t, b.t) && !(s.goal[a.t.Key()] && s.goal[b.t.Key()]) || !s.level(a.t, b.t) {
				continue
			}
			if ok, end := s.agree(a, b); ok || end != nil {
				return true, end
			}
		}
	}
	return false, nil
}
