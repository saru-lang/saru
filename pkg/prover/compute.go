package prover

import (
	"fmt"
	"math/big"

	"github.com/saru-lang/saru/pkg/kernel"
)

// longList is how many parts the value of a list may have for it to be
// worth writing out.
const longList = 100

// fewSteps are what the first look at a claim spends on one term.
const fewSteps = 1 << 14

// computed is what became of a term: the fact that says its value, or how many
// steps were too few.
type computed struct {
	fact  *kernel.Term
	tried int
	took  int
}

// stepsPerEffort is how many steps of a computation cost as much as one unit of
// effort.
const stepsPerEffort = 256

// fact gives what the kernel computes a term without variables to be, or nil.
func (s *search) fact(t *kernel.Term) *kernel.Term {
	if len(t.Free()) > 0 {
		return nil
	}
	f := s.value(t)
	if f == nil && !s.patient {
		s.held = true // more steps might do
	}
	return f
}

// value pays for what it asks for, but never more than a part of what is left:
// a claim about a large table is often proved as soon as that is computed. It
// also pays for what another claim has computed, so that a search takes the
// same course in every run.
func (s *search) value(t *kernel.Term) *kernel.Term {
	steps := fewSteps
	if s.patient {
		steps = kernel.MaxSteps
	}
	pay := func(c computed) *kernel.Term {
		if s.first(valued, t.Key(), 0) {
			s.budget -= min(min(c.took, steps)/stepsPerEffort, max(s.budget, 0)/4)
		}
		if c.took > steps {
			return nil // another try had more patience
		}
		return c.fact
	}
	if s.env.Computed != nil {
		if c, ok := s.env.Computed.Load(t.Key()); ok && (c.(computed).fact != nil || c.(computed).tried >= steps) {
			return pay(c.(computed))
		}
	}
	f, took, err := kernel.Value(s.env, t, steps)
	if f != nil {
		f.Settle()
	}
	c := computed{f, steps, took}
	if s.env.Computed != nil && (err == nil || err == kernel.ErrLarge) {
		s.env.Computed.Store(t.Key(), c)
	}
	return pay(c)
}

// compute learns the value of a term that has no variables, so that nothing
// has to be known of its parts. It says no if there is none to learn.
func (s *search) compute(t *kernel.Term, gen int) (done bool, end *result) {
	switch t.Op {
	case kernel.OpNum, kernel.OpAdd, kernel.OpMul, kernel.OpEmpty, kernel.OpPush, kernel.OpCon, kernel.OpVar:
		return false, nil
	}
	f := s.fact(t)
	if f == nil || long(f, t) {
		return false, nil
	}
	s.computed[t.Key()] = true
	s.undo = append(s.undo, func() { delete(s.computed, t.Key()) })
	if r := s.see(t, gen); r != nil {
		return true, r
	}
	return true, s.take(&kernel.Step{Rule: kernel.Compute, Terms: []*kernel.Term{t}}, gen)
}

// settle decides a fact without variables. It says no if the fact has more to
// tell: what a term is equal to, or what holds for all numbers and so for those
// that come up later.
func (s *search) settle(f *kernel.Term, gen int) (done bool, end *result) {
	if len(f.Free()) > 0 {
		return false, nil
	}
	t := f
	if f.Op == kernel.OpNot {
		t = f.Args[0]
	}
	v := s.fact(t)
	if v == nil {
		return false, nil
	}
	if (v.Key() == t.Key()) != (f == t) {
		return true, s.take(&kernel.Step{Rule: kernel.Compute, Terms: []*kernel.Term{t}}, gen)
	}
	return f.Op != kernel.OpEq && f.Op != kernel.OpForall, nil
}

// long says that the value of t is a list too long to look at in passing.
func long(f, t *kernel.Term) bool {
	return t.Sort != kernel.Int && t.Sort != kernel.Bool && size(f.Args[1]) > longList
}

func size(t *kernel.Term) int {
	n := 1
	for _, a := range t.Args {
		n += size(a)
	}
	return n
}

// amount gives the number that a sum comes to, if its parts are known.
func (s *search) amount(t *kernel.Term) *kernel.Term {
	p := t.Poly()
	sum := new(big.Int).Set(p.Const)
	for _, x := range p.Parts {
		n := s.eq.rootOf(x.Atom)
		if n.Op != kernel.OpNum {
			return nil
		}
		sum.Add(sum, new(big.Int).Mul(x.By, n.Num))
	}
	return kernel.BigNum(sum)
}

// concrete puts what is known to equal the arguments of a call in their place,
// if the value of the call can then be computed. It says whether that is so.
func (s *search) concrete(k known, try maker) (known bool, end *result) {
	t := k.t
	if len(t.Free()) == 0 {
		return false, nil
	}
	args := make([]*kernel.Term, len(t.Args))
	for i, a := range t.Args {
		if len(a.Free()) == 0 {
			args[i] = a
			continue
		}
		for _, m := range s.eq.group(s.eq.rootOf(a)) {
			if len(m.Free()) == 0 {
				args[i] = m
				break
			}
		}
		if args[i] == nil && a.Sort == kernel.Int {
			args[i] = s.amount(a)
		}
		if args[i] == nil {
			return false, nil
		}
	}
	u := &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Args: args, Variant: t.Variant, Index: t.Index}
	name := fmt.Sprintf("concrete:%d:%d", t.Key(), u.Key())
	if s.lemmas[name] {
		return true, nil
	}
	if s.fact(u) == nil {
		return false, nil
	}
	if u.Key() == t.Key() {
		return true, try(name, k.gen, &kernel.Step{Rule: kernel.Compute, Terms: []*kernel.Term{u}})
	}
	hyps := make([]int, len(args))
	for i, a := range args {
		hyps[i] = -1
		if a.Key() == t.Args[i].Key() || s.eq.find(a) != s.eq.find(t.Args[i]) {
			continue // the arithmetic knows
		}
		id, r := s.equate(t.Args[i], a, k.gen)
		if r != nil {
			return true, r
		}
		hyps[i] = id
	}
	return true, try(name, k.gen, &kernel.Step{Rule: kernel.Congruence, Hyps: hyps, Terms: []*kernel.Term{t, u}})
}

// fewRounds is how often a call may repeat itself that is worked out although
// some of its arguments are not known.
const fewRounds = 8

// computable says that a call can be worked out, however deep its recursion
// goes: all its arguments are numbers, or one of them is that counts a few
// rounds, so that no condition of this round is left open.
func (s *search) computable(t *kernel.Term) bool {
	if ground(t) {
		return true
	}
	few := false
	for _, a := range t.Args {
		n := kernel.Constant(a)
		few = few || n != nil && n.Sign() >= 0 && n.IsInt64() && n.Int64() <= fewRounds
	}
	if !few {
		return false
	}
	is, known := s.counts[t.Key()]
	if !known {
		is = repeats(s.env.Defs[t.Name].Body, t.Name) && !undecided(s.round(t))
		s.counts[t.Key()] = is
	}
	return is
}

// recurs says whether a def calls itself.
func (s *search) recurs(name string) bool {
	is, known := s.loops[name]
	if !known {
		is = s.env.Defs[name] != nil && s.env.Defs[name].Body != nil && repeats(s.env.Defs[name].Body, name)
		s.loops[name] = is
	}
	return is
}

// repeats says whether a call of name is in t.
func repeats(t *kernel.Term, name string) bool {
	if t.Op == kernel.OpApp && t.Name == name {
		return true
	}
	for _, a := range t.Args {
		if repeats(a, name) {
			return true
		}
	}
	return false
}

// round gives what a call is by its definition, with all worked out that can be.
func (s *search) round(call *kernel.Term) *kernel.Term {
	def := s.env.Defs[call.Name]
	args := map[string]*kernel.Term{}
	for i, p := range def.Params {
		args[p.Name] = call.Args[i]
	}
	return kernel.Reduce(def.Body.Subst(args))
}

// follow marks the calls that the value of one depends on, so that they are
// unfolded without counting against the depth limit. It gives up when a
// condition cannot be decided, because the recursion may then never end.
func (s *search) follow(call *kernel.Term) {
	body := s.round(call)
	if undecided(body) {
		return
	}
	var visit func(t *kernel.Term)
	visit = func(t *kernel.Term) {
		if key := t.Key(); t.Op == kernel.OpApp && (ground(t) || t.Name == call.Name && s.computable(t)) && !s.needed[key] {
			s.needed[key] = true
			s.undo = append(s.undo, func() { delete(s.needed, key) })
		}
		for _, a := range t.Args {
			visit(a)
		}
	}
	visit(body)
}

func undecided(t *kernel.Term) bool {
	switch t.Op {
	case kernel.OpIte, kernel.OpAnd, kernel.OpOr, kernel.OpForall:
		return true
	}
	for _, a := range t.Args {
		if undecided(a) {
			return true
		}
	}
	return false
}

func ground(t *kernel.Term) bool {
	for _, a := range t.Args {
		if kernel.Constant(a) == nil {
			return false
		}
	}
	return true
}
