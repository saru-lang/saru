package verify

import (
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// question is a claim that follows a loop, with what is known where it is made.
type question struct {
	hyps []*kernel.Term
	goal *kernel.Term
}

// said is what the facts at a claim decide: which conditions hold, which case a value is, and
// what a value is made of that got its name after the loop.
type settled struct {
	true  map[int]bool
	cases map[int]*kernel.Term
	is    map[string]*kernel.Term
	// holds looks for a proof, if the facts do not have a condition as it stands.
	holds func(*kernel.Term) bool
}

func settledBy(hyps []*kernel.Term, known func(string) bool) *settled {
	s := &settled{true: map[int]bool{}, cases: map[int]*kernel.Term{}, is: map[string]*kernel.Term{}}
	for _, h := range hyps {
		for _, f := range truths(h) {
			s.true[f.Key()] = true
			if f.Op != kernel.OpEq {
				continue
			}
			for i, a := range f.Args {
				b := f.Args[1-i]
				if a.Op == kernel.OpTag && b.Op == kernel.OpNum {
					s.cases[a.Args[0].Key()] = b
				}
				if a.Op == kernel.OpVar && !known(a.Name) && s.is[a.Name] == nil && !b.Free()[a.Name] {
					s.is[a.Name] = b
				}
			}
		}
	}
	return s
}

// plainly gives a claim without the names that came after the loop, and without the choices that
// the facts decide.
func (s *settled) plainly(f *kernel.Term) *kernel.Term {
	for range 8 {
		m := map[string]*kernel.Term{}
		for n := range f.Free() {
			if s.is[n] != nil {
				m[n] = s.is[n]
			}
		}
		if len(m) == 0 {
			break
		}
		f = f.Subst(m)
	}
	return kernel.Reduce(s.chosen(kernel.Reduce(f), map[*kernel.Term]*kernel.Term{}))
}

func (s *settled) truth(c *kernel.Term) (yes, known bool) {
	if s.true[c.Key()] {
		return true, true
	}
	if s.true[kernel.Not(c).Key()] {
		return false, true
	}
	switch c.Op {
	case kernel.OpNot:
		yes, known = s.truth(c.Args[0])
		return !yes, known
	case kernel.OpEq:
		for i, a := range c.Args {
			if b := c.Args[1-i]; a.Op == kernel.OpTag && b.Op == kernel.OpNum {
				if is := s.cases[a.Args[0].Key()]; is != nil {
					return is.Num.Cmp(b.Num) == 0, true
				}
			}
		}
	case kernel.OpOr:
		all := true
		for _, a := range c.Args {
			yes, known := s.truth(a)
			if yes && known {
				return true, true
			}
			all = all && known
		}
		return false, all
	case kernel.OpAnd:
		all := true
		for _, a := range c.Args {
			yes, known := s.truth(a)
			if !yes && known {
				return false, true
			}
			all = all && known
		}
		return true, all
	}
	return false, false
}

func (s *settled) chosen(t *kernel.Term, done map[*kernel.Term]*kernel.Term) *kernel.Term {
	if len(t.Args) == 0 || t.Op == kernel.OpForall {
		return t
	}
	if out := done[t]; out != nil {
		return out
	}
	out := t
	if t.Op == kernel.OpIte && howLong(t.Args[0], mostWritten) <= mostWritten {
		yes, known := s.truth(t.Args[0])
		if !known && s.holds != nil {
			if yes = s.holds(t.Args[0]); yes || s.holds(kernel.Not(t.Args[0])) {
				known = true
			}
		}
		if known {
			if yes {
				out = s.chosen(t.Args[1], done)
			} else {
				out = s.chosen(t.Args[2], done)
			}
			done[t] = out
			return out
		}
	}
	args := make([]*kernel.Term, len(t.Args))
	changed := false
	for i, a := range t.Args {
		args[i] = s.chosen(a, done)
		changed = changed || args[i] != a
	}
	if changed {
		out = remade(t, args)
	}
	done[t] = out
	return out
}

// remade gives a term like t with other parts.
func remade(t *kernel.Term, args []*kernel.Term) *kernel.Term {
	return &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Variant: t.Variant, Index: t.Index, Args: args}
}

// within gives an equation and those of the parts from which it follows: two values that are
// put together or computed in the same way are equal if their parts are.
func equations(f *kernel.Term) []*kernel.Term {
	out := []*kernel.Term{f}
	if f.Op != kernel.OpEq {
		return out
	}
	a, b := f.Args[0], f.Args[1]
	if a.Op != b.Op || a.Name != b.Name || a.Variant != b.Variant || len(a.Args) != len(b.Args) {
		return out
	}
	switch a.Op {
	case kernel.OpCon, kernel.OpApp, kernel.OpPush, kernel.OpConcat:
		for i := range a.Args {
			if a.Args[i].Key() != b.Args[i].Key() && a.Args[i].Sort == b.Args[i].Sort {
				out = append(out, equations(kernel.Eq(a.Args[i], b.Args[i]))...)
			}
		}
		if a.Op == kernel.OpCon {
			out = slices.DeleteFunc(out, func(x *kernel.Term) bool { return x == f })
		}
	}
	return out
}
