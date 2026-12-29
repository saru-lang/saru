package prover

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// shorter gives a call of a def for a sum or a list with its count written
// without the lists that are put together from others, as i + 1 is for
// len(xs[:i + 1]). wait says that no such count is known yet.
func (s *search) shorter(k known, try maker) (wait bool, end *result) {
	t := k.t
	n := t.Args[0]
	if !measured(n) {
		return false, nil
	}
	if count := writtenOut(n); count > 0 && s.env.Defs[t.Name].Means {
		u := kernel.App(t.Name, t.Sort, append([]*kernel.Term{kernel.Num(count)}, t.Args[1:]...)...)
		hyps := make([]int, len(t.Args))
		for i := range hyps {
			hyps[i] = -1
		}
		name := fmt.Sprintf("shorter:%d", t.Key())
		if s.lemmas[name] {
			return true, nil
		}
		return true, try(name, k.gen, &kernel.Step{Rule: kernel.Congruence, Hyps: hyps, Terms: []*kernel.Term{t, u}})
	}
	for _, m := range s.eq.group(s.eq.rootOf(n)) {
		if measured(m) || m.Op == kernel.OpIte {
			continue
		}
		return true, s.withCount(k, m, try)
	}
	return !s.hasty, nil
}

// withCount gives a call of a def for a sum or a list with its count written as m, which that is known to be.
func (s *search) withCount(k known, m *kernel.Term, try maker) *result {
	t := k.t
	args := append([]*kernel.Term{m}, t.Args[1:]...)
	u := kernel.App(t.Name, t.Sort, args...)
	name := fmt.Sprintf("shorter:%d", t.Key())
	if s.lemmas[name] {
		return nil
	}
	s.alsoAsked(t, u)
	id, r := s.equate(t.Args[0], m, k.gen)
	if r != nil {
		return r
	}
	hyps := make([]int, len(args))
	for i := range hyps {
		hyps[i] = -1
	}
	hyps[0] = id
	return try(name, k.gen, &kernel.Step{Rule: kernel.Congruence, Hyps: hyps, Terms: []*kernel.Term{t, u}})
}

// writtenOut gives n for the length of a list of so few elements that is given one by one, or 0.
func writtenOut(t *kernel.Term) (n int64) {
	if t.Op != kernel.OpLen {
		return 0
	}
	list := t.Args[0]
	for ; list.Op == kernel.OpPush && n <= fewRounds; list = list.Args[0] {
		n++
	}
	if list.Op != kernel.OpEmpty || n > fewRounds {
		return 0
	}
	return n
}

// measured says whether t speaks of the length of a list put together from
// others.
func measured(t *kernel.Term) bool {
	if t.Op == kernel.OpLen {
		switch t.Args[0].Op {
		case kernel.OpPush, kernel.OpConcat, kernel.OpSlice, kernel.OpSet, kernel.OpEmpty:
			return true
		}
	}
	for _, a := range t.Args {
		if a.Sort == kernel.Int && measured(a) {
			return true
		}
	}
	return false
}

// hasLemmas says that a def has lemmas which this way to look for a proof goes by.
func hasLemmas(d *kernel.Def) bool {
	return slices.ContainsFunc(d.Lemmas, func(l *kernel.Lemma) bool { return !l.Decides })
}

// mostAtLast is about how many calls the lemmas are taken that count only at last. With more of
// them, as in the code that sorts, each element of each list would lead to all others.
const mostAtLast = 2

// says tells whether a lemma says anything of a call. One that is only about lists of a certain length
// does not for others.
func (s *search) says(l *kernel.Lemma, call *kernel.Term) bool {
	in := map[string]*kernel.Term{}
	for i, p := range l.Params {
		in[p.Name] = call.Args[i]
	}
	parts := []*kernel.Term{l.Claim}
	if l.Claim.Op == kernel.OpAnd {
		parts = l.Claim.Args
	}
	return slices.ContainsFunc(parts, func(p *kernel.Term) bool {
		return p.Op != kernel.OpOr || !slices.ContainsFunc(p.Args, func(a *kernel.Term) bool {
			if a.Op != kernel.OpNot {
				return false
			}
			asked := []*kernel.Term{a.Args[0]}
			if a.Args[0].Op == kernel.OpAnd {
				asked = a.Args[0].Args
			}
			return slices.ContainsFunc(asked, func(f *kernel.Term) bool {
				return f.Op == kernel.OpEq && f.Args[0].Op == kernel.OpLen && s.eq.find(simplify(f.Args[0].Subst(in))) != s.eq.find(f.Args[1])
			})
		})
	})
}

// atLast adds the lemmas about calls that are only looked at where nothing else follows from all that
// is known.
func (s *search) atLast() (added bool, end *result) {
	if len(s.later) > 0 {
		return false, nil
	}
	var calls []known
	has := func(t *kernel.Term) bool {
		d := s.env.Defs[t.Name]
		return t.Op == kernel.OpApp && d != nil && slices.ContainsFunc(d.Lemmas, func(l *kernel.Lemma) bool { return l.Decides })
	}
	for _, k := range s.terms {
		if s.native[k.t.Key()] && has(k.t) {
			calls = append(calls, k)
		}
	}
	for _, id := range sortedKeys(s.scope) { // a truth is known as a fact
		f := s.scope[id]
		if f.Op == kernel.OpNot {
			f = f.Args[0]
		}
		if id < s.givens && f.Sort == kernel.Bool && has(f) && !slices.ContainsFunc(calls, func(k known) bool { return k.t.Key() == f.Key() }) {
			calls = append(calls, known{t: f})
		}
	}
	if len(calls) > mostAtLast {
		return false, nil
	}
	for _, k := range calls {
		for i, l := range s.env.Defs[k.t.Name].Lemmas {
			if !l.Decides || !s.says(l, k.t) || !s.once(fmt.Sprintf("told:%d:%d", i, k.t.Key())) {
				continue
			}
			added = true
			if end := s.take(&kernel.Step{Rule: kernel.Known, Terms: append([]*kernel.Term{k.t, kernel.Num(int64(i))}, k.t.Args...)}, k.gen); end != nil {
				return true, end
			}
		}
	}
	return added, nil
}

// told adds the lemmas that are about every call of a def.
func (s *search) told(k known, try maker) *result {
	for i, l := range s.env.Defs[k.t.Name].Lemmas {
		if !l.Whole || l.Decides {
			continue
		}
		step := &kernel.Step{Rule: kernel.Known, Terms: append([]*kernel.Term{k.t, kernel.Num(int64(i))}, k.t.Args...)}
		if r := try(fmt.Sprintf("told:%d:%d", i, k.t.Key()), k.gen, step); r != nil {
			return r
		}
	}
	return nil
}

// recall adds what the lemmas on a def say of one call of it, going by how the
// list it reads is put together. The calls they lead to read shorter lists, so
// this goes no deeper.
//
// It says so if they tell all: a call on the start of a list or on a list with
// an element replaced need not be unfolded, and neither what holds of all elements of
// lists that are joined.
func (s *search) recall(k known, try maker) (all bool, end *result) {
	t := k.t
	for _, c := range s.nothings(t) {
		if _, is := s.byKey[c.Key()]; is && s.alone[c.Key()] != nil { // shown, and not only assumed
			return true, nil
		}
	}
	for i, l := range s.env.Defs[t.Name].Lemmas {
		if l.Tells && !s.splits && !s.summed[t.Name] {
			continue
		}
		list := t.Args[l.Arg]
		for _, m := range s.eq.group(s.eq.rootOf(list)) {
			if l.Whole || m.Op != l.Form || m.Op == kernel.OpApp && m.Name != l.List || s.whole(m) {
				continue
			}
			args := append([]*kernel.Term{}, t.Args...)
			args[l.Arg] = m.Args[0]
			switch {
			case l.Form == kernel.OpApp: // a list made from the first so many elements of another
				args[l.Arg] = m.Args[1]
				args = append(args, m.Args[0])
			case l.Form == kernel.OpSlice:
				if m.Args[1].Op != kernel.OpNum || m.Args[1].Num.Sign() != 0 {
					continue
				}
				args = append(args, m.Args[2])
			default:
				args = append(args, m.Args[1:]...)
			}
			if l.Tail {
				args[0] = simplify(kernel.Sub(t.Args[0], kernel.Len(m.Args[0])))
			}
			name := fmt.Sprintf("known:%d:%d:%d", i, t.Key(), m.Key())
			step := &kernel.Step{Rule: kernel.Known, Terms: append([]*kernel.Term{t, kernel.Num(int64(i))}, args...)}
			if l.Form == kernel.OpSlice {
				u := slices.Clone(t.Args)
				u[l.Arg] = m.Args[0]
				s.alsoAsked(t, kernel.App(t.Name, t.Sort, u...))
			}
			if r := try(name, k.gen, step); r != nil {
				return true, r
			}
			all = all || l.Form == kernel.OpSlice || l.Form == kernel.OpSet || l.Tells && !s.written
		}
	}
	return all, nil
}

// byNothing shows of lists that depend on a condition that they give nothing to what a def
// adds up or puts together, whichever of them it is. So nobody has to go through the cases:
// neither of the lists that receiving may give begins a connection.
func (s *search) byNothing() (added bool, end *result) {
	if s.lone {
		return false, nil
	}
	for _, k := range s.terms[:len(s.terms):len(s.terms)] {
		if k.t.Op != kernel.OpApp || k.gen > s.limit {
			continue
		}
		for _, claim := range s.nothings(k.t) {
			if !s.once(fmt.Sprintf("nothing:%d", claim.Key())) {
				continue
			}
			if s.spent() {
				return false, nil
			}
			if ok, end := s.showAlone(claim, k.gen, ofParts, nothingEffort); ok || end != nil {
				return true, end
			}
		}
	}
	return false, nil
}

// nothings gives the claims that a call of a def with lemmas that tell all gives what it
// gives of no list at all, for each list with a condition that its own is. The goal has to
// speak of the def.
func (s *search) nothings(t *kernel.Term) (claims []*kernel.Term) {
	d := s.env.Defs[t.Name]
	if d == nil || !s.sought[t.Name] {
		return nil
	}
	i := slices.IndexFunc(d.Lemmas, func(l *kernel.Lemma) bool { return l.Tells })
	if i < 0 {
		return nil
	}
	at := d.Lemmas[i].Arg
	for _, m := range s.eq.group(s.eq.rootOf(t.Args[at])) {
		if m.Op != kernel.OpIte {
			continue
		}
		args := slices.Clone(t.Args)
		args[at] = m
		call := kernel.App(t.Name, t.Sort, args...)
		switch {
		case t.Sort == kernel.Int:
			claims = append(claims, kernel.Eq(call, kernel.Num(0)))
		case t.Sort.Elem() != "":
			claims = append(claims, kernel.Eq(call, kernel.Empty(t.Sort)))
		case d.Body.Op == kernel.OpForall:
			claims = append(claims, call)
		default:
			claims = append(claims, kernel.Not(call))
		}
	}
	return claims
}

// means opens what a value stands for where it is known how the value is put together. That
// leaves nothing to decide, and what the parts stand for is another matter, so it goes no
// deeper. It says so if it did.
func (s *search) means(k known, try maker) (whole bool, end *result) {
	t := k.t
	if len(t.Args) != 1 {
		return false, nil
	}
	if t.Args[0].Op == kernel.OpCon {
		return true, try(fmt.Sprintf("%d:%d", kernel.Unfold, t.Key()), k.gen, &kernel.Step{Rule: kernel.Unfold, Terms: []*kernel.Term{t}})
	}
	for _, m := range s.eq.group(s.eq.rootOf(t.Args[0])) {
		if m.Op != kernel.OpCon {
			continue
		}
		name := fmt.Sprintf("means:%d", t.Key())
		if s.lemmas[name] {
			return true, nil
		}
		id, r := s.equate(t.Args[0], m, k.gen)
		if r != nil {
			return true, r
		}
		u := kernel.App(t.Name, t.Sort, m)
		return true, try(name, k.gen, &kernel.Step{Rule: kernel.Congruence, Hyps: []int{id}, Terms: []*kernel.Term{t, u}})
	}
	return false, nil
}
