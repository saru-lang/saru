package prover

import (
	"fmt"
	"math/big"

	"github.com/saltbo/attest/pkg/kernel"
)

func (s *search) once(name string) bool {
	if s.lemmas[name] {
		return false
	}
	s.lemmas[name] = true
	s.undo = append(s.undo, func() { delete(s.lemmas, name) })
	return true
}

func (s *search) lemmaRound() (bool, *result) {
	added := false
	try := func(name string, gen int, step *kernel.Step) *result {
		if !s.once(name) {
			return nil
		}
		added = true
		return s.take(step, gen)
	}
	terms := s.terms[:len(s.terms):len(s.terms)]
	for _, k := range terms {
		t := k.t
		var rule kernel.Rule
		gen := k.gen
		switch {
		case t.Op == kernel.OpIte:
			rule = kernel.IteCases
		case t.Op == kernel.OpLen:
			rule = kernel.LenNonNegative
		case t.Op == kernel.OpSet:
			rule = kernel.SetLen
		case t.Op == kernel.OpAt && t.Args[0].Op == kernel.OpSet:
			rule = kernel.SetRead
		case (t.Op == kernel.OpDiv || t.Op == kernel.OpMod) && t.Args[1].Op == kernel.OpNum && t.Args[1].Num.Sign() > 0:
			rule = kernel.DivMod
		case t.Op == kernel.OpApp && s.env[t.Name] != nil && k.gen < s.limit:
			rule = kernel.Unfold
			gen++
		default:
			continue
		}
		if r := try(fmt.Sprintf("%d:%d", rule, t.Key()), gen, &kernel.Step{Rule: rule, Term: t}); r != nil {
			return true, r
		}
	}
	alls := s.alls[:len(s.alls):len(s.alls)]
	for _, id := range alls {
		f := s.scope[id]
		for _, c := range s.candidates(f, terms) {
			if c.gen >= s.limit {
				continue
			}
			name := fmt.Sprintf("all:%d:%d", f.Key(), c.t.Key())
			if r := try(name, c.gen+1, &kernel.Step{Rule: kernel.Inst, Hyp: id, Term: c.t}); r != nil {
				return true, r
			}
		}
	}
	if added {
		return true, nil
	}
	for i, a := range terms {
		for _, b := range terms[i+1:] {
			if !s.congruent(a.t, b.t) {
				continue
			}
			name := fmt.Sprintf("eq:%d:%d", a.t.Key(), b.t.Key())
			step := &kernel.Step{Rule: kernel.Congruence, Term: a.t, Partner: b.t}
			if r := try(name, max(a.gen, b.gen), step); r != nil {
				return true, r
			}
		}
	}
	return added, nil
}

func (s *search) congruent(a, b *kernel.Term) bool {
	if a.Op != b.Op || a.Name != b.Name || (a.Op != kernel.OpApp && a.Op != kernel.OpAt) || len(a.Args) != len(b.Args) {
		return false
	}
	for i := range a.Args {
		x, y := a.Args[i], b.Args[i]
		if x.Key() == y.Key() {
			continue
		}
		if x.Sort != kernel.Int || s.refuted(kernel.Eq(x, y)) {
			return false
		}
	}
	return true
}

func (s *search) candidates(all *kernel.Term, terms []known) []known {
	bound := all.Args[0].Name
	var out []known
	seen := map[int]bool{}
	var visit func(p *kernel.Term)
	visit = func(p *kernel.Term) {
		if !p.Free()[bound] {
			return
		}
		if p.Op == kernel.OpAt || p.Op == kernel.OpApp {
			for _, k := range terms {
				if w := s.match(p, k.t, bound); w != nil && !seen[w.Key()] {
					seen[w.Key()] = true
					out = append(out, known{w, k.gen})
				}
			}
		}
		for _, a := range p.Args {
			visit(a)
		}
	}
	visit(all.Args[1])
	return out
}

func (s *search) match(p, t *kernel.Term, bound string) *kernel.Term {
	if p.Op != t.Op || p.Name != t.Name || len(p.Args) != len(t.Args) {
		return nil
	}
	var found *kernel.Term
	for i, a := range p.Args {
		if !a.Free()[bound] {
			if a.Closed() && !s.same(a, t.Args[i]) {
				return nil
			}
			continue
		}
		if a.Sort != kernel.Int {
			continue
		}
		w := solve(a, t.Args[i], bound)
		if w == nil || found != nil && found.Key() != w.Key() {
			return nil
		}
		found = w
	}
	return found
}

func (s *search) same(a, b *kernel.Term) bool {
	return a.Key() == b.Key() || a.Sort == kernel.Int && b.Sort == kernel.Int && s.refuted(kernel.Not(kernel.Eq(a, b)))
}

func solve(pattern, target *kernel.Term, bound string) *kernel.Term {
	key := kernel.Var(bound, kernel.Int).Key()
	c := pattern.Poly().Coef[key]
	if c == nil || c.Cmp(big.NewInt(1)) != 0 {
		return nil
	}
	rest := kernel.Sub(pattern, kernel.Var(bound, kernel.Int)).Poly()
	parts := []*kernel.Term{target, kernel.BigNum(new(big.Int).Neg(rest.Const))}
	for _, k := range rest.Keys() {
		if !rest.Atoms[k].Closed() {
			return nil
		}
		parts = append(parts, kernel.Mul(kernel.BigNum(new(big.Int).Neg(rest.Coef[k])), rest.Atoms[k]))
	}
	return simplify(kernel.Add(parts...))
}

func simplify(t *kernel.Term) *kernel.Term {
	p := t.Poly()
	var parts []*kernel.Term
	for _, k := range p.Keys() {
		if p.Coef[k].Cmp(big.NewInt(1)) == 0 {
			parts = append(parts, p.Atoms[k])
		} else {
			parts = append(parts, kernel.Mul(kernel.BigNum(p.Coef[k]), p.Atoms[k]))
		}
	}
	if p.Const.Sign() != 0 || len(parts) == 0 {
		parts = append(parts, kernel.BigNum(p.Const))
	}
	if len(parts) == 1 {
		return parts[0]
	}
	return kernel.Add(parts...)
}
