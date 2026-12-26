package prover

import (
	"fmt"
	"os"
	"slices"
	"strings"
	"sync"

	"github.com/saru-lang/saru/pkg/kernel"
)

// AutoName is a def without a meaning. Its lemmas are those that a search may
// use on its own, wherever terms like their patterns are in play.
const AutoName = "auto'"

// Patterns has, for a lemma of AutoName, the ways to find what its parameters
// stand for: each is a few terms that name all of them together.
var Patterns sync.Map // of *kernel.Lemma to [][]*kernel.Term

// Trial says which trials are on.
func Trial(name string) bool { return slices.Contains(trials, name) }

var trials = strings.Split(os.Getenv("TRIAL"), ",")

// PatternsOf finds the patterns of a lemma in what it says.
func PatternsOf(l *kernel.Lemma, says []*kernel.Term) [][]*kernel.Term {
	vars := map[string]bool{}
	for _, p := range l.Params {
		vars[p.Name] = true
	}
	var all []*kernel.Term
	seen := map[int]bool{}
	var walk func(t *kernel.Term)
	walk = func(t *kernel.Term) {
		if !t.Closed() || t.Op == kernel.OpForall {
			return
		}
		good := t.Op == kernel.OpApp && len(t.Args) > 0 || t.Op == kernel.OpAt || t.Op == kernel.OpSlice || t.Op == kernel.OpMod && Trial("mods")
		if good && !seen[t.Key()] {
			seen[t.Key()] = true
			all = append(all, t)
		}
		for _, a := range t.Args {
			walk(a)
		}
	}
	for _, f := range says {
		walk(f)
	}
	names := func(t *kernel.Term) int {
		n := 0
		for v := range t.Free() {
			if vars[v] {
				n++
			}
		}
		return n
	}
	var out [][]*kernel.Term
	for _, t := range all {
		if names(t) == len(vars) && len(vars) > 0 && len(out) < 3 {
			out = append(out, []*kernel.Term{t})
		}
	}
	if len(out) > 0 {
		return out
	}
	left := map[string]bool{}
	for v := range vars {
		left[v] = true
	}
	var some []*kernel.Term
	for len(left) > 0 && len(some) < 3 {
		var best *kernel.Term
		most := 0
		for _, t := range all {
			n := 0
			for v := range t.Free() {
				if left[v] {
					n++
				}
			}
			if n > most {
				best, most = t, n
			}
		}
		if best == nil {
			return nil
		}
		for v := range best.Free() {
			delete(left, v)
		}
		some = append(some, best)
	}
	if len(left) > 0 || len(vars) == 0 {
		return nil
	}
	return [][]*kernel.Term{some}
}

type binding map[string]*kernel.Term

type pair struct{ p, t *kernel.Term }

// auto adds what the lemmas say of terms in play.
func (s *search) auto(terms []known, try maker) *result {
	def := s.env.Defs[AutoName]
	if !s.autos || def == nil {
		return nil
	}
	heads := map[string][]known{}
	for _, k := range terms {
		h := fmt.Sprint(k.t.Op, k.t.Name)
		heads[h] = append(heads[h], k)
	}
	for i, l := range def.Lemmas {
		v, _ := Patterns.Load(l)
		if v == nil {
			continue
		}
		for _, ps := range v.([][]*kernel.Term) {
			if r := s.instances(i, l, ps, 0, 0, binding{}, heads, try); r != nil {
				return r
			}
			if s.spent() {
				return nil
			}
		}
	}
	return nil
}

func (s *search) instances(i int, l *kernel.Lemma, ps []*kernel.Term, at, gen int, b binding, heads map[string][]known, try maker) *result {
	if at == len(ps) {
		if s.deep(gen) {
			return nil
		}
		args := []*kernel.Term{kernel.App(AutoName, kernel.Int), kernel.Num(int64(i))}
		name := fmt.Sprintf("auto:%d", i)
		for _, p := range l.Params {
			w := b[p.Name]
			if w == nil || !w.Closed() {
				return nil
			}
			if w.Sort == kernel.Int {
				w = simplify(w)
			}
			args = append(args, w)
			name += fmt.Sprintf(":%d", w.Key())
		}
		if s.lemmas[name] {
			return nil
		}
		step := &kernel.Step{Rule: kernel.Known, Terms: args}
		m := map[string]*kernel.Term{}
		for j, p := range l.Params {
			m[p.Name] = args[j+2]
		}
		claim := l.Claim.Subst(m)
		open := 0
		for _, c := range s.cases(claim) {
			if !s.refuted(c) {
				open++
			}
		}
		if s.cases(claim) != nil && open > 1 && !s.eager {
			return nil // what it requires is not known to hold
		}
		return try(name, gen+1, step)
	}
	p := ps[at]
	for _, k := range heads[fmt.Sprint(p.Op, p.Name)] {
		s.looks++
		var r *result
		s.unify([]pair{{p, k.t}}, l, b, true, func() bool {
			c := binding{}
			for n, t := range b {
				c[n] = t
			}
			r = s.instances(i, l, ps, at+1, max(gen, k.gen), c, heads, try)
			return r != nil
		})
		if r != nil {
			return r
		}
		if s.spent() {
			return nil
		}
	}
	return nil
}

// unify finds what makes the patterns the terms, up to what is known to be
// equal. done is called for each way and ends the search by true.
func (s *search) unify(todo []pair, l *kernel.Lemma, b binding, top bool, done func() bool) bool {
	if len(todo) == 0 {
		return done()
	}
	s.looks++
	free := func(p *kernel.Term) (n int, one string) {
		for _, q := range l.Params {
			if b[q.Name] == nil && p.Free()[q.Name] {
				n++
				one = q.Name
			}
		}
		return n, one
	}
	pick := -1
	sums := func(p *kernel.Term) bool {
		return p.Sort == kernel.Int && (p.Op == kernel.OpAdd || p.Op == kernel.OpMul)
	}
	for i, x := range todo {
		if n, _ := free(x.p); n < 2 || !sums(x.p) {
			pick = i
			break
		}
	}
	if pick < 0 {
		return false
	}
	x := todo[pick]
	rest := append(append([]pair{}, todo[:pick]...), todo[pick+1:]...)
	if x.p.Sort != x.t.Sort {
		return false
	}
	n, one := free(x.p)
	if n == 0 {
		return s.same(x.p.Subst(b), x.t) && s.unify(rest, l, b, false, done)
	}
	if x.p.Op == kernel.OpVar {
		b[one] = x.t
		end := s.unify(rest, l, b, false, done)
		delete(b, one)
		return end
	}
	if sums(x.p) {
		w := s.solve(x.p.Subst(b), x.t, one)
		if w == nil {
			return false
		}
		b[one] = w
		end := s.unify(rest, l, b, false, done)
		delete(b, one)
		return end
	}
	group := []*kernel.Term{x.t}
	if !top {
		group = s.eq.group(s.eq.rootOf(x.t))
	}
	for _, m := range group {
		if m.Op != x.p.Op || m.Name != x.p.Name || m.Variant != x.p.Variant || m.Index != x.p.Index || len(m.Args) != len(x.p.Args) {
			continue
		}
		next := rest[:len(rest):len(rest)]
		for i := range m.Args {
			next = append(next, pair{x.p.Args[i], m.Args[i]})
		}
		if s.unify(next, l, b, false, done) {
			return true
		}
	}
	return false
}
