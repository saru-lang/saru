package prover

import (
	"cmp"
	"fmt"
	"math/big"
	"slices"
	"strconv"

	"github.com/saru-lang/saru/pkg/kernel"
)

func (s *search) once(name string) bool {
	if s.lemmas[name] {
		return false
	}
	s.lemmas[name] = true
	s.undo = append(s.undo, func() { delete(s.lemmas, name) })
	return true
}

// first is once for what is asked again and again.
func (s *search) first(kind, a, b int) bool {
	k := [3]int{kind, a, b}
	if s.given[k] {
		return false
	}
	s.given[k] = true
	s.undo = append(s.undo, func() { delete(s.given, k) })
	return true
}

// deep says that a fact is as far from the claim as this attempt goes.
func (s *search) deep(gen int) bool {
	if s.written {
		return false // how far something is depends on the order in which it was found
	}
	if gen >= s.limit {
		s.held = true
	}
	return gen >= s.limit
}

type maker func(name string, gen int, step *kernel.Step) *result

func (s *search) lemmaRound() (bool, *result) {
	added := false
	try := func(name string, gen int, step *kernel.Step) *result {
		if !s.once(name) {
			return nil
		}
		added = true
		return s.take(step, gen)
	}
	for _, id := range s.differ[:len(s.differ):len(s.differ)] {
		if r := s.regroup(id); r != nil {
			return true, r
		}
	}
	terms := s.terms[:len(s.terms):len(s.terms)]
	s.looks += len(terms)
	for _, k := range terms {
		if s.tooLong() {
			return false, nil
		}
		if r := s.define(k, try); r != nil {
			return true, r
		}
	}
	for _, id := range s.differ[:len(s.differ):len(s.differ)] {
		f := s.scope[id]
		sort := f.Args[0].Args[0].Sort
		rule := kernel.DataDiffer
		if sort.Elem() != "" {
			if s.written && !s.isChanged(f.Args[0].Args[0]) && !s.isChanged(f.Args[0].Args[1]) {
				continue // samePlaces compares what they are joined from
			}
			rule = kernel.ListDiffer
		} else if s.env.Data[sort] == nil {
			continue
		}
		if s.deep(s.gens[id]) {
			continue
		}
		if r := try(fmt.Sprintf("differ:%d", f.Key()), s.gens[id]+1, &kernel.Step{Rule: rule, Hyps: []int{id}}); r != nil {
			return true, r
		}
	}
	if r := s.instances(terms, s.candidates, try); r != nil {
		return true, r
	}
	if s.written {
		if !s.close {
			if r := s.inTwo(terms, try); r != nil {
				return true, r
			}
			if r := s.cutWithin(terms, try); r != nil {
				return true, r
			}
		}
		if r := s.instancesOf(terms, s.each, true, try); r != nil {
			return true, r
		}
	}
	if added {
		return true, nil
	}
	if r := s.help(terms, try); r != nil || added {
		return true, r
	}
	if !s.hasty {
		s.hasty = true
		s.undo = append(s.undo, func() { s.hasty = false })
		return true, nil
	}
	if r := s.congruences(terms, s.mustAgree, try); r != nil || added {
		return true, r
	}
	if r := s.products(try); r != nil || added {
		return true, r
	}
	if s.joins {
		if r := s.instances(terms, s.ofPart, try); r != nil || added {
			s.matched = true
			return true, r
		}
	}
	if s.thorough {
		if r := s.instances(terms, s.replaced, try); r != nil || added {
			return true, r
		}
	}
	if s.written {
		if r := s.instances(terms, s.named, try); r != nil || added {
			return true, r
		}
		if r := s.multiples(terms, try); r != nil || added {
			return true, r
		}
	}
	return false, nil
}

// instances says what is known of all for those that find names.
func (s *search) instances(terms []known, find func(all *kernel.Term, terms []known) []known, try maker) *result {
	return s.instancesOf(terms, find, false, try)
}

// instancesOf is instances, where always says that what find gives is of use though nobody names it.
func (s *search) instancesOf(terms []known, find func(all *kernel.Term, terms []known) []known, always bool, try maker) *result {
	for _, id := range s.alls[:len(s.alls):len(s.alls)] {
		f := s.scope[id]
		if s.tooLong() {
			return nil
		}
		for _, c := range find(f, terms) {
			if s.deep(c.gen) || s.written && !always && !s.native[c.t.Key()] {
				continue
			}
			name := fmt.Sprintf("all:%d:%d", f.Key(), c.t.Key())
			if r := try(name, c.gen+1, &kernel.Step{Rule: kernel.Inst, Hyps: []int{id}, Terms: []*kernel.Term{c.t}}); r != nil {
				return r
			}
		}
	}
	return nil
}

// guess offers that terms are equal if their arguments are. Each offer makes
// for more cases, so it is the last thing to try.
func (s *search) guess() (added bool, r *result) {
	r = s.congruences(s.terms[:len(s.terms):len(s.terms)], s.mayAgree, func(name string, gen int, step *kernel.Step) *result {
		if !s.once(name) {
			return nil
		}
		added = true
		return s.take(step, gen)
	})
	return added, r
}

// sameProducts finds that two products are equal that differ in one factor, if the
// bounds of the two factors leave them no other value than the same. So it is after a
// loop that ends with i == n, whose invariant speaks of i * x. It is for a branch that
// has nothing else left to do.
func (s *search) sameProducts() (added bool, end *result) {
	keys := sortedKeys(s.nonlinear)
	for i, k := range keys {
		p := s.nonlinear[k]
		fs := p.t.Factors()
		for _, l := range keys[i+1:] {
			q := s.nonlinear[l]
			gs := q.t.Factors()
			if s.looks++; len(fs) != 2 || len(gs) != 2 || s.eq.find(p.t) == s.eq.find(q.t) {
				continue
			}
			for a := range fs {
				for b := range gs {
					x, y, rest := fs[a], gs[b], fs[1-a]
					if rest.Key() != gs[1-b].Key() || !s.numbersAgree(x, y) || !s.once(fmt.Sprintf("same:%d:%d", k, l)) {
						continue
					}
					added = true
					step := &kernel.Step{Rule: kernel.Congruence, Hyps: []int{-1, -1}, Terms: []*kernel.Term{kernel.Mul(x, rest), kernel.Mul(y, rest)}}
					if r := s.take(step, max(p.gen, q.gen)); r != nil {
						return true, r
					}
				}
			}
		}
	}
	return added, nil
}

const factsPerFactor = 6

// expandParts and expandDegree bound the sum that expand writes: the number of
// its parts, and the number of factors in one part. Without them each round
// could put products in place of factors again, and the sums grow without end.
const (
	expandParts  = 64
	expandDegree = 8
)

// degree gives the most factors in one part of a sum.
func degree(t *kernel.Term) int {
	d := 0
	for _, x := range t.Poly().Parts {
		d = max(d, len(x.Atom.Factors()))
	}
	return d
}

// products multiplies the bounds of the factors of each product in play.
func (s *search) products(try maker) *result {
	if s.written { // it knows what a known factor makes of a product, and what equals make of it that is there
		for _, k := range sortedKeys(s.nonlinear) {
			if r := s.expand(s.nonlinear[k], try); r != nil {
				return r
			}
		}
		return nil
	}
	pairs := map[[2]int]bool{}
	bounds := map[int][]int{}
	ids := sortedKeys(s.scope)
	for _, id := range ids {
		b := s.bound(s.scope[id])
		if b == nil || len(b.Parts) > 3 {
			continue
		}
		for _, x := range b.Parts {
			k := x.Key
			if !b.Exact && len(b.Parts) <= 2 {
				bounds[k] = append(bounds[k], id)
			}
			if p, ok := s.nonlinear[k]; ok {
				fs := p.t.Factors()
				if len(fs) == 2 {
					pairs[[2]int{fs[0].Key(), fs[1].Key()}] = true
				}
			}
		}
	}
	for _, k := range sortedKeys(s.nonlinear) {
		if s.spent() {
			return nil
		}
		if r := s.expand(s.nonlinear[k], try); r != nil {
			return r
		}
	}
	for _, p := range sortedPairs(pairs) {
		for _, i := range recent(bounds[p[0]]) {
			for _, j := range recent(bounds[p[1]]) {
				name := fmt.Sprintf("mul:%d:%d", min(i, j), max(i, j))
				gen := max(s.gens[i], s.gens[j])
				if s.deep(gen) {
					continue
				}
				if r := try(name, gen+1, &kernel.Step{Rule: kernel.Product, Hyps: []int{i, j}}); r != nil {
					return r
				}
			}
		}
	}
	return nil
}

// inTwo gives the factors as two, the first of those whose bits are set in i.
func inTwo(fs []*kernel.Term, i int) (f, rest *kernel.Term) {
	for k, x := range fs {
		part := &rest
		if i>>k&1 == 1 {
			part = &f
		}
		if *part == nil {
			*part = x
		} else {
			*part = kernel.Mul(*part, x)
		}
	}
	return f, rest
}

// equalProducts puts what is known to equal the factors of a product in their place, where that
// gives only products that something speaks of already. So there are never more of them.
func (s *search) equalProducts(p known, fs []*kernel.Term, try maker) *result {
	for i := 1; i < 1<<(len(fs)-1); i++ { // the last factor is always in the second part
		f, g := inTwo(fs, i)
		for _, m := range s.eq.group(s.eq.rootOf(f)) {
			for _, n := range s.eq.group(s.eq.rootOf(g)) {
				to := kernel.Mul(m, n)
				if to.Key() == p.t.Key() || !s.inPlay(to) {
					continue
				}
				name := fmt.Sprintf("equal:%d:%d:%d:%d", f.Key(), g.Key(), m.Key(), n.Key())
				if s.lemmas[name] {
					continue
				}
				step := &kernel.Step{Rule: kernel.Congruence, Hyps: []int{-1, -1}, Terms: []*kernel.Term{kernel.Mul(f, g), to}}
				for k, pair := range [][2]*kernel.Term{{f, m}, {g, n}} {
					if pair[0].Key() == pair[1].Key() {
						continue
					}
					id, r := s.equate(pair[0], pair[1], p.gen)
					if r != nil {
						return r
					}
					step.Hyps[k] = id
				}
				if r := try(name, p.gen, step); r != nil {
					return r
				}
			}
		}
	}
	return nil
}

// inPlay says that no part of a sum is a product that nothing speaks of yet.
func (s *search) inPlay(t *kernel.Term) bool {
	return !slices.ContainsFunc(t.Poly().Parts, func(x kernel.Part) bool {
		_, is := s.nonlinear[x.Key]
		return x.Atom.Op == kernel.OpMul && !is
	})
}

// expand puts what is known to equal a part of a product in its place, if
// that is a sum, a product or the one that stands for all its equals.
func (s *search) expand(p known, try maker) *result {
	t := p.t
	fs := t.Factors()
	if len(fs) > 4 {
		return nil
	}
	known := 0 // a factor whose number is known; without it the rest is simpler
	for k, x := range fs {
		if known == 0 && s.eq.rootOf(x).Op == kernel.OpNum {
			known = 1 << k
		}
	}
	if s.written && known == 0 {
		return s.equalProducts(p, fs, try)
	}
	for i := 1; i < 1<<len(fs)-1; i++ {
		if known != 0 && i != known {
			continue
		}
		f, rest := inTwo(fs, i)
		root := s.eq.rootOf(f)
		for _, m := range s.eq.group(root) {
			if root.Op == kernel.OpNum && m.Op != kernel.OpNum {
				continue // a number is as simple as it gets
			}
			if m.Key() == f.Key() || m != root && m.Op != kernel.OpAdd && m.Op != kernel.OpMul && m.Op != kernel.OpNum {
				continue
			}
			if len(m.Poly().Parts)*max(1, len(rest.Poly().Parts)) > expandParts || degree(m)+degree(rest) > expandDegree {
				continue // what it gives would be too long to be of use
			}
			s.looks += 2
			if s.given[[3]int{expanded - i, t.Key(), m.Key()}] {
				continue
			}
			gen := p.gen
			if id, ok := s.byKey[kernel.Eq(f, s.eq.rootOf(f)).Key()]; ok {
				gen = max(gen, s.gens[id])
			}
			if s.deep(gen) {
				continue
			}
			s.first(expanded-i, t.Key(), m.Key())
			s.looks += 40
			id, r := s.equate(f, m, gen)
			if r != nil {
				return r
			}
			step := &kernel.Step{Rule: kernel.Congruence, Hyps: []int{id, -1}, Terms: []*kernel.Term{kernel.Mul(f, rest), kernel.Mul(m, rest)}}
			if r := try(fmt.Sprintf("expand:%d:%d:%d", t.Key(), i, m.Key()), gen+1, step); r != nil {
				return r
			}
		}
	}
	return nil
}

// The kinds under which first knows which calls were compared
// round by round, and what expand did, which also takes the numbers below its own.
const (
	agreed   = -3
	expanded = -4
)

func recent(ids []int) []int { return ids[max(0, len(ids)-factsPerFactor):] }

func sortedPairs(m map[[2]int]bool) [][2]int {
	var out [][2]int
	for p := range m {
		out = append(out, p)
	}
	slices.SortFunc(out, func(a, b [2]int) int {
		return cmp.Or(cmp.Compare(a[0], b[0]), cmp.Compare(a[1], b[1]))
	})
	return out
}

// define adds the facts that give a term its meaning.
func (s *search) define(k known, try maker) *result {
	t := k.t
	if s.computed[t.Key()] {
		return nil
	}
	give := func(rule kernel.Rule, t *kernel.Term, gen int) *result {
		if !s.first(int(rule), t.Key(), 0) {
			return nil
		}
		return try(fmt.Sprintf("%d:%d", rule, t.Key()), gen, &kernel.Step{Rule: rule, Terms: []*kernel.Term{t}})
	}
	if t.Op == kernel.OpAt || t.Op == kernel.OpApp && (s.written || s.thorough || s.goal[t.Key()] || s.recurs(t.Name)) ||
		s.written && (t.Op == kernel.OpSlice || t.Op == kernel.OpConcat || t.Op == kernel.OpSet || t.Op == kernel.OpPush) {
		if known, r := s.concrete(k, try); known || r != nil {
			return r
		}
	}
	switch t.Op {
	case kernel.OpIte:
		return give(kernel.IteCases, t, k.gen)
	case kernel.OpLen:
		return give(kernel.LenNonNegative, t, k.gen)
	case kernel.OpSlice:
		if r := give(kernel.ListLen, t, k.gen); r != nil {
			return r
		}
		if s.thorough {
			if r := give(kernel.SliceEnds, t, k.gen); r != nil {
				return r
			}
		}
		if s.written { // what it is a part of is looked into where it matters, see form
			return give(kernel.Sliced, t, k.gen)
		}
		return s.slice(k, try)
	case kernel.OpSet, kernel.OpPush, kernel.OpConcat, kernel.OpEmpty:
		if s.written && inFull(t) { // to go from one element to the next would take too long
			if n := kernel.Len(t); s.fact(n) != nil {
				return give(kernel.Compute, n, k.gen)
			}
			return nil
		}
		return give(kernel.ListLen, t, k.gen)
	case kernel.OpCon:
		if r := give(kernel.ConFacts, t, k.gen); r != nil || len(t.Free()) > 0 {
			return r
		}
		for i, a := range t.Args {
			if a.Sort != kernel.Bool {
				continue
			}
			if f := kernel.Field(t, t.Variant, i, kernel.Bool); s.fact(f) != nil {
				if r := give(kernel.Compute, f, k.gen); r != nil {
					return r
				}
			}
		}
	case kernel.OpTag:
		return give(kernel.TagRange, t, k.gen)
	case kernel.OpDiv, kernel.OpMod:
		if t.Args[1].Op != kernel.OpNum || t.Args[1].Num.Sign() > 0 {
			return give(kernel.DivMod, t, k.gen)
		}
	case kernel.OpApp:
		if s.env.Defs[t.Name] == nil {
			break
		}
		if s.env.Defs[t.Name].Promise != nil {
			if r := give(kernel.Promised, t, k.gen); r != nil {
				return r
			}
		}
		if s.close && s.isAside(t) {
			break
		}
		if r := s.told(k, try); r != nil {
			return r
		}
		if s.env.Defs[t.Name].Means {
			if whole, r := s.means(k, try); whole || r != nil {
				return r
			}
		}
		if s.env.Defs[t.Name].Shut && !ground(t) && s.deep(k.gen+2) {
			break // its lemmas say all that is mostly needed
		}
		if s.stage >= withCuts && s.addsFew(t) {
			if s.fewRounds(t) {
				return give(kernel.Unfold, t, k.gen)
			}
			return s.withCount(k, s.eq.rootOf(t.Args[0]), try)
		}
		if s.written && !s.goal[t.Key()] && s.isSummed(t.Name) && !s.endsWithin(t) {
			// How such a list is made says what the call gives, also where a fact has it.
			if _, r := s.recall(k, try); r != nil {
				return r
			}
			if s.fewRounds(t) || s.stage >= withCuts && (s.hasFew(t) || s.endsWithOne(t) || t.Sort.Elem() != "" && s.saysOfPieces(t)) {
				return give(kernel.Unfold, t, k.gen)
			}
			if s.isRun(t) && measured(t.Args[0]) && s.eq.rootOf(t.Args[0]).Op == kernel.OpNum {
				_, r := s.shorter(k, try)
				return r
			}
		}
		if s.env.Defs[t.Name].Body == nil || s.folded && !s.goal[t.Key()] && !(s.outward && s.short(t.Name)) && !s.isAround(t) && !s.puts(t) {
			break
		}
		if f := s.fact(t); f != nil && long(f, t) && !s.hasty {
			break // what is said of the whole list may be enough
		}
		if hasLemmas(s.env.Defs[t.Name]) {
			if wait, r := s.shorter(k, try); r != nil || wait {
				return r
			}
			if all, r := s.recall(k, try); r != nil || all {
				return r
			}
			if s.close && s.isRun(t) && (s.stage < byRounds || s.isJoined(t)) {
				break
			}
		}
		if s.folded && !s.outward {
			return give(kernel.Unfold, t, k.gen)
		}
		if s.computable(t) && (k.gen == 0 || s.needed[t.Key()]) {
			s.follow(t)
			return give(kernel.Unfold, t, k.gen)
		}
		if s.joins {
			if far := s.far(k); !s.deep(k.gen + far - 1) {
				return give(kernel.Unfold, t, k.gen+far)
			}
			break
		}
		if !s.deep(k.gen) {
			return give(kernel.Unfold, t, k.gen+1)
		}
	case kernel.OpAt:
		if s.written {
			return s.readThrough(k, try)
		}
		for _, l := range s.eq.group(s.eq.rootOf(t.Args[0])) {
			switch l.Op {
			case kernel.OpSet, kernel.OpPush, kernel.OpConcat, kernel.OpSlice:
				if l.Op != kernel.OpSet && s.whole(l) {
					continue
				}
				at := t.Args[1].Key()
				if s.ownParts(l) {
					at = s.known(t.Args[1]).Key()
				}
				if old := s.reads[[2]int{l.Key(), at}]; old != nil {
					if r := s.sameRead(old, t, k.gen, try); r != nil {
						return r
					}
					continue
				}
				s.read(l, at, t)
				if r := give(kernel.ListRead, kernel.At(l, t.Args[1]), k.gen); r != nil {
					return r
				}
			}
		}
	case kernel.OpRank:
		if r := give(kernel.RankNonNegative, t, k.gen); r != nil {
			return r
		}
		for _, p := range s.eq.group(s.eq.rootOf(t.Args[0])) {
			if (p.Op == kernel.OpField || p.Op == kernel.OpAt) && !s.deep(k.gen) {
				if r := give(kernel.RankPart, p, k.gen+1); r != nil {
					return r
				}
			}
		}
	}
	return nil
}

// congruences offers, for terms that differ only in numbers and truths, that
// they are equal when those arguments are, if agree says so of the two.
func (s *search) congruences(terms []known, agree func(a, b *kernel.Term) bool, try maker) *result {
	groups := map[string][]known{}
	var order []string
	for _, k := range terms {
		if len(k.t.Args) == 0 {
			continue
		}
		kind, ints := appendKind(nil, k.t), false
		for _, a := range k.t.Args {
			if a.Sort == kernel.Int || a.Sort == kernel.Bool {
				ints = true
				continue
			}
			kind = strconv.AppendInt(append(kind, ','), int64(s.eq.find(a)), 10)
		}
		if !ints || k.t.Op == kernel.OpIte {
			continue
		}
		name := string(kind)
		if groups[name] == nil {
			order = append(order, name)
		}
		groups[name] = append(groups[name], k)
	}
	for _, name := range order {
		g := groups[name]
		for i, a := range g {
			for _, b := range g[i+1:] {
				if s.eq.find(a.t) == s.eq.find(b.t) || !agree(a.t, b.t) {
					continue
				}
				hyps := make([]int, len(a.t.Args))
				for j := range hyps {
					hyps[j] = -1
					x, y := a.t.Args[j], b.t.Args[j]
					if x.Sort == kernel.Int || x.Sort == kernel.Bool || x.Key() == y.Key() {
						continue
					}
					id, r := s.equate(x, y, max(a.gen, b.gen))
					if r != nil {
						return r
					}
					hyps[j] = id
				}
				step := &kernel.Step{Rule: kernel.Congruence, Hyps: hyps, Terms: []*kernel.Term{a.t, b.t}}
				if r := try(fmt.Sprintf("eq:%d:%d", a.t.Key(), b.t.Key()), max(a.gen, b.gen), step); r != nil {
					return r
				}
			}
		}
	}
	return nil
}

// mayAgree says that nothing known tells the arguments of a and b apart. Where
// truths are given in other words, all numbers have to be known to be equal.
func (s *search) mayAgree(a, b *kernel.Term) bool {
	words := false
	for i := range a.Args {
		x, y := a.Args[i], b.Args[i]
		if x.Key() == y.Key() {
			continue
		}
		if x.Sort == kernel.Int && s.refuted(kernel.Eq(x, y)) {
			return false
		}
		if x.Sort == kernel.Bool {
			if s.refuted(x) && s.refuted(s.not(y)) || s.refuted(s.not(x)) && s.refuted(y) {
				return false
			}
			words = true
		}
	}
	return !words || s.sameNumbers(a, b)
}

// mustAgree says that the arguments of a and b are known to be equal.
func (s *search) mustAgree(a, b *kernel.Term) bool {
	for i := range a.Args {
		x, y := a.Args[i], b.Args[i]
		if x.Sort != kernel.Bool || x.Key() == y.Key() {
			continue
		}
		if !(s.refuted(x) && s.refuted(y)) && !(s.refuted(s.not(x)) && s.refuted(s.not(y))) {
			return false
		}
	}
	return s.sameNumbers(a, b)
}

// sameNumbers says that all arguments that are numbers are known to be equal.
func (s *search) sameNumbers(a, b *kernel.Term) bool {
	for i := range a.Args {
		x, y := a.Args[i], b.Args[i]
		if x.Sort != kernel.Int || s.eq.find(x) == s.eq.find(y) {
			continue
		}
		if !s.numbersAgree(x, y) {
			return false
		}
	}
	return true
}

func (s *search) numbersAgree(x, y *kernel.Term) bool {
	e := s.bound(kernel.Eq(x, y))
	return e != nil && (s.written && !s.arith.feasible || s.arith.holds(e)) && s.refuted(kernel.Lt(x, y)) && s.refuted(kernel.Lt(y, x))
}

func (s *search) candidates(all *kernel.Term, terms []known) []known {
	bound := all.Args[0].Name
	var out []known
	seen := map[int]bool{}
	offer := func(w *kernel.Term, gen int) {
		if w != nil && !seen[w.Key()] {
			seen[w.Key()] = true
			out = append(out, known{w, gen})
		}
	}
	run := s.close && slices.ContainsFunc(readsOf(all.Args[1], bound, nil), func(p *kernel.Term) bool { return s.isRun(p.Args[0]) })
	named := false // that a term has the variable in it
	var visit func(p *kernel.Term)
	visit = func(p *kernel.Term) {
		if !p.Free()[bound] {
			return
		}
		divides := (p.Op == kernel.OpDiv || p.Op == kernel.OpMod) && p.Args[1].Free()[bound]
		if run && !(p.Op == kernel.OpAt && s.isRun(p.Args[0])) {
			// What the elements of a list made with for are matters where one of these is read.
			named = true
		} else if p.Op == kernel.OpAt || p.Op == kernel.OpApp || p.Op == kernel.OpSlice || divides {
			named = true
			s.looks += len(terms)
			for _, k := range terms {
				offer(s.match(p, k.t, bound), k.gen)
			}
			if s.thorough && p.Op == kernel.OpAt && p.Args[0].Closed() {
				see := func(at *kernel.Term, gen int) { offer(s.solve(p.Args[1], at, bound), gen) }
				s.elements(p.Args[0], terms, see)
				s.places(p.Args[0], terms, see)
			}
		}
		for _, a := range p.Args {
			visit(a)
		}
	}
	visit(all.Args[1])
	if !named {
		s.members(all, terms, offer)
	}
	return out
}

// members finds what to say a claim about all numbers for where these are only compared with
// the elements of a list, as in all(i in order for i in range(n)): no term has the number in
// it then. It says it for what another claim compares with the elements of a list, such as k
// in k in order, and for the elements in play of this list. Of numbers that are equal it takes
// one. What it says gives a new element for each list, equal to the number, which would go on
// without an end.
func (s *search) members(all *kernel.Term, terms []known, offer func(w *kernel.Term, gen int)) {
	bound, seen := all.Args[0].Name, map[int]bool{}
	see := func(w *kernel.Term, gen int) {
		if w != nil && !seen[s.eq.find(w)] {
			seen[s.eq.find(w)] = true
			offer(w, gen)
		}
	}
	for _, c := range s.compared(all.Args[1]) {
		if !c.with.Free()[bound] {
			continue
		}
		s.looks += len(s.alls) + len(terms)
		for _, id := range s.alls {
			if f := s.scope[id]; f != all {
				for _, o := range s.compared(f) {
					if o.with.Closed() {
						see(s.solve(c.with, o.with, bound), s.gens[id])
					}
				}
			}
		}
		for _, k := range terms {
			if k.t.Op == kernel.OpAt && k.t.Sort == kernel.Int && c.list.Closed() && s.eq.find(k.t.Args[0]) == s.eq.find(c.list) {
				see(s.solve(c.with, k.t, bound), k.gen)
			}
		}
	}
}

// comparison is of a number with each element of a list.
type comparison struct{ list, with *kernel.Term }

// compared lists those in a claim.
func (s *search) compared(t *kernel.Term) (out []comparison) {
	if of, ok := s.comparisons[t.Key()]; ok {
		return of
	}
	if t.Op == kernel.OpForall {
		at := t.Args[0].Name
		var visit func(p *kernel.Term)
		visit = func(p *kernel.Term) {
			if p.Op == kernel.OpEq && p.Args[0].Sort == kernel.Int {
				for i, a := range p.Args {
					if a.Op == kernel.OpAt && a.Args[1].Op == kernel.OpVar && a.Args[1].Name == at && !p.Args[1-i].Free()[at] {
						out = append(out, comparison{a.Args[0], p.Args[1-i]})
					}
				}
			}
			if p.Op == kernel.OpNot || p.Op == kernel.OpOr || p.Op == kernel.OpAnd {
				for _, a := range p.Args {
					visit(a)
				}
			}
		}
		visit(t.Args[1])
	}
	if t.Op != kernel.OpForall || len(out) == 0 {
		for _, a := range t.Args {
			if a.Sort == kernel.Bool {
				out = append(out, s.compared(a)...)
			}
		}
	}
	s.comparisons[t.Key()] = out
	return out
}

// places names those places in a part of a list where elements in play of the
// whole list are: l[i] is l[a:b][i - a]. A claim about the elements of a part is
// said of the whole list where the part is written out, and of the part where it
// has a name, so that both forms meet.
func (s *search) places(list *kernel.Term, terms []known, see func(at *kernel.Term, gen int)) {
	for _, m := range s.eq.group(s.eq.rootOf(list)) {
		if m.Op != kernel.OpSlice || s.whole(m) {
			continue
		}
		s.looks += len(terms)
		for _, k := range terms {
			if k.t.Op == kernel.OpAt && s.eq.find(k.t.Args[0]) == s.eq.find(m.Args[0]) {
				see(simplify(kernel.Sub(k.t.Args[1], m.Args[1])), k.gen)
			}
		}
	}
}

// elements names places in a joined list: its last element, and where the
// elements in play of its two parts are.
func (s *search) elements(list *kernel.Term, terms []known, see func(at *kernel.Term, gen int)) {
	for _, m := range s.eq.group(s.eq.rootOf(list)) {
		if m.Op != kernel.OpPush && m.Op != kernel.OpConcat {
			continue
		}
		size := kernel.Len(m.Args[0])
		if m.Op == kernel.OpPush {
			see(size, 0)
		}
		for _, k := range terms {
			if k.t.Op != kernel.OpAt {
				continue
			}
			if s.eq.find(k.t.Args[0]) == s.eq.find(m.Args[0]) {
				see(k.t.Args[1], k.gen)
			}
			if m.Op == kernel.OpConcat && s.eq.find(k.t.Args[0]) == s.eq.find(m.Args[1]) {
				see(simplify(kernel.Add(size, k.t.Args[1])), k.gen)
			}
		}
	}
}

// replaced names the places in a list of which an element was replaced: that one,
// and where elements in play of the list before are. The list can be a part of one
// that was changed so. In long functions lists are changed many times, so this
// leads away from other proofs and is for when nothing else is left.
func (s *search) replaced(all *kernel.Term, terms []known) []known {
	bound := all.Args[0].Name
	var out []known
	for _, p := range readsOf(all.Args[1], bound, nil) {
		see := func(at *kernel.Term, gen int) {
			if w := s.solve(p.Args[1], at, bound); w != nil {
				out = append(out, known{w, gen})
			}
		}
		s.changes(p.Args[0], terms, see)
		for _, m := range s.eq.group(s.eq.rootOf(p.Args[0])) {
			if m.Op == kernel.OpSlice && !s.whole(m) {
				s.changes(m.Args[0], terms, func(at *kernel.Term, gen int) { see(simplify(kernel.Sub(at, m.Args[1])), gen) })
			}
		}
	}
	return out
}

func (s *search) changes(list *kernel.Term, terms []known, see func(at *kernel.Term, gen int)) {
	for _, m := range s.eq.group(s.eq.rootOf(list)) {
		if m.Op != kernel.OpSet {
			continue
		}
		see(m.Args[1], 0)
		s.looks += len(terms)
		for _, k := range terms {
			if k.t.Op == kernel.OpAt && s.eq.find(k.t.Args[0]) == s.eq.find(m.Args[0]) {
				see(k.t.Args[1], k.gen)
			}
		}
	}
}

// match finds the value of the variable bound that makes p the term t. A variable within a
// constructor, as in f(Slot(k, k + n)), is found by what is known to be made so.
func (s *search) match(p, t *kernel.Term, bound string) *kernel.Term {
	if p.Op != t.Op || p.Name != t.Name || p.Sort != t.Sort || p.Variant != t.Variant || len(p.Args) != len(t.Args) {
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
		var w *kernel.Term
		switch {
		case a.Sort == kernel.Int:
			w = s.solve(a, t.Args[i], bound)
		case a.Op == kernel.OpCon:
			w = s.madeAs(a, t.Args[i], bound)
		default:
			continue
		}
		if w == nil || found != nil && found.Key() != w.Key() {
			return nil
		}
		found = w
	}
	return found
}

// madeAs matches a constructor with a value.
func (s *search) madeAs(con, value *kernel.Term, bound string) *kernel.Term {
	if w := s.match(con, value, bound); w != nil {
		return w
	}
	for _, m := range s.eq.group(s.eq.rootOf(value)) {
		if s.looks++; m != value {
			if w := s.match(con, m, bound); w != nil {
				return w
			}
		}
	}
	return nil
}

func (s *search) same(a, b *kernel.Term) bool {
	return s.eq.find(a) == s.eq.find(b) || a.Sort == kernel.Int && b.Sort == kernel.Int && s.refuted(kernel.Not(kernel.Eq(a, b)))
}

type solving struct {
	pattern, target int
	bound           string
}

func (s *search) solve(pattern, target *kernel.Term, bound string) *kernel.Term {
	k := solving{pattern.Key(), target.Key(), bound}
	w, ok := s.solved[k]
	if !ok {
		w = Solve(pattern, target, bound)
		s.solved[k] = w
	}
	return w
}

// Solve finds the value of the variable bound that makes pattern the target, if
// what the variable is multiplied by divides all of the rest.
func Solve(pattern, target *kernel.Term, bound string) *kernel.Term {
	v := kernel.Var(bound, kernel.Int)
	c := pattern.Poly().Of(v.Key())
	if c == nil || c.Sign() == 0 {
		return nil
	}
	rest := kernel.Sub(target, kernel.Sub(pattern, kernel.Mul(kernel.BigNum(c), v))).Poly()
	over := func(n *big.Int) (*kernel.Term, bool) {
		q, r := new(big.Int).QuoRem(n, c, new(big.Int))
		return kernel.BigNum(q), r.Sign() == 0
	}
	n, ok := over(rest.Const)
	if !ok {
		return nil
	}
	parts := []*kernel.Term{n}
	for _, x := range rest.Parts {
		by, ok := over(x.By)
		if !ok || !x.Atom.Closed() {
			return nil
		}
		parts = append(parts, kernel.Mul(by, x.Atom))
	}
	return simplify(kernel.Add(parts...))
}

func simplify(t *kernel.Term) *kernel.Term {
	p := t.Poly()
	var parts []*kernel.Term
	for _, x := range p.Parts {
		if x.By.Cmp(big.NewInt(1)) == 0 {
			parts = append(parts, x.Atom)
		} else {
			parts = append(parts, kernel.Mul(kernel.BigNum(x.By), x.Atom))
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
