package prover

import (
	"math"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

const (
	// mostNear is how many facts at most a try asks for that does not look at all.
	mostNear = 40
	// fade is what is left of nearness from one fact to the next.
	fade = 0.7
)

// order lists the facts that a try looks at: all that are not moot, or the
// nearest to the goal, which is the last fact, from the goal on.
func (n *notes) order(env *kernel.Env, facts []*kernel.Term, near int) []int {
	if n.moot == nil {
		n.moot = moot(env, facts)
	}
	if near == 0 || near+n.plainly >= len(facts)-len(n.moot) {
		all := make([]int, 0, len(facts))
		for i := range facts {
			if !n.moot[i] {
				all = append(all, i)
			}
		}
		return all
	}
	if n.near == nil {
		n.near = nearest(facts, n.moot, mostNear)
		if n.joins {
			n.near, n.plainly = ofTheSame(facts, n.moot, n.near)
		}
	}
	return n.near[:min(near+n.plainly, len(n.near))]
}

const (
	// mostPlain is how many facts about the variables of the goal alone come with it.
	mostPlain = 6
	// mostSame is how many facts about calls of what the goal calls come before the nearest.
	mostSame = 3
)

// ofTheSame puts two kinds of facts right after the goal, the latest first. What conditions say of
// its variables alone takes next to nothing, so it counts for nothing. And what a lemma says of
// another call of the function that the goal is about may only be written differently.
func ofTheSame(facts []*kernel.Term, without map[int]bool, near []int) (all []int, plain int) {
	goal := facts[len(facts)-1]
	out := near[:1:1]
	pick := func(most int, fits func(f *kernel.Term) bool) {
		for i := len(facts) - 2; i >= 0 && most > 0; i-- {
			if !without[i] && !slices.Contains(out, i) && fits(facts[i]) {
				out, most = append(out, i), most-1
			}
		}
	}
	free := goal.Free()
	var ofThem func(f *kernel.Term) bool
	ofThem = func(f *kernel.Term) bool {
		if f.Op == kernel.OpAnd {
			return slices.ContainsFunc(f.Args, ofThem)
		}
		for v := range f.Free() {
			if !free[v] {
				return false
			}
		}
		return len(f.Free()) > 0 && callsNothing(f)
	}
	pick(mostPlain, ofThem)
	plain = len(out) - 1
	if name := called(goal); name != "" {
		pick(mostSame, func(f *kernel.Term) bool { return called(f) == name })
	}
	for _, i := range near[1:] {
		if !slices.Contains(out, i) {
			out = append(out, i)
		}
	}
	return out, plain
}

// callsNothing says that t is about variables and numbers, without calls and lists.
func callsNothing(t *kernel.Term) bool {
	return !has(t, func(t *kernel.Term) bool {
		return t.Op == kernel.OpApp || t.Op == kernel.OpForall || t.Op == kernel.OpIte || t.Sort.Elem() != ""
	})
}

// has says whether is holds of t or of a part of it. It looks at each part once.
func has(t *kernel.Term, is func(*kernel.Term) bool) bool {
	been := map[*kernel.Term]bool{}
	var in func(t *kernel.Term) bool
	in = func(t *kernel.Term) bool {
		if been[t] {
			return false
		}
		been[t] = true
		return is(t) || slices.ContainsFunc(t.Args, in)
	}
	return in(t)
}

// called names the function that f says something of a call of, or none.
func called(f *kernel.Term) string {
	if f.Op == kernel.OpNot {
		f = f.Args[0]
	}
	if f.Op == kernel.OpEq {
		if f.Args[0].Op != kernel.OpApp {
			f = f.Args[1]
		} else {
			f = f.Args[0]
		}
	}
	if f.Op != kernel.OpApp {
		return ""
	}
	return f.Name
}

// nearest gives the facts that have most to do with the last one. In a long
// function hundreds are known, and those that a proof does not need lead the
// search away from it long before all are looked at.
//
// A fact is near if it speaks of the same terms as the goal, or as facts that are
// near themselves. A term that few facts speak of counts for more. By its share of
// such terms a small fact wins, and by their number a large one, and proofs need
// both, so the two take turns.
func nearest(facts []*kernel.Term, without map[int]bool, most int) []int {
	about, count, known := make([][]int, len(facts)), map[int]int{}, map[int]bool{}
	for i, f := range slices.Backward(facts) {
		if without[i] || known[f.Key()] || idle(f) {
			continue
		}
		known[f.Key()] = true
		about[i] = speaks(f)
		for _, k := range about[i] {
			count[k]++
		}
	}
	rare := make(map[int]float64, len(count))
	for k, c := range count {
		rare[k] = 1 / math.Sqrt(float64(c))
	}
	size := make([]float64, len(facts))
	for i, ks := range about {
		for _, k := range ks {
			size[i] += rare[k]
		}
	}
	near := map[int]float64{}
	take := func(i int, how float64) {
		for _, k := range about[i] {
			near[k] = max(near[k], how)
		}
		about[i] = nil
	}
	goal := len(facts) - 1
	out := []int{goal}
	take(goal, 1)
	for len(out) < most {
		best, at := 0.0, -1
		for i, ks := range about {
			sum := 0.0
			for _, k := range ks {
				sum += rare[k] * near[k]
			}
			if sum == 0 {
				continue
			}
			score := sum / size[i]
			if len(out)%2 == 0 {
				score = sum / math.Sqrt(size[i])
			}
			// Of two that are as near, the later one is about what was done last.
			if score >= best {
				best, at = score, i
			}
		}
		if at < 0 {
			break
		}
		out = append(out, at)
		take(at, min(1, best)*fade)
	}
	return out
}

// idle says that a fact tells nothing, such as x == x.
func idle(f *kernel.Term) bool {
	switch f.Op {
	case kernel.OpTrue:
		return true
	case kernel.OpEq:
		return f.Args[0].Key() == f.Args[1].Key()
	case kernel.OpAnd:
		return !slices.ContainsFunc(f.Args, func(a *kernel.Term) bool { return !idle(a) })
	}
	return false
}

// speaks lists the terms in f that have a value of their own, each once: no
// numbers, no sums, no truths and nothing about any number of a range.
func speaks(f *kernel.Term) []int {
	var out []int
	seen, been := map[int]bool{}, map[*kernel.Term]bool{}
	var in func(t *kernel.Term)
	in = func(t *kernel.Term) {
		if been[t] {
			return
		}
		been[t] = true
		for _, a := range t.Args {
			in(a)
		}
		switch t.Op {
		case kernel.OpNum, kernel.OpAdd, kernel.OpMul, kernel.OpEmpty, kernel.OpForall,
			kernel.OpTrue, kernel.OpFalse, kernel.OpLe, kernel.OpEq, kernel.OpNot, kernel.OpAnd, kernel.OpOr:
			return
		}
		if k := t.Key(); t.Closed() && !seen[k] {
			seen[k] = true
			out = append(out, k)
		}
	}
	in(f)
	return out
}

// withOrigins adds to some facts those that say what the variables of the goal were made with,
// as m == Map.put(old, k, v) does. A law says something of the goal only together with these.
func withOrigins(facts []*kernel.Term, near []int) []int {
	free := facts[len(facts)-1].Free()
	out := slices.Clone(near)
	for i, f := range facts {
		if f.Op == kernel.OpEq && f.Args[0].Op == kernel.OpVar && f.Args[1].Op == kernel.OpApp && free[f.Args[0].Name] && !slices.Contains(out, i) {
			out = append(out, i)
		}
	}
	return out
}
