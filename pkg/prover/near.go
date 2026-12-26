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
	// worthChoosing is how many times more facts there have to be than a try looks
	// at. With fewer, it would repeat what the tries with all facts do.
	worthChoosing = 3
)

// order lists the facts that a try looks at: all of them as they stand, or the
// nearest to the goal, which is the last fact, from the goal on.
func (n *notes) order(facts []*kernel.Term, near int) []int {
	if near == 0 || near >= len(facts) {
		all := make([]int, len(facts))
		for i := range all {
			all[i] = i
		}
		return all
	}
	if n.near == nil {
		n.near = nearest(facts, mostNear)
	}
	return n.near[:min(near, len(n.near))]
}

// nearest gives the facts that have most to do with the last one. In a long
// function hundreds are known, and those that a proof does not need lead the
// search away from it long before all are looked at.
//
// A fact is near if it speaks of the same terms as the goal, or as facts that are
// near themselves. A term that few facts speak of counts for more. By its share of
// such terms a small fact wins, and by their number a large one, and proofs need
// both, so the two take turns.
func nearest(facts []*kernel.Term, most int) []int {
	about, count, known := make([][]int, len(facts)), map[int]int{}, map[int]bool{}
	for i, f := range slices.Backward(facts) {
		if known[f.Key()] || idle(f) {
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
