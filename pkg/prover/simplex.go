package prover

import (
	"math/big"
	"math/bits"
	"slices"
	"strconv"

	"github.com/saru-lang/saru/pkg/kernel"
)

type limit struct {
	at     num
	reason kernel.Coef
}

// change is a bound of a variable that was replaced.
type change struct {
	v     int
	upper bool
	old   *limit
}

// share is a multiple of a variable.
type share struct {
	v  int
	by num
}

// The factors of a fact that is used once. Nobody changes them.
var one, less = big.NewRat(1, 1), big.NewRat(-1, 1)

func factor(sign int) *big.Rat {
	if sign < 0 {
		return less
	}
	return one
}

// simplex decides rational feasibility of bounds on linear forms and explains
// each conflict as a combination of the facts that caused it.
type simplex struct {
	vars  map[string]int
	atoms map[int]int
	// rows gives some variables as sums of others.
	rows []*row
	// spare holds rows that were replaced, for their memory.
	spare []*row
	// uses lists for each variable the rows that have it, and maybe some that
	// had it once.
	uses   [][]int32
	seen   []int
	turn   int
	val    []num
	lo, hi []*limit
	undo   []change
	// sums gives what a variable stands for, if it is not an atom.
	sums   [][]share
	points []*point
	// feasible says that the assignment at hand is known to meet all bounds.
	feasible bool
	// work counts what was done since the search last charged for it. Once it
	// is more than left, check stops without an answer.
	work, left int
	// exact says that it looks for the cheapest way, for Written, which has no limit. The other
	// searches count their steps, and these would be others.
	exact bool
}

func newSimplex() *simplex {
	return &simplex{vars: map[string]int{}, atoms: map[int]int{}}
}

func (s *simplex) fresh() int {
	s.val = append(s.val, whole(0))
	s.rows = append(s.rows, nil)
	s.sums = append(s.sums, nil)
	s.uses = append(s.uses, nil)
	s.seen = append(s.seen, 0)
	s.lo = append(s.lo, nil)
	s.hi = append(s.hi, nil)
	return len(s.val) - 1
}

func (s *simplex) atom(key int) int {
	v, ok := s.atoms[key]
	if !ok {
		v = s.fresh()
		s.atoms[key] = v
	}
	return v
}

func sortedKeys[V any](m map[int]V) []int {
	keys := make([]int, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	return keys
}

// form gives the variable that stands for a sum, or for its negative.
func (s *simplex) form(parts []kernel.Part, sign int) int {
	by := func(x *big.Int) num { return numOfInt(x).mul(whole(int64(sign))) }
	if len(parts) == 1 && parts[0].By.IsInt64() && parts[0].By.Int64() == int64(sign) {
		return s.atom(parts[0].Key)
	}
	var room [128]byte
	name := room[:0]
	for _, x := range parts {
		if c := by(x.By); c.d != 0 {
			name = strconv.AppendInt(name, c.n, 10)
		} else {
			name = c.big.Num().Append(name, 10)
		}
		name = append(strconv.AppendInt(append(name, '*'), int64(x.Key), 10), '+')
	}
	if v, ok := s.vars[string(name)]; ok {
		return v
	}
	sum, stands := &row{}, make([]share, len(parts))
	for i, x := range parts {
		a := s.atom(x.Key)
		stands[i] = share{a, by(x.By)}
		if r := s.rows[a]; r != nil {
			sum = sum.with(&row{}, r, by(x.By), -1)
		} else {
			sum = sum.with(&row{}, &row{[]int32{int32(a)}, []num{whole(1)}}, by(x.By), -1)
		}
	}
	v := s.fresh()
	s.vars[string(name)], s.sums[v] = v, stands
	for i, x := range sum.vars {
		s.val[v] = s.val[v].add(sum.by[i].mul(s.val[x]))
		s.uses[x] = append(s.uses[x], int32(v))
	}
	s.rows[v] = sum
	return v
}

func (s *simplex) mark() int { return len(s.undo) }

func (s *simplex) reset(mark int) {
	for len(s.undo) > mark {
		c := s.undo[len(s.undo)-1]
		s.undo = s.undo[:len(s.undo)-1]
		if c.upper {
			s.hi[c.v] = c.old
		} else {
			s.lo[c.v] = c.old
		}
	}
	s.forget()
}

func (s *simplex) assert(hyp int, b *kernel.Bound) []kernel.Coef {
	if len(b.Parts) == 0 {
		switch {
		case b.Const.Sign() < 0:
			return []kernel.Coef{{Hyp: hyp, By: one}}
		case b.Exact && b.Const.Sign() > 0:
			return []kernel.Coef{{Hyp: hyp, By: less}}
		}
		return nil
	}
	parts := b.Parts
	for _, x := range parts {
		s.atom(x.Key)
	}
	byAtom := func(x, y kernel.Part) int { return s.atoms[x.Key] - s.atoms[y.Key] }
	if !slices.IsSortedFunc(parts, byAtom) {
		parts = slices.Clone(parts)
		slices.SortFunc(parts, byAtom)
	}
	sign := parts[0].By.Sign()
	v := s.form(parts, sign)
	at := numOf(b.Const).mul(whole(int64(-sign)))
	if b.Exact {
		if c := s.lower(v, at, kernel.Coef{Hyp: hyp, By: factor(sign)}); c != nil {
			return c
		}
		return s.upper(v, at, kernel.Coef{Hyp: hyp, By: factor(-sign)})
	}
	if sign > 0 {
		return s.lower(v, at, kernel.Coef{Hyp: hyp, By: one})
	}
	return s.upper(v, at, kernel.Coef{Hyp: hyp, By: one})
}

func (s *simplex) lower(v int, at num, why kernel.Coef) []kernel.Coef {
	if s.lo[v] != nil && s.lo[v].at.cmp(at) >= 0 {
		return nil
	}
	if s.hi[v] != nil && s.hi[v].at.cmp(at) < 0 {
		return []kernel.Coef{why, s.hi[v].reason}
	}
	s.undo = append(s.undo, change{v, false, s.lo[v]})
	s.lo[v] = &limit{at, why}
	if s.val[v].cmp(at) < 0 {
		if s.rows[v] == nil {
			s.move(v, at)
		}
		s.feasible = false
	}
	return nil
}

func (s *simplex) upper(v int, at num, why kernel.Coef) []kernel.Coef {
	if s.hi[v] != nil && s.hi[v].at.cmp(at) <= 0 {
		return nil
	}
	if s.lo[v] != nil && s.lo[v].at.cmp(at) > 0 {
		return []kernel.Coef{why, s.lo[v].reason}
	}
	s.undo = append(s.undo, change{v, true, s.hi[v]})
	s.hi[v] = &limit{at, why}
	if s.val[v].cmp(at) > 0 {
		if s.rows[v] == nil {
			s.move(v, at)
		}
		s.feasible = false
	}
	return nil
}

func (s *simplex) move(v int, to num) {
	delta := to.sub(s.val[v])
	s.val[v] = to
	s.each(v, func(b int, c num) { s.val[b] = s.val[b].add(c.mul(delta)) })
}

// each visits the rows that have a variable.
func (s *simplex) each(x int, visit func(b int, by num)) {
	s.turn++
	s.work += 4 * len(s.uses[x])
	still := s.uses[x][:0]
	for _, b := range s.uses[x] {
		if s.rows[b] == nil || s.seen[b] == s.turn {
			continue
		}
		if c, ok := s.rows[b].of(x); ok {
			s.seen[b] = s.turn
			still = append(still, b)
			visit(int(b), c)
		}
	}
	s.uses[x] = still
}

// holds says whether the current assignment, which meets every bound after a
// check without conflict, also meets b.
func (s *simplex) holds(b *kernel.Bound) bool {
	s.work += 2 * len(b.Parts)
	sum := numOf(b.Const)
	for _, x := range b.Parts {
		v, ok := s.atoms[x.Key]
		if !ok {
			return false
		}
		sum = sum.add(numOfInt(x.By).mul(s.val[v]))
	}
	return sum.sign() == 0 || !b.Exact && sum.sign() > 0
}

// sureTurns is how often check takes the cheapest variable before it takes the first one each time.
// The cheapest may lead back to where it was, and the first one never does. What is found is the
// same with either.
const sureTurns = 1000

// cost says how much larger the rows become if they are written with one variable for another.
type cost struct {
	bits int // of the number that all are divided by, which is 0 for 1 and -1
	uses int
}

func (a cost) below(b cost) bool { return a.bits < b.bits || a.bits == b.bits && a.uses < b.uses }

func (s *simplex) costOf(x int, by num) cost {
	c := cost{0, len(s.uses[x])}
	switch {
	case by.d == 0:
		c.bits = by.big.Num().BitLen() + by.big.Denom().BitLen()
	case by.d != 1 || by.n != 1 && by.n != -1:
		c.bits = bits.Len64(uint64(max(by.n, -by.n))) + bits.Len64(uint64(by.d))
	}
	return c
}

func (s *simplex) check() []kernel.Coef {
	s.feasible = false
	for turns := 0; s.work <= s.left; turns++ {
		s.work += len(s.val) / 4
		b, low := -1, false
		for v := range s.val {
			if s.rows[v] == nil {
				continue
			}
			if s.lo[v] != nil && s.val[v].cmp(s.lo[v].at) < 0 {
				b, low = v, true
				break
			}
			if s.hi[v] != nil && s.val[v].cmp(s.hi[v].at) > 0 {
				b = v
				break
			}
		}
		if b < 0 {
			s.feasible = true
			return nil
		}
		sum := s.rows[b]
		pivot, factor, best := -1, num{}, cost{}
		for i, v := range sum.vars {
			x := int(v)
			if up := (sum.by[i].sign() > 0) == low; up && (s.hi[x] == nil || s.val[x].cmp(s.hi[x].at) < 0) ||
				!up && (s.lo[x] == nil || s.val[x].cmp(s.lo[x].at) > 0) {
				if takes := s.costOf(x, sum.by[i]); pivot < 0 || takes.below(best) {
					pivot, factor, best = x, sum.by[i], takes
				}
				if !s.exact || turns > sureTurns {
					break // the first one, with which it is known to end
				}
			}
		}
		target := s.hi[b]
		if low {
			target = s.lo[b]
		}
		if pivot < 0 {
			why := []kernel.Coef{target.reason}
			for i, x := range sum.vars {
				blocker := s.lo[x]
				if (sum.by[i].sign() > 0) == low {
					blocker = s.hi[x]
				}
				by := new(big.Rat).Mul(sum.by[i].abs().rat(), blocker.reason.By)
				why = append(why, kernel.Coef{Hyp: blocker.reason.Hyp, By: by})
			}
			return why
		}
		delta := target.at.sub(s.val[b]).mul(factor.inv())
		s.move(pivot, s.val[pivot].add(delta))
		s.pivot(b, pivot)
	}
	return nil
}

func (s *simplex) blank() *row {
	if len(s.spare) == 0 {
		return &row{}
	}
	r := s.spare[len(s.spare)-1]
	s.spare = s.spare[:len(s.spare)-1]
	return r
}

func (s *simplex) pivot(b, x int) {
	sum := s.rows[b]
	s.rows[b] = nil
	by, _ := sum.of(x)
	inv := by.inv()
	solved := s.blank()
	solved.vars, solved.by = solved.vars[:0], solved.by[:0]
	for i, y := range sum.vars {
		if int(y) != x {
			solved.vars, solved.by = append(solved.vars, y), append(solved.by, sum.by[i].mul(inv).neg())
		}
	}
	solved.set(b, inv)
	s.each(x, func(i int, c num) {
		old := s.rows[i]
		s.rows[i] = old.with(s.blank(), solved, c, x)
		s.work += 4*(len(old.vars)+len(solved.vars)) + 200*s.rows[i].large()
		for _, y := range solved.vars {
			if _, had := old.of(int(y)); !had {
				s.uses[y] = append(s.uses[y], int32(i))
			}
		}
		s.spare = append(s.spare, old)
	})
	s.spare = append(s.spare, sum)
	s.uses[x] = s.uses[x][:0]
	s.rows[x] = solved
	for _, y := range solved.vars {
		s.uses[y] = append(s.uses[y], int32(x))
	}
}
