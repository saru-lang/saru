package prover

import (
	"math/big"
	"sort"

	"github.com/saltbo/attest/pkg/kernel"
)

type limit struct {
	at     *big.Rat
	reason kernel.Coef
}

// simplex decides rational feasibility of bounds on linear forms and explains
// each conflict as a combination of the facts that caused it.
type simplex struct {
	vars   map[string]int
	atoms  map[int]int
	rows   map[int]map[int]*big.Rat
	val    []*big.Rat
	lo, hi []*limit
	undo   []func()
	work   int
}

func newSimplex() *simplex {
	return &simplex{vars: map[string]int{}, atoms: map[int]int{}, rows: map[int]map[int]*big.Rat{}}
}

func (s *simplex) fresh() int {
	s.val = append(s.val, new(big.Rat))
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
	sort.Ints(keys)
	return keys
}

func (s *simplex) form(coef map[int]*big.Int, keys []int, sign int) int {
	if len(keys) == 1 && coef[keys[0]].IsInt64() && coef[keys[0]].Int64() == int64(sign) {
		return s.atom(keys[0])
	}
	name := ""
	for _, k := range keys {
		c := new(big.Int).Mul(coef[k], big.NewInt(int64(sign)))
		name += c.String() + "*" + big.NewInt(int64(k)).String() + "+"
	}
	if v, ok := s.vars[name]; ok {
		return v
	}
	row := map[int]*big.Rat{}
	for _, k := range keys {
		c := new(big.Rat).SetInt(new(big.Int).Mul(coef[k], big.NewInt(int64(sign))))
		a := s.atom(k)
		if r, basic := s.rows[a]; basic {
			addRow(row, r, c)
		} else {
			addRow(row, map[int]*big.Rat{a: big.NewRat(1, 1)}, c)
		}
	}
	v := s.fresh()
	s.vars[name] = v
	for x, c := range row {
		s.val[v].Add(s.val[v], new(big.Rat).Mul(c, s.val[x]))
	}
	s.rows[v] = row
	return v
}

func addRow(dst, src map[int]*big.Rat, by *big.Rat) {
	for x, c := range src {
		sum := new(big.Rat).Mul(c, by)
		if old := dst[x]; old != nil {
			sum.Add(sum, old)
		}
		if sum.Sign() == 0 {
			delete(dst, x)
		} else {
			dst[x] = sum
		}
	}
}

func (s *simplex) mark() int { return len(s.undo) }

func (s *simplex) reset(mark int) {
	for len(s.undo) > mark {
		s.undo[len(s.undo)-1]()
		s.undo = s.undo[:len(s.undo)-1]
	}
}

func (s *simplex) assert(hyp int, b *kernel.Bound) []kernel.Coef {
	one := big.NewRat(1, 1)
	if len(b.Coef) == 0 {
		switch {
		case b.Const.Sign() < 0:
			return []kernel.Coef{{Hyp: hyp, By: one}}
		case b.Exact && b.Const.Sign() > 0:
			return []kernel.Coef{{Hyp: hyp, By: big.NewRat(-1, 1)}}
		}
		return nil
	}
	keys := sortedKeys(b.Coef)
	sign := b.Coef[keys[0]].Sign()
	v := s.form(b.Coef, keys, sign)
	at := new(big.Rat).Mul(b.Const, big.NewRat(int64(-sign), 1))
	if b.Exact {
		if c := s.lower(v, at, kernel.Coef{Hyp: hyp, By: big.NewRat(int64(sign), 1)}); c != nil {
			return c
		}
		return s.upper(v, at, kernel.Coef{Hyp: hyp, By: big.NewRat(int64(-sign), 1)})
	}
	if sign > 0 {
		return s.lower(v, at, kernel.Coef{Hyp: hyp, By: one})
	}
	return s.upper(v, at, kernel.Coef{Hyp: hyp, By: one})
}

func (s *simplex) lower(v int, at *big.Rat, why kernel.Coef) []kernel.Coef {
	if s.lo[v] != nil && s.lo[v].at.Cmp(at) >= 0 {
		return nil
	}
	if s.hi[v] != nil && s.hi[v].at.Cmp(at) < 0 {
		return []kernel.Coef{why, s.hi[v].reason}
	}
	old := s.lo[v]
	s.undo = append(s.undo, func() { s.lo[v] = old })
	s.lo[v] = &limit{at, why}
	if _, basic := s.rows[v]; !basic && s.val[v].Cmp(at) < 0 {
		s.move(v, at)
	}
	return nil
}

func (s *simplex) upper(v int, at *big.Rat, why kernel.Coef) []kernel.Coef {
	if s.hi[v] != nil && s.hi[v].at.Cmp(at) <= 0 {
		return nil
	}
	if s.lo[v] != nil && s.lo[v].at.Cmp(at) > 0 {
		return []kernel.Coef{why, s.lo[v].reason}
	}
	old := s.hi[v]
	s.undo = append(s.undo, func() { s.hi[v] = old })
	s.hi[v] = &limit{at, why}
	if _, basic := s.rows[v]; !basic && s.val[v].Cmp(at) > 0 {
		s.move(v, at)
	}
	return nil
}

func (s *simplex) move(v int, to *big.Rat) {
	delta := new(big.Rat).Sub(to, s.val[v])
	s.val[v] = to
	for b, row := range s.rows {
		if c := row[v]; c != nil {
			s.val[b] = new(big.Rat).Add(s.val[b], new(big.Rat).Mul(c, delta))
		}
	}
}

// holds says whether the current assignment, which meets every bound after a
// check without conflict, also meets b.
func (s *simplex) holds(b *kernel.Bound) bool {
	sum := new(big.Rat).Set(b.Const)
	for k, c := range b.Coef {
		v, ok := s.atoms[k]
		if !ok {
			return false
		}
		sum.Add(sum, new(big.Rat).Mul(new(big.Rat).SetInt(c), s.val[v]))
	}
	return sum.Sign() == 0 || !b.Exact && sum.Sign() > 0
}

func (s *simplex) check() []kernel.Coef {
	for {
		b, low := -1, false
		for v := range s.val {
			if _, basic := s.rows[v]; !basic {
				continue
			}
			if s.lo[v] != nil && s.val[v].Cmp(s.lo[v].at) < 0 {
				b, low = v, true
				break
			}
			if s.hi[v] != nil && s.val[v].Cmp(s.hi[v].at) > 0 {
				b = v
				break
			}
		}
		if b < 0 {
			return nil
		}
		row := s.rows[b]
		pivot := -1
		for _, x := range sortedKeys(row) {
			if up := (row[x].Sign() > 0) == low; up && (s.hi[x] == nil || s.val[x].Cmp(s.hi[x].at) < 0) ||
				!up && (s.lo[x] == nil || s.val[x].Cmp(s.lo[x].at) > 0) {
				pivot = x
				break
			}
		}
		target := s.hi[b]
		if low {
			target = s.lo[b]
		}
		if pivot < 0 {
			why := []kernel.Coef{target.reason}
			for _, x := range sortedKeys(row) {
				blocker := s.lo[x]
				if (row[x].Sign() > 0) == low {
					blocker = s.hi[x]
				}
				by := new(big.Rat).Mul(new(big.Rat).Abs(row[x]), blocker.reason.By)
				why = append(why, kernel.Coef{Hyp: blocker.reason.Hyp, By: by})
			}
			return why
		}
		delta := new(big.Rat).Sub(target.at, s.val[b])
		s.move(pivot, new(big.Rat).Add(s.val[pivot], delta.Quo(delta, row[pivot])))
		s.pivot(b, pivot)
	}
}

func (s *simplex) pivot(b, x int) {
	s.work += len(s.rows)
	row := s.rows[b]
	delete(s.rows, b)
	inv := new(big.Rat).Inv(row[x])
	solved := map[int]*big.Rat{b: inv}
	for y, c := range row {
		if y != x {
			solved[y] = new(big.Rat).Neg(new(big.Rat).Mul(c, inv))
		}
	}
	for _, r := range s.rows {
		if c := r[x]; c != nil {
			delete(r, x)
			addRow(r, solved, c)
		}
	}
	s.rows[x] = solved
}
