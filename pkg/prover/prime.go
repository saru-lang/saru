package prover

import (
	"maps"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// lucas proves that n is prime from the primes known to divide n - 1, with
// the smallest witness that the theorem of Lucas takes.
func (s *search) lucas(n *kernel.Term, gen int) *result {
	p := n.Num
	if p.Cmp(big.NewInt(2)) < 0 {
		return nil
	}
	one := big.NewInt(1)
	less := new(big.Int).Sub(p, one)
	rest := new(big.Int).Set(less)
	terms := []*kernel.Term{n, nil}
	var hyps []int
	for _, id := range slices.Sorted(maps.Keys(s.scope)) {
		q := kernel.PrimeIn(s.env, s.scope[id])
		if q == nil || q.Num.Cmp(big.NewInt(2)) < 0 {
			continue
		}
		quo, r := new(big.Int).QuoRem(rest, q.Num, new(big.Int))
		if r.Sign() != 0 {
			continue
		}
		for r.Sign() == 0 {
			rest.Set(quo)
			quo.QuoRem(rest, q.Num, r)
		}
		terms, hyps = append(terms, q), append(hyps, id)
	}
	if rest.Cmp(one) != 0 {
		return nil
	}
	for a := int64(1); a < 1000 && big.NewInt(a).Cmp(p) < 0; a++ {
		w := big.NewInt(a)
		if new(big.Int).Exp(w, less, p).Cmp(one) != 0 {
			continue
		}
		ok := true
		for _, q := range terms[2:] {
			if new(big.Int).Exp(w, new(big.Int).Quo(less, q.Num), p).Cmp(one) == 0 {
				ok = false
				break
			}
		}
		if ok {
			terms[1] = kernel.BigNum(w)
			return s.take(&kernel.Step{Rule: kernel.Lucas, Hyps: hyps, Terms: terms}, gen)
		}
	}
	return nil
}
