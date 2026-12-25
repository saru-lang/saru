package kernel

import "math/big"

// Prime says that n has no divisor from 2 to n - 1, in the words that
// all(n % d != 0 for d in range(2, n)) has.
func Prime(n *Term) *Term {
	d := Var("#1", Int)
	return Forall(d, Or(Not(Le(Num(2), d)), Not(Lt(d, n)), Not(Eq(Mod(n, d), Num(0)))))
}

// PrimeIn gives the number that f says is prime: f is Prime of it, or a call
// of a definition that says so among the facts it joins.
func PrimeIn(env *Env, f *Term) *Term {
	if f.Op == OpApp {
		def := env.Defs[f.Name]
		if def == nil || def.Body == nil || len(def.Params) != len(f.Args) || len(f.Args) != 1 || f.Args[0].Op != OpNum {
			return nil
		}
		f = Reduce(def.at(def.Body, f))
		parts := []*Term{f}
		if f.Op == OpAnd {
			parts = f.Args
		}
		for _, p := range parts {
			if p.Op == OpForall {
				if n := PrimeIn(env, p); n != nil {
					return n
				}
			}
		}
		return nil
	}
	if f.Op != OpForall || f.Args[1].Op != OpOr || len(f.Args[1].Args) != 3 {
		return nil
	}
	last := f.Args[1].Args[2]
	if last.Op != OpNot || last.Args[0].Op != OpEq || last.Args[0].Args[0].Op != OpMod {
		return nil
	}
	n := last.Args[0].Args[0].Args[0]
	if n.Op != OpNum || Prime(n).Key() != f.Key() {
		return nil
	}
	return n
}

// lucas is the theorem of Lucas: p is prime when there is an a with
// a**(p - 1) % p == 1 and a**((p - 1) / q) % p != 1 for each prime q that
// divides p - 1, for then a has p - 1 powers that differ modulo p. The terms
// are p, a and the primes q, and the facts say that each q is prime.
func lucas(env *Env, scope map[int]*Term, s *Step) ([][]*Term, error) {
	if len(s.Terms) < 2 || len(s.Hyps) != len(s.Terms)-2 {
		return refuse("a number, a witness and the primes that divide one less than it")
	}
	for _, t := range s.Terms {
		if t.Op != OpNum || t.Num.Sign() < 0 || t.Num.BitLen() > maxBits {
			return refuse("whole numbers that are not too long")
		}
	}
	p, a := s.Terms[0].Num, s.Terms[1].Num
	one := big.NewInt(1)
	if p.Cmp(big.NewInt(2)) < 0 || a.Sign() == 0 || a.Cmp(p) >= 0 {
		return refuse("a number above 1 and a witness below it")
	}
	less := new(big.Int).Sub(p, one)
	rest := new(big.Int).Set(less)
	seen := map[string]bool{}
	for i, t := range s.Terms[2:] {
		q := t.Num
		if q.Cmp(big.NewInt(2)) < 0 || seen[q.String()] {
			return refuse("distinct primes")
		}
		seen[q.String()] = true
		if f := scope[s.Hyps[i]]; f == nil || PrimeIn(env, f) == nil || PrimeIn(env, f).Key() != t.Key() {
			return refuse("the fact that each of them is prime")
		}
		quo, r := new(big.Int).QuoRem(rest, q, new(big.Int))
		if r.Sign() != 0 {
			return refuse("primes that divide one less than the number")
		}
		for r.Sign() == 0 {
			rest.Set(quo)
			quo.QuoRem(rest, q, r)
		}
		if new(big.Int).Exp(a, new(big.Int).Quo(less, q), p).Cmp(one) == 0 {
			return refuse("a witness with no power of 1 before the last")
		}
	}
	if rest.Cmp(one) != 0 {
		return refuse("all the primes that divide one less than the number")
	}
	if new(big.Int).Exp(a, less, p).Cmp(one) != 0 {
		return refuse("a witness whose power is 1")
	}
	return [][]*Term{{Prime(s.Terms[0])}}, nil
}
