package prover

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// An equation such as 64*i + j == 64*q + k tells what i - q is where j - k lies between -64 and 64,
// since i - q is a whole number. A quotient and a rest by a number say such an equation of what is
// divided: a == 64*(a // 64) + a % 64. The arithmetic goes by fractions, for which i - q may be any
// between two whole numbers, so it does not see that by itself.

// mostScales is how many numbers in an equation are looked at as the one that the rest is less than.
const mostScales = 3

// multiples finds such numbers, and says so of each once.
func (s *search) multiples(terms []known, try maker) *result {
	isNought := func(times *kernel.Term, gen int) *result {
		for _, n := range []int64{0, -1} {
			at := kernel.Num(n)
			if r := try(fmt.Sprintf("times:%d:%d", times.Key(), n), gen, &kernel.Step{Rule: kernel.Decide, Terms: []*kernel.Term{times, at}}); r != nil {
				return r
			}
		}
		return nil
	}
	is := func(of []nought, gen int) *result {
		for _, n := range of {
			if s.tooLong() {
				return nil
			}
			if s.refuted(n.more) && s.refuted(n.less) {
				if r := isNought(n.times, gen); r != nil {
					return r
				}
			}
		}
		return nil
	}
	var divided []known
	for _, k := range terms {
		if t := k.t; t.Op == kernel.OpDiv && s.native[t.Key()] && t.Args[1].Op == kernel.OpNum && t.Args[1].Num.Cmp(big.NewInt(1)) > 0 {
			divided = append(divided, k)
		}
	}
	for _, id := range s.scaled {
		if r := is(s.scalesIn(s.scope[id]), s.gens[id]); r != nil {
			return r
		}
	}
	if len(divided) > 0 {
		for _, id := range sortedKeys(s.scope) { // between two multiples that follow each other there is one quotient
			f := s.scope[id]
			if f.Op != kernel.OpLe {
				continue
			}
			for _, k := range divided {
				near := s.quotientNear(k.t, f)
				if near == nil || s.eq.find(near) == s.eq.find(k.t) || !s.once(fmt.Sprintf("near:%d:%d", k.t.Key(), f.Key())) || !s.isNought(kernel.Sub(k.t, near)) {
					continue
				}
				if r := isNought(simplify(kernel.Sub(k.t, near)), k.gen); r != nil {
					return r
				}
			}
		}
	}
	for _, k := range terms { // what is divided may have another name
		t := k.t
		if t.Op != kernel.OpDiv && t.Op != kernel.OpMod || t.Args[1].Op != kernel.OpNum || t.Args[1].Num.Sign() <= 0 {
			continue
		}
		x, by := t.Args[0], t.Args[1]
		for _, m := range s.eq.group(s.eq.rootOf(x)) {
			if m.Op != kernel.OpAdd && m.Op != kernel.OpMul || m.Key() == x.Key() ||
				!slices.ContainsFunc(m.Poly().Parts, func(p kernel.Part) bool { return new(big.Int).Rem(p.By, by.Num).Sign() == 0 }) {
				continue
			}
			of, known := s.restOf[[2]int{t.Key(), m.Key()}]
			if !known {
				if s.restOf == nil {
					s.restOf = map[[2]int][]nought{}
				}
				of = noughts(kernel.Sub(kernel.Sub(m, kernel.Mul(by, kernel.Div(x, by))), kernel.Mod(x, by)))
				s.restOf[[2]int{t.Key(), m.Key()}] = of
			}
			if r := is(of, k.gen); r != nil {
				return r
			}
		}
	}
	return nil
}

// quotientNear gives what a quotient is at least or at most by a fact that compares what is divided
// with a multiple, or nil.
func (s *search) quotientNear(t, le *kernel.Term) (near *kernel.Term) {
	// Nearly all facts speak of something else, or of too much.
	parts, first := append(slices.Clip(le.Args[0].Poly().Parts), le.Args[1].Poly().Parts...), t.Args[0].Poly().Parts
	if len(first) == 0 || len(parts) > mostScales+len(first) || !slices.ContainsFunc(parts, func(p kernel.Part) bool { return p.Key == first[0].Key }) {
		return nil
	}
	at := [2]int{t.Key(), le.Key()}
	near, known := s.nearOf[at]
	if known {
		return near
	}
	if s.nearOf == nil {
		s.nearOf = map[[2]int]*kernel.Term{}
	}
	defer func() { s.nearOf[at] = near }()
	x, by := t.Args[0], t.Args[1].Num
	for _, sign := range []int64{1, -1} {
		// The fact says that x is at least, or at most, what is left.
		rest := kernel.Mul(kernel.Num(-sign), kernel.Sub(kernel.Sub(le.Args[0], le.Args[1]), kernel.Mul(kernel.Num(sign), x))).Poly()
		if len(rest.Parts) == 0 || len(rest.Parts) > mostScales {
			continue
		}
		sum := []*kernel.Term{kernel.BigNum(new(big.Int).Div(rest.Const, by))}
		for _, p := range rest.Parts {
			if q, r := new(big.Int).QuoRem(p.By, by, new(big.Int)); r.Sign() == 0 {
				sum = append(sum, kernel.Mul(kernel.BigNum(q), p.Atom))
			}
		}
		if len(sum) == len(rest.Parts)+1 {
			return simplify(kernel.Add(sum...))
		}
	}
	return nil
}

// nought is a number of which an equation says that it is 0 if the rest is small enough, which it is
// where the number can be neither more nor less.
type nought struct {
	times, more, less *kernel.Term
	by                *big.Int // what times was divided by
}

// scalesIn gives those of an equation.
func (s *search) scalesIn(f *kernel.Term) []nought {
	of, known := s.scalesOf[f.Key()]
	if !known {
		isScaled := func(p kernel.Part) bool { return !p.By.IsInt64() || p.By.Int64() > 1 || p.By.Int64() < -1 }
		if a, b := f.Args[0].Poly().Parts, f.Args[1].Poly().Parts; len(a)+len(b) < 3 || !slices.ContainsFunc(a, isScaled) && !slices.ContainsFunc(b, isScaled) {
			return nil
		}
		if s.scalesOf == nil {
			s.scalesOf = map[int][]nought{}
		}
		of = noughts(kernel.Sub(f.Args[0], f.Args[1]))
		s.scalesOf[f.Key()] = of
	}
	return of
}

// noughts gives for each of the largest numbers that parts of a sum are multiplied by what these
// parts are divided by it, of a sum that is 0.
func noughts(sum *kernel.Term) (out []nought) {
	all := sum.Poly().Parts
	if len(all) < 3 {
		return nil // of two parts it is known what they divide
	}
	var scales []*big.Int
	for _, x := range all {
		n := new(big.Int).Abs(x.By)
		if n.Cmp(big.NewInt(1)) > 0 && !slices.ContainsFunc(scales, func(o *big.Int) bool { return o.Cmp(n) == 0 }) {
			scales = append(scales, n)
		}
	}
	slices.SortFunc(scales, func(a, b *big.Int) int { return b.Cmp(a) })
	for _, by := range scales[:min(len(scales), mostScales)] {
		var parts []*kernel.Term
		for _, x := range all {
			if q, r := new(big.Int).QuoRem(x.By, by, new(big.Int)); r.Sign() == 0 {
				parts = append(parts, kernel.Mul(kernel.BigNum(q), x.Atom))
			}
		}
		if len(parts) == len(all) {
			continue
		}
		if times := simplify(kernel.Add(parts...)); times.Op != kernel.OpNum {
			out = append(out, nought{times, kernel.Lt(kernel.Num(0), times), kernel.Lt(times, kernel.Num(0)), by})
		}
	}
	return out
}

// isNought says that a number is neither more nor less than 0.
func (s *search) isNought(n *kernel.Term) bool {
	return s.refuted(kernel.Lt(kernel.Num(0), n)) && s.refuted(kernel.Lt(n, kernel.Num(0)))
}

// inOtherPlaces says of two numbers such as 64*i + j and 64*q + k that they differ because j and k
// do or i and q do, where j and k are less than 64 apart.
func (s *search) inOtherPlaces(a, b *kernel.Term) bool {
	sum := kernel.Sub(a, b)
	return slices.ContainsFunc(noughts(sum), func(n nought) bool {
		rest, by := simplify(kernel.Sub(sum, kernel.Mul(kernel.BigNum(n.by), n.times))), kernel.BigNum(n.by)
		return (s.isOther(rest) || s.isOther(n.times)) && s.refuted(kernel.Le(by, rest)) && s.refuted(kernel.Le(rest, kernel.BigNum(new(big.Int).Neg(n.by))))
	})
}

// isOther says that a number is not 0.
func (s *search) isOther(n *kernel.Term) bool {
	of := n.Poly()
	if one := big.NewInt(1); len(of.Parts) == 2 && of.Const.Sign() == 0 && of.Parts[0].By.CmpAbs(one) == 0 && of.Parts[1].By.CmpAbs(one) == 0 &&
		of.Parts[0].By.Sign() != of.Parts[1].By.Sign() && s.differs(of.Parts[0].Atom, of.Parts[1].Atom) {
		return true
	}
	return s.refuted(kernel.Le(n, kernel.Num(0))) || s.refuted(kernel.Le(kernel.Num(0), n))
}
