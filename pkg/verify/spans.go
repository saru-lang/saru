package verify

import (
	"math/big"

	"github.com/saru-lang/saru/pkg/kernel"
)

// span is the numbers from low to high, where nil is no bound.
type span struct{ low, high *big.Int }

// spans has what facts say of single terms by their size: that they are not below or
// not above a number.
type spans map[int]span

func spansOf(facts []*kernel.Term) spans {
	s := spans{}
	for _, f := range facts {
		s.note(f)
	}
	return s
}

func (s spans) note(f *kernel.Term) {
	switch {
	case f.Op == kernel.OpAnd:
		for _, a := range f.Args {
			s.note(a)
		}
		return
	case f.Op == kernel.OpNot && f.Args[0].Op == kernel.OpOr:
		for _, a := range f.Args[0].Args {
			s.note(kernel.Not(a))
		}
		return
	}
	b := kernel.LinearBound(f)
	if b == nil || len(b.Parts) != 1 || !b.Const.IsInt() || b.Parts[0].By.CmpAbs(big.NewInt(1)) != 0 {
		return
	}
	at := new(big.Int).Set(b.Const.Num())
	up := b.Parts[0].By.Sign() < 0 // at - x is not negative
	if !up {
		at.Neg(at)
	}
	is := span{low: at}
	switch {
	case b.Exact:
		is.high = at
	case up:
		is = span{high: at}
	}
	key := b.Parts[0].Key
	s[key] = s[key].and(is)
}

// and gives the numbers that are in both.
func (a span) and(b span) span {
	if a.low == nil || b.low != nil && b.low.Cmp(a.low) > 0 {
		a.low = b.low
	}
	if a.high == nil || b.high != nil && b.high.Cmp(a.high) < 0 {
		a.high = b.high
	}
	return a
}

// or gives a span that has all numbers of both.
func (a span) or(b span) span {
	if a.low != nil && (b.low == nil || b.low.Cmp(a.low) < 0) {
		a.low = b.low
	}
	if a.high != nil && (b.high == nil || b.high.Cmp(a.high) > 0) {
		a.high = b.high
	}
	return a
}

// times gives the numbers of the span multiplied by one that is not 0.
func (a span) times(by *big.Int) span {
	mul := func(x *big.Int) *big.Int {
		if x == nil {
			return nil
		}
		return new(big.Int).Mul(x, by)
	}
	if by.Sign() < 0 {
		return span{mul(a.high), mul(a.low)}
	}
	return span{mul(a.low), mul(a.high)}
}

func (a span) plus(b span) span {
	add := func(x, y *big.Int) *big.Int {
		if x == nil || y == nil {
			return nil
		}
		return new(big.Int).Add(x, y)
	}
	return span{add(a.low, b.low), add(a.high, b.high)}
}

// of gives a span that a number is in if the facts hold.
func (s spans) of(t *kernel.Term) span {
	p := t.Poly()
	out := span{p.Const, p.Const}
	for _, x := range p.Parts {
		out = out.plus(s.ofAtom(x).times(x.By))
	}
	return out
}

func (s spans) ofAtom(x kernel.Part) span {
	is := s[x.Key]
	switch t := x.Atom; t.Op {
	case kernel.OpLen:
		is = is.and(span{low: new(big.Int)})
	case kernel.OpIte:
		is = is.and(s.of(t.Args[1]).or(s.of(t.Args[2])))
	case kernel.OpMod:
		if n := kernel.Constant(t.Args[1]); n != nil && n.Sign() > 0 {
			is = is.and(span{new(big.Int), new(big.Int).Sub(n, big.NewInt(1))})
		}
	}
	return is
}

// far is from where on a bound says little: numbers are of 64 bits at most, so every
// number and every difference has such bounds.
var far = new(big.Int).Lsh(big.NewInt(1), 62)

// facts says that v is in the span above from, as far as others do not say it.
func (a span) facts(v, from *kernel.Term, known span) (out []*kernel.Term) {
	at := func(by *big.Int) *kernel.Term {
		if by.Sign() == 0 {
			return from
		}
		return kernel.Add(from, kernel.BigNum(by))
	}
	if a.low != nil && a.low.CmpAbs(far) < 0 && (known.low == nil || a.low.Cmp(known.low) > 0) {
		out = append(out, kernel.Le(at(a.low), v))
	}
	if a.high != nil && a.high.CmpAbs(far) < 0 && (known.high == nil || a.high.Cmp(known.high) < 0) {
		out = append(out, kernel.Le(v, at(a.high)))
	}
	return out
}

// all gives a span that has the numbers of each.
func all(of []span) span {
	out := of[0]
	for _, x := range of[1:] {
		out = out.or(x)
	}
	return out
}
