package prover

import (
	"testing"

	"github.com/saru-lang/saru/pkg/kernel"
)

// What the rules for lists show by themselves, and what they must not.
func TestWrittenLists(t *testing.T) {
	list := kernel.ListOf(kernel.Int)
	v := func(n string) *kernel.Term { return kernel.Var(n, kernel.Int) }
	a, b, c, w := kernel.Var("a", list), kernel.Var("b", list), kernel.Var("c", list), kernel.Var("w", list)
	i, j, m, n, x := v("i"), v("j"), v("m"), v("n"), v("x")
	num, plus, minus, size := kernel.Num, func(a, b *kernel.Term) *kernel.Term { return kernel.Add(a, b) }, kernel.Sub, kernel.Len
	one := func(x *kernel.Term) *kernel.Term { return kernel.Push(kernel.Empty(list), x) }
	cut, join, at, eq := kernel.Slice, kernel.Concat, kernel.At, kernel.Eq
	within := func(i, l *kernel.Term) []*kernel.Term {
		return []*kernel.Term{kernel.Le(num(0), i), kernel.Lt(i, size(l))}
	}
	upTo := func(is ...*kernel.Term) (out []*kernel.Term) { // each at most the next
		for k := range is[1:] {
			out = append(out, kernel.Le(is[k], is[k+1]))
		}
		return out
	}
	and := func(all ...[]*kernel.Term) (out []*kernel.Term) {
		for _, x := range all {
			out = append(out, x...)
		}
		return out
	}
	f := func(l *kernel.Term) *kernel.Term { return kernel.App("f", list, l) }
	eqs := func(a, b *kernel.Term) []*kernel.Term { return []*kernel.Term{eq(a, b)} }
	is := func(fs ...*kernel.Term) []*kernel.Term { return fs }
	// Each of ten elements is in three lists, so there are 3^10 ways to say where they are from.
	var shared []*kernel.Term
	tenth := kernel.Empty(list)
	for k := int64(0); k < 10; k++ {
		shared = append(shared, eq(at(a, num(k)), at(b, num(k))), eq(at(b, num(k)), at(c, plus(num(k), m))))
		tenth = kernel.Push(tenth, at(b, num(k)))
	}
	shared = and(shared, upTo(num(10), size(a)), upTo(num(10), size(b)), upTo(num(0), m), upTo(plus(m, num(10)), size(c)))
	for name, k := range map[string]struct {
		known []*kernel.Term
		goal  *kernel.Term
		no    bool // it does not follow, or only by a case that has to be written
	}{
		"one more":                {upTo(num(1), n, size(a)), eq(cut(a, num(0), n), kernel.Push(cut(a, num(0), minus(n, num(1))), at(a, minus(n, num(1))))), false},
		"one before":              {upTo(num(0), n, size(a)), eq(join(one(x), cut(a, num(0), n)), cut(join(one(x), a), num(0), plus(n, num(1)))), false},
		"cut in the second":       {upTo(num(1), size(b)), eq(cut(join(a, b), num(0), minus(plus(size(a), size(b)), num(1))), join(a, cut(b, num(0), minus(size(b), num(1))))), false},
		"two parts":               {and(upTo(num(0), n, size(a)), is(eq(n, m))), eq(join(cut(a, num(0), n), cut(a, m, size(a))), a), false},
		"first of a known sum":    {is(eq(a, join(b, c))), eq(cut(a, num(0), size(b)), b), false},
		"second of a known sum":   {is(eq(a, join(b, c))), eq(cut(a, size(b), size(a)), c), false},
		"read before what is new": {within(i, a), eq(at(kernel.Push(a, num(7)), i), at(a, i)), false},
		"read what is new":        {nil, eq(at(kernel.Push(a, x), size(a)), x), false},
		"read in equal parts":     {and(is(eq(cut(a, num(0), n), cut(b, num(0), n))), upTo(num(0), i, plus(i, num(1)), n, size(a)), upTo(n, size(b))), eq(at(a, i), at(b, i)), false},
		"the last taken away":     {is(eq(kernel.Push(a, num(1)), kernel.Push(b, num(1)))), eq(a, b), false},
		"cut twice from the left": {upTo(num(0), m, n, size(a)), eq(cut(cut(a, num(0), n), num(0), m), cut(a, num(0), m)), false},
		"cut twice":               {upTo(num(0), m, n, size(a)), eq(cut(cut(a, m, size(a)), num(0), minus(n, m)), cut(a, m, n)), false},
		"grouped otherwise":       {nil, eq(join(join(a, b), c), join(a, join(b, c))), false},
		"nothing in front":        {nil, eq(join(kernel.Empty(list), a), a), false},
		"an empty part":           {upTo(num(0), n, size(a)), eq(join(a, cut(b, n, n)), a), false},
		"set and read":            {within(i, a), eq(at(kernel.Set(a, i, x), i), x), false},
		"set and read another":    {and(within(i, a), within(j, a), is(kernel.Lt(i, j))), eq(at(kernel.Set(a, i, x), j), at(a, j)), false},
		"set is three parts":      {within(i, a), eq(kernel.Set(a, i, x), join(kernel.Push(cut(a, num(0), i), x), cut(a, plus(i, num(1)), size(a)))), false},
		"length of all":           {and(upTo(num(0), n, size(b)), within(i, a)), eq(size(join(kernel.Set(a, i, x), cut(b, n, size(b)))), minus(plus(size(a), size(b)), n)), false},
		"made of its own parts":   {is(eq(a, join(one(at(a, num(0))), cut(a, num(1), size(a)))), kernel.Lt(num(5), size(a)), eq(w, join(cut(a, num(1), size(a)), one(x)))), eq(at(w, num(3)), at(a, num(4))), false},
		"read in a longer list":   {and(is(eq(b, cut(a, m, n))), upTo(num(0), m, i, plus(i, num(1)), n, size(a))), eq(at(b, minus(i, m)), at(a, i)), false},

		"nothing between":       {and(within(i, a)), eq(join(join(b, cut(a, plus(i, num(1)), plus(i, num(1)))), c), join(b, c)), false},
		"in another call":       {is(eq(f(kernel.Push(a, x)), join(f(a), f(one(x)))), eq(f(one(x)), one(j)), eq(f(kernel.Push(a, x)), join(b, c))), eq(f(kernel.Push(a, x)), kernel.Push(f(a), j)), false},
		"twice the same":        {and(is(eq(join(a, a), join(b, c))), eqs(size(a), size(b)), within(i, a)), eq(at(b, i), at(c, i)), false},
		"tail of its own start": {is(eq(a, cut(b, num(0), n)), eq(b, cut(a, num(1), size(a)))), eq(size(cut(a, i, j)), size(cut(b, i, j))), true},

		"in three lists":        {shared, eq(f(tenth), f(cut(c, m, plus(m, num(10))))), false},
		"parts of two lists":    {shared, eq(join(cut(a, num(0), num(4)), cut(c, plus(m, num(4)), plus(m, num(9)))), cut(b, num(0), num(9))), false},
		"one more of a list":    {within(n, a), eq(cut(kernel.Push(cut(a, num(0), n), at(a, n)), num(0), n), cut(a, num(0), n)), false},
		"one of the three less": {shared, eq(f(tenth), f(cut(c, m, plus(m, num(9))))), true},

		"read somewhere":       {within(i, join(a, b)), eq(at(join(a, b), i), at(a, i)), true},
		"other order":          {nil, eq(join(a, b), join(b, a)), true},
		"cut where it may end": {upTo(num(0), n), eq(size(cut(a, num(0), n)), n), true},
		"nothing known of m":   {upTo(num(0), n, size(a)), eq(join(cut(a, num(0), n), cut(a, m, size(a))), a), true},
	} {
		t.Run(name, func(t *testing.T) {
			env, sq := &kernel.Env{}, kernel.Sequent{Hyps: k.known, Goal: k.goal}
			p := Written(env, sq)
			switch {
			case p == nil && !k.no:
				t.Errorf("not shown: %v", sq.Goal)
			case p != nil && k.no:
				t.Errorf("shown: %v", sq.Goal)
			case p != nil:
				if err := kernel.Check(env, sq, p); err != nil {
					t.Error(err)
				}
			}
		})
	}
}

// What is known of factors tells which products are equal, and what a number makes of one. That
// a product is positive because its factors are has to be said by a law.
func TestWrittenProducts(t *testing.T) {
	v := func(n string) *kernel.Term { return kernel.Var(n, kernel.Int) }
	a, b, c, one := v("a"), v("b"), v("c"), kernel.Num(1)
	p, q, r, x, u := v("p"), v("q"), v("r"), v("x"), v("u")
	eq, mul, add := kernel.Eq, kernel.Mul, kernel.Add
	parts := eq(q, add(mul(p, b), c))
	for name, k := range map[string]struct {
		known []*kernel.Term
		goal  *kernel.Term
		no    bool
	}{
		"equal factors":            {[]*kernel.Term{kernel.Eq(a, b)}, kernel.Le(kernel.Mul(a, c), kernel.Mul(c, b)), false},
		"a known factor":           {[]*kernel.Term{kernel.Eq(a, kernel.Num(3)), kernel.Le(one, c)}, kernel.Le(kernel.Num(3), kernel.Mul(a, c)), false},
		"bounds":                   {[]*kernel.Term{kernel.Le(one, a), kernel.Le(one, b)}, kernel.Le(one, kernel.Mul(a, b)), true},
		"a sum for a factor":       {[]*kernel.Term{parts}, eq(mul(q, a), mul(add(mul(p, b), c), a)), false},
		"a sum in a longer one":    {[]*kernel.Term{eq(x, add(mul(q, a), r)), parts}, eq(x, add(mul(p, mul(a, b)), add(mul(c, a), r))), false},
		"a sum of two steps":       {[]*kernel.Term{parts, eq(p, add(u, one))}, eq(mul(q, a), add(add(mul(mul(u, b), a), mul(b, a)), mul(c, a))), true},
		"a name for two factors":   {[]*kernel.Term{eq(mul(a, b), u)}, eq(mul(mul(a, c), b), mul(c, u)), false},
		"a square":                 {[]*kernel.Term{eq(a, add(b, one))}, eq(mul(a, a), add(mul(b, b), add(mul(kernel.Num(2), b), one))), false},
		"two sums":                 {[]*kernel.Term{eq(a, add(b, one)), eq(c, add(p, one))}, eq(mul(a, c), mul(add(b, one), add(p, one))), false},
		"a factor that grows":      {[]*kernel.Term{eq(a, mul(a, b))}, eq(mul(a, c), mul(b, c)), true},
		"nothing known of factors": {[]*kernel.Term{eq(mul(a, c), mul(b, c))}, eq(a, b), true},
	} {
		env, sq := &kernel.Env{}, kernel.Sequent{Hyps: k.known, Goal: k.goal}
		p := Written(env, sq)
		if (p == nil) != k.no {
			t.Errorf("%s: shown %v", name, p != nil)
		}
		if p != nil {
			if err := kernel.Check(env, sq, p); err != nil {
				t.Error(name, err)
			}
		}
	}
}
