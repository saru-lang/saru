package verify

import (
	"testing"

	"github.com/saru-lang/saru/pkg/kernel"
)

func TestExactlyWhatIsSaid(t *testing.T) {
	t.Parallel()
	const pair, either = kernel.Sort("Pair"), kernel.Sort("Either")
	two := []kernel.Sort{kernel.Int, kernel.Int}
	g := &gen{env: &kernel.Env{Data: map[kernel.Sort]*kernel.Data{
		pair:   {Name: "Pair", Variants: []kernel.Variant{{Name: "Pair", Fields: two}}},
		either: {Name: "Either", Variants: []kernel.Variant{{Name: "A", Fields: two}, {Name: "B"}}},
	}}}
	v, e, x := kernel.Var("v", pair), kernel.Var("e", either), kernel.Var("x", pair)
	n, one := kernel.Var("n", kernel.Int), kernel.Num(1)
	at := func(v *kernel.Term, i int) *kernel.Term { return kernel.Field(v, 0, i, kernel.Int) }
	for _, c := range []struct {
		name string
		of   *kernel.Term
		says []*kernel.Term
		want *kernel.Term
	}{
		{"the whole", v, []*kernel.Term{kernel.Eq(v, x)}, x},
		{"the whole on the other side", v, []*kernel.Term{kernel.Eq(x, v)}, x},
		{"each field", v, []*kernel.Term{kernel.And(kernel.Eq(at(v, 1), n), kernel.Eq(at(v, 0), one))}, kernel.Con(pair, 0, one, n)},
		{"only one field", v, []*kernel.Term{kernel.Eq(at(v, 0), one)}, nil},
		{"a field by the value itself", v, []*kernel.Term{kernel.Eq(at(v, 0), one), kernel.Eq(at(v, 1), at(v, 0))}, nil},
		{"the fields of one form of several", e, []*kernel.Term{kernel.Eq(at(e, 0), one), kernel.Eq(at(e, 1), n)}, nil},
		{"only under a condition", v, []*kernel.Term{kernel.Implies(kernel.Eq(n, one), kernel.Eq(v, x))}, nil},
		{"what it is not", v, []*kernel.Term{kernel.Not(kernel.Eq(v, x))}, nil},
		{"nothing", v, nil, nil},
	} {
		var claims []contract
		for _, f := range c.says {
			claims = append(claims, contract{f: f})
		}
		got := g.exactly(c.of, claims)
		if (got == nil) != (c.want == nil) || got != nil && got.Key() != c.want.Key() {
			t.Errorf("%s: got %v", c.name, got)
		}
	}
}
