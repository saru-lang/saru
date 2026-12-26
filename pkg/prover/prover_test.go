package prover

import (
	"testing"

	. "github.com/saru-lang/saru/pkg/kernel"
)

func sq(hyps []*Term, goal *Term) Sequent { return Sequent{Hyps: hyps, Goal: goal} }

func TestProve(t *testing.T) {
	x, y, z := Var("x", Int), Var("y", Int), Var("z", Int)
	l := Var("l", ListOf(Int))
	k := Var("#k", Int)
	n := Var("n", Int)
	sum := &Def{Name: "sum", Params: []*Term{l, n}, Sort: Int, Body: Ite(Le(n, Num(0)), Num(0),
		Add(App("sum", Int, l, Sub(n, Num(1))), At(l, Sub(n, Num(1)))))}
	from := Var("from", Int)
	part := &Def{Name: "part", Params: []*Term{n, from, l}, Sort: Int, Body: Ite(Le(n, from), Num(0),
		Add(App("part", Int, Sub(n, Num(1)), from, l), At(l, Sub(n, Num(1)))))}
	upTo := &Def{Name: "upTo", Params: []*Term{n, l}, Sort: Int, Body: Ite(Le(n, Num(0)), Num(0),
		Add(App("upTo", Int, Sub(n, Num(1)), l), At(l, Sub(n, Num(1)))))}
	data := Sort("T")
	env := &Env{Defs: map[string]*Def{"sum": sum, "part": part, "upTo": upTo}, Data: map[Sort]*Data{data: {Name: "T", Variants: []Variant{
		{Name: "None"}, {Name: "Pair", Fields: []Sort{Int, ListOf(data)}},
	}}}}
	list := ListOf(Int)
	m, e := Var("m", list), Var("e", Int)
	lit := Push(Push(Empty(list), Num(5)), Num(7))
	d1, d2 := Var("d1", data), Var("d2", data)
	kids := Var("kids", ListOf(data))
	inPart := []*Term{Le(Num(0), x), Le(x, y), Le(y, Len(l))}
	alike := Forall(k, Or(Lt(k, Num(0)), Le(x, k), Eq(At(l, k), At(m, k))))
	cases := []struct {
		name string
		s    Sequent
		want bool
	}{
		{"transitive", sq([]*Term{Lt(x, y), Lt(y, z)}, Lt(Add(x, Num(1)), z)), true},
		{"not transitive", sq([]*Term{Lt(x, y), Lt(y, z)}, Lt(Add(x, Num(2)), z)), false},
		{"even bound", sq([]*Term{Le(Mul(Num(2), x), Num(1))}, Le(x, Num(0))), true},
		{"update hit", sq([]*Term{Le(Num(0), x), Lt(x, Len(l)), Eq(x, y)}, Eq(At(Set(l, x, z), y), z)), true},
		{"update out of range", sq([]*Term{Eq(x, y)}, Eq(At(Set(l, x, z), y), z)), false},
		{"update miss", sq([]*Term{Lt(x, y)}, Eq(At(Set(l, x, z), y), At(l, y))), true},
		{"unfold twice", sq(nil, Eq(App("sum", Int, l, Num(2)), Add(At(l, Num(0)), At(l, Num(1))))), true},
		{"unfold wrong", sq(nil, Eq(App("sum", Int, l, Num(2)), At(l, Num(0)))), false},
		{"congruence", sq([]*Term{Le(x, y), Le(y, x)}, Eq(App("sum", Int, l, x), App("sum", Int, l, y))), true},
		{"instantiate", sq([]*Term{Forall(k, Le(At(l, k), x)), Le(x, y)}, Forall(k, Le(At(l, Add(k, Num(1))), y))), true},
		{"exists", sq([]*Term{Eq(At(l, x), y)}, Not(Forall(k, Not(Eq(At(l, k), y))))), true},
		{"halving", sq([]*Term{Lt(x, y)}, Lt(Div(Add(x, y), Num(2)), y)), true},
		{"small numbers are their last digit", sq([]*Term{Le(Num(0), x), Lt(x, Num(10))}, Eq(Mod(x, Num(10)), x)), true},
		{"no whole half", sq(nil, Not(Eq(Mul(Num(2), x), Add(Mul(Num(4), y), Num(1))))), true},
		{"product of bounds", sq([]*Term{Le(Num(0), x), Le(x, Num(9)), Le(Num(0), y), Le(y, x)}, Le(Mul(x, y), Num(81))), true},
		{"product of negatives", sq([]*Term{Le(Num(0), x)}, Le(Num(0), Mul(x, y))), false},
		{"products distribute", sq(nil, Eq(Mul(Add(x, y), z), Add(Mul(z, x), Mul(y, z)))), true},
		{"push then read", sq([]*Term{Eq(m, Push(l, e))}, Eq(At(m, Len(l)), e)), true},
		{"push keeps", sq([]*Term{Eq(m, Push(l, e)), Le(Num(0), x), Lt(x, Len(l))}, Eq(At(m, x), At(l, x))), true},
		{"computed", sq(nil, Eq(App("sum", Int, lit, Num(2)), Num(12))), true},
		{"computed wrong", sq(nil, Eq(App("sum", Int, lit, Num(2)), Num(13))), false},
		{"computed of a name", sq([]*Term{Eq(l, lit), Eq(x, Num(1))}, Eq(App("sum", Int, l, Add(x, Num(1))), Num(12))), true},
		{"computed place", sq([]*Term{Eq(m, lit)}, Eq(At(Concat(l, m), Add(Len(l), Num(1))), Num(7))), true},
		{"push may change nothing else", sq([]*Term{Eq(m, Push(l, e))}, Eq(Len(m), Len(l))), false},
		{"slice of push", sq(nil, Eq(Slice(Push(l, e), Num(0), Len(l)), l)), true},
		{"concat associates", sq(nil, Eq(Concat(Concat(l, m), l), Concat(l, Concat(m, l)))), true},
		{"concat does not commute", sq(nil, Eq(Concat(l, m), Concat(m, l))), false},
		{"push is concat", sq(nil, Eq(Concat(l, Push(Empty(list), e)), Push(l, e))), true},
		{"constructors are injective", sq([]*Term{Eq(Con(data, 1, x, kids), Con(data, 1, y, kids))}, Eq(x, y)), true},
		{"constructors differ", sq([]*Term{Eq(d1, Con(data, 0))}, Not(Eq(d1, Con(data, 1, x, kids)))), true},
		{"rebuild", sq([]*Term{Eq(Tag(d1), Num(1))}, Eq(d1, Con(data, 1, Field(d1, 1, 0, Int), Field(d1, 1, 1, ListOf(data))))), true},
		{"rebuild without tag", sq(nil, Eq(d1, Con(data, 0))), false},
		{"equality chains", sq([]*Term{Eq(d1, d2), Eq(l, m), Eq(d2, Con(data, 1, App("sum", Int, l, x), kids))},
			Eq(Field(d1, 1, 0, Int), App("sum", Int, m, x))), true},
		{"children are smaller", sq([]*Term{Eq(Tag(d1), Num(1)), Le(Num(0), x), Lt(x, Len(Field(d1, 1, 1, ListOf(data))))},
			Lt(Rank(At(Field(d1, 1, 1, ListOf(data)), x)), Rank(d1))), true},
		{"slices with equal ends", sq([]*Term{Le(x, y), Le(y, x), Eq(m, Slice(l, z, x))}, Eq(m, Slice(l, z, y))), true},
		{"slices whose ends meet in one case", sq([]*Term{Le(z, y), Le(z, x), Or(Le(x, y), Eq(x, z)), Le(y, x), Eq(m, Slice(l, z, x))}, Eq(m, Slice(l, z, y))), true},
		{"slices with equal ends inside a list", sq([]*Term{Le(Num(0), z), Le(z, y), Le(y, Len(l)), Le(Len(m), Num(100)), Le(z, x), Or(Le(x, y), Eq(x, z)), Eq(m, Slice(l, z, x)), Not(Lt(x, y))}, Eq(m, Slice(l, z, y))), true},
		{"whole slice", sq([]*Term{Eq(y, Len(l)), Eq(x, Num(0))}, Eq(App("sum", Int, Slice(l, x, y), z), App("sum", Int, l, z))), true},
		{"slice of a slice", sq([]*Term{Le(Num(0), x), Le(Add(x, Num(2)), Len(l))},
			Eq(Slice(Slice(l, x, Len(l)), Num(2), Len(Slice(l, x, Len(l)))), Slice(l, Add(x, Num(2)), Len(l)))), true},
		{"slices that meet", sq([]*Term{Le(Num(0), x), Le(x, y), Le(y, Len(l)), Eq(m, Concat(Slice(l, x, y), Slice(l, y, Len(l))))},
			Eq(App("sum", Int, m, z), App("sum", Int, Slice(l, x, Len(l)), z))), true},
		{"slices apart", sq([]*Term{Le(Num(0), x), Le(x, y), Le(y, Len(l))},
			Eq(Concat(Slice(l, Num(0), x), Slice(l, y, Len(l))), l)), false},
		{"sums of equal terms", sq([]*Term{alike}, Eq(App("upTo", Int, x, l), App("upTo", Int, x, m))), true},
		{"sums of equal terms in a bound", sq([]*Term{alike, Le(App("upTo", Int, x, l), z)}, Le(App("upTo", Int, x, m), z)), true},
		{"sums of one term more", sq([]*Term{alike}, Eq(App("upTo", Int, Add(x, Num(1)), l), App("upTo", Int, Add(x, Num(1)), m))), false},
		{"a sum over a slice", sq(inPart, Eq(App("upTo", Int, Sub(y, x), Slice(l, x, y)), App("part", Int, y, x, l))), true},
		{"a sum over a slice that is shorter", sq(inPart, Eq(App("upTo", Int, Sub(y, x), Slice(l, x, y)), App("part", Int, Add(y, Num(1)), x, l))), false},
		{"a sum over a slice beyond the list", sq(inPart[:2], Eq(App("upTo", Int, Sub(y, x), Slice(l, x, y)), App("part", Int, y, x, l))), false},
		{"a claim about a slice with a name", sq([]*Term{Le(Num(0), x), Eq(m, Slice(l, x, Len(l))), Forall(k, Or(Lt(k, x), Le(Len(l), k), Le(At(l, k), y)))},
			Forall(k, Or(Lt(k, Num(0)), Le(Len(m), k), Le(At(m, k), y)))), true},
		{"a place of a list that a slice has", sq([]*Term{Le(Num(0), x), Forall(k, Or(Lt(k, Num(0)), Le(Len(Slice(l, x, Len(l))), k), Le(At(Slice(l, x, Len(l)), k), y)))},
			Forall(k, Or(Lt(k, x), Le(Len(l), k), Le(At(l, k), y)))), true},
		{"a place of a list before the slice", sq([]*Term{Lt(Num(0), x), Forall(k, Or(Lt(k, Num(0)), Le(Len(Slice(l, x, Len(l))), k), Le(At(Slice(l, x, Len(l)), k), y)))},
			Forall(k, Or(Lt(k, Sub(x, Num(1))), Le(Len(l), k), Le(At(l, k), y)))), false},
		{"children unguarded", sq(nil, Lt(Rank(At(Field(d1, 1, 1, ListOf(data)), x)), Rank(d1))), false},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			p := Prove(env, c.s)
			if (p != nil) != c.want {
				t.Fatalf("proved = %v, want %v", p != nil, c.want)
			}
			if p != nil {
				if err := Check(env, c.s, p); err != nil {
					t.Fatal(err)
				}
			}
		})
	}
}
