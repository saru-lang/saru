package prover

import (
	"testing"

	. "github.com/saltbo/attest/pkg/kernel"
)

func sq(hyps []*Term, goal *Term) Sequent { return Sequent{Hyps: hyps, Goal: goal} }

func TestProve(t *testing.T) {
	x, y, z := Var("x", Int), Var("y", Int), Var("z", Int)
	l := Var("l", List)
	k := Var("#k", Int)
	n := Var("n", Int)
	sum := &Def{Name: "sum", Params: []*Term{l, n}, Body: Ite(Le(n, Num(0)), Num(0),
		Add(App("sum", Int, l, Sub(n, Num(1))), At(l, Sub(n, Num(1)))))}
	env := Env{"sum": sum}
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
