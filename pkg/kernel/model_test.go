package kernel

import (
	"math/rand"
	"testing"
)

// value computes a closed term on concrete numbers and lists. Reads that no
// rule describes give 77, so a rule that claims something about them fails.
func value(t *Term) any {
	num := func(i int) int64 { return value(t.Args[i]).(int64) }
	list := func(i int) []int64 { return value(t.Args[i]).([]int64) }
	truth := func(i int) bool { return value(t.Args[i]).(bool) }
	switch t.Op {
	case OpForall: // the statements made here hold for all large numbers
		for i := int64(-40); i <= 40; i++ {
			if !value(t.Args[1].Subst(map[string]*Term{"#1": Num(i)})).(bool) {
				return false
			}
		}
		return true
	case OpNum:
		return t.Num.Int64()
	case OpTrue, OpFalse:
		return t.Op == OpTrue
	case OpAdd:
		sum := int64(0)
		for i := range t.Args {
			sum += num(i)
		}
		return sum
	case OpMul:
		return num(0) * num(1)
	case OpDiv, OpMod:
		a, b := num(0), num(1)
		if b <= 0 {
			return int64(77)
		}
		r := (a%b + b) % b
		if t.Op == OpMod {
			return r
		}
		return (a - r) / b
	case OpLe:
		return num(0) <= num(1)
	case OpEq:
		if t.Args[0].Sort == Int {
			return num(0) == num(1)
		}
		return same(list(0), list(1))
	case OpNot:
		return !truth(0)
	case OpAnd, OpOr:
		for i := range t.Args {
			if truth(i) == (t.Op == OpOr) {
				return t.Op == OpOr
			}
		}
		return t.Op == OpAnd
	case OpIte:
		if truth(0) {
			return value(t.Args[1])
		}
		return value(t.Args[2])
	case OpLen:
		return int64(len(list(0)))
	case OpAt:
		l, i := list(0), num(1)
		if i < 0 || i >= int64(len(l)) {
			return int64(77)
		}
		return l[i]
	case OpEmpty:
		return []int64{}
	case OpPush:
		return append(append([]int64{}, list(0)...), num(1))
	case OpConcat:
		return append(append([]int64{}, list(0)...), list(1)...)
	case OpSet:
		l := append([]int64{}, list(0)...)
		if i := num(1); i >= 0 && i < int64(len(l)) {
			l[i] = num(2)
		}
		return l
	case OpSlice:
		l, from, to := list(0), num(1), num(2)
		n := int64(len(l))
		from, to = min(max(from, 0), n), min(max(to, 0), n)
		return append([]int64{}, l[from:max(from, to)]...)
	}
	panic("no value for " + t.String())
}

func same(a, b []int64) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

type maker struct{ *rand.Rand }

func (r maker) number(depth int) *Term {
	if depth == 0 || r.Intn(3) == 0 {
		return Num(int64(r.Intn(9) - 3))
	}
	switch r.Intn(7) {
	case 0:
		return Add(r.number(depth-1), r.number(depth-1))
	case 1:
		return Mul(r.number(depth-1), r.number(depth-1))
	case 2:
		return Div(r.number(depth-1), r.number(depth-1))
	case 3:
		return Mod(r.number(depth-1), r.number(depth-1))
	case 4:
		return Len(r.list(depth - 1))
	case 5:
		return Ite(r.truth(depth-1), r.number(depth-1), r.number(depth-1))
	}
	return At(r.list(depth-1), r.number(depth-1))
}

func (r maker) list(depth int) *Term {
	if depth == 0 || r.Intn(6) == 0 {
		return Empty(ListOf(Int))
	}
	switch r.Intn(6) {
	case 0:
		return Concat(r.list(depth-1), r.list(depth-1))
	case 1:
		return Set(r.list(depth-1), r.number(depth-1), r.number(depth-1))
	case 2:
		return Slice(r.list(depth-1), r.number(depth-1), r.number(depth-1))
	}
	return Push(r.list(depth-1), r.number(depth-1))
}

func (r maker) truth(depth int) *Term {
	if depth == 0 {
		return Le(r.number(0), r.number(0))
	}
	switch r.Intn(5) {
	case 0:
		return Not(r.truth(depth - 1))
	case 1:
		return And(r.truth(depth-1), r.truth(depth-1))
	case 2:
		return Or(r.truth(depth-1), r.truth(depth-1), r.truth(depth-1))
	case 3:
		return Eq(r.list(depth-1), r.list(depth-1))
	}
	return Le(r.number(depth-1), r.number(depth-1))
}

// Whatever a rule says about a term must be true of its value.
func TestRulesAreTrue(t *testing.T) {
	r := maker{rand.New(rand.NewSource(1))}
	env := &Env{Defs: map[string]*Def{}, Data: map[Sort]*Data{}}
	facts := map[Rule]int{}
	k := Var("#1", Int)
	for round := range 60000 {
		n, l, m := r.number(4), r.list(4), r.list(4)
		steps := []*Step{
			{Rule: IteCases, Terms: []*Term{n}}, {Rule: DivMod, Terms: []*Term{n}}, {Rule: DivMod, Terms: []*Term{Mod(Add(Mul(Num(6), n), Num(int64(round%9-4))), Num(3))}},
			{Rule: ListRead, Terms: []*Term{n}},
			{Rule: LenNonNegative, Terms: []*Term{Len(l)}}, {Rule: ListLen, Terms: []*Term{l}},
			{Rule: Regroup, Terms: []*Term{l, m}},
			{Rule: Sliced, Terms: []*Term{Slice(l, r.number(2), r.number(2))}},
			{Rule: SliceEnds, Terms: []*Term{Slice(l, r.number(2), r.number(2))}},
			{Rule: Sliced, Terms: []*Term{Slice(Slice(l, r.number(1), Num(4)), r.number(1), r.number(1))}},
			{Rule: Sliced, Terms: []*Term{Slice(Concat(l, m), Len(l), Len(Concat(l, m)))}},
			{Rule: Adjoin, Terms: []*Term{Slice(l, r.number(1), n), Slice(l, n, r.number(1))}},
			{Rule: Regroup, Terms: []*Term{Concat(Concat(l, m), l), Concat(l, Concat(m, l))}},
			{Rule: Congruence, Hyps: []int{-1, -1}, Terms: []*Term{At(l, n), At(l, r.number(2))}},
			{Rule: Congruence, Hyps: []int{-1, -1, -1}, Terms: []*Term{Slice(l, n, Num(3)), Slice(l, r.number(2), Num(3))}},
			{Rule: Congruence, Hyps: []int{-1, -1, -1}, Terms: []*Term{Ite(r.truth(2), n, Num(1)), Ite(r.truth(2), n, Num(1))}},
			{Rule: Compute, Terms: []*Term{n}}, {Rule: Compute, Terms: []*Term{l}}, {Rule: Compute, Terms: []*Term{r.truth(4)}},
			{Rule: Decide, Terms: []*Term{n, Num(2)}},
		}
		if round%10 == 0 {
			steps = append(steps, &Step{Rule: Compute, Terms: []*Term{
				Forall(k, Or(Lt(k, r.number(1)), Le(r.number(2), k), Le(r.number(1), At(l, k)), Le(k, r.number(1))))}})
		}
		for _, s := range steps {
			branches, err := Apply(env, map[int]*Term{}, s)
			if err != nil {
				continue
			}
			held := len(branches) == 0
			for _, b := range branches {
				all := true
				for _, f := range b {
					all = all && value(f).(bool)
				}
				held = held || all
			}
			if !held {
				t.Fatalf("rule %d is false of %v: %v", s.Rule, s.Terms, branches)
			}
			facts[s.Rule]++
		}
		f := r.truth(4)
		if g := Reduce(f); value(f) != value(g) {
			t.Fatalf("%s reduces to %s", f, g)
		}
		if b := LinearBound(Le(n, r.number(3))); b == nil {
			t.Fatal("a comparison has no bound")
		}
	}
	for _, rule := range []Rule{IteCases, DivMod, ListRead, LenNonNegative, ListLen, Regroup, Sliced, SliceEnds, Adjoin, Congruence, Compute, Decide} {
		if facts[rule] < 300 {
			t.Errorf("rule %d was tried only %d times", rule, facts[rule])
		}
	}
}
