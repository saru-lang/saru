package kernel

import (
	"math/rand"
	"testing"
)

// hide puts parts into a term that name open, a number that no definition gives:
// as fields and arguments that nothing looks at, as some that are compared, and
// in places where its value counts.
func (r maker) hide(t, open *Term, pair Sort) *Term {
	args := make([]*Term, len(t.Args))
	for i, a := range t.Args {
		args[i] = r.hide(a, open, pair)
	}
	in := &Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Args: args}
	if t.Sort == Bool && r.Intn(4) == 0 {
		x := Num(int64(r.Intn(3)))
		return And(in, Eq(Con(pair, 0, x, open), Con(pair, 0, Num(int64(r.Intn(3))), Num(1))))
	}
	if t.Sort != Int {
		return in
	}
	switch r.Intn(16) {
	case 0, 1:
		return Field(Con(pair, 0, in, open), 0, 0, Int)
	case 2, 3:
		return App("first", Int, in, open)
	case 4:
		return App("first", Int, Field(Con(pair, 0, in, Add(open, Num(1))), 0, 0, Int), App("first", Int, open, in))
	case 5:
		return Field(Con(pair, 0, in, open), 0, 1, Int)
	}
	return in
}

// What is computed of a term rests on no part whose value is left open: it stays
// the same whatever that value is.
func TestHiddenPartsDoNotCount(t *testing.T) {
	r := maker{rand.New(rand.NewSource(1))}
	pair, a, b, open := Sort("Pair"), Var("a", Int), Var("b", Int), App("open", Int)
	with := func(is *Term) *Env {
		return &Env{
			Defs: map[string]*Def{
				"first": {Name: "first", Params: []*Term{a, b}, Sort: Int, Body: a},
				"open":  {Name: "open", Sort: Int, Body: is},
			},
			Data: map[Sort]*Data{pair: {Name: "Pair", Variants: []Variant{{Name: "Pair", Fields: []Sort{Int, Int}}}}},
		}
	}
	unknown, one, other := with(nil), with(Num(1)), with(Num(-5))
	computed, refused := 0, 0
	for range 60000 {
		var x *Term
		switch r.Intn(3) {
		case 0:
			x = r.hide(r.number(4), open, pair)
		case 1:
			x = r.hide(r.list(4), open, pair)
		default:
			x = r.hide(r.truth(4), open, pair)
		}
		speaks := false
		x.Calls(func(name string) { speaks = speaks || name == "open" })
		if !speaks {
			continue
		}
		f, _, err := Value(unknown, x, MaxSteps)
		if err != nil {
			refused++
			continue
		}
		computed++
		for _, env := range []*Env{one, other} {
			g, _, err := Value(env, x, MaxSteps)
			if err != nil || g.Key() != f.Key() {
				t.Fatalf("%s is %s without what open is, and %v with it (%v)", x, f, g, err)
			}
		}
	}
	if computed < 5000 || refused < 5000 {
		t.Errorf("%d terms were computed and %d refused", computed, refused)
	}
	for _, x := range []*Term{Con(pair, 0, a, open).Subst(map[string]*Term{"a": Num(1)}), Push(Empty(ListOf(Int)), open), open} {
		if f, _, err := Value(unknown, x, MaxSteps); err == nil {
			t.Errorf("%s is said to be %s", x, f)
		}
	}
}
