package kernel

import (
	"math/rand"
	"testing"
)

// calling makes n definitions with two numbers as parameters, of which each calls any of them,
// with a smaller first number.
func (r maker) calling(n int, pair Sort) *Env {
	a, b := Var("a", Int), Var("b", Int)
	sorts := []Sort{Int, Int, Int, Bool, ListOf(Int), pair}
	names := []string{"f", "g", "h", "i", "j", "k", "l", "m"}[:n]
	of := make([]Sort, n)
	for i := range of {
		of[i] = sorts[r.Intn(len(sorts))]
	}
	of[0] = Int
	var number func(depth int) *Term
	call := func(depth int, want Sort) *Term {
		for {
			if i := r.Intn(n); of[i] == want {
				return App(names[i], want, Sub(a, Num(int64(1+r.Intn(3)))), number(depth-1))
			}
			if want != Int {
				return nil
			}
		}
	}
	number = func(depth int) *Term {
		if depth <= 0 {
			return []*Term{a, b, Num(int64(r.Intn(7) - 3))}[r.Intn(3)]
		}
		switch r.Intn(9) {
		case 0:
			return Add(number(depth-1), number(depth-1))
		case 1:
			return Mod(Mul(number(depth-1), number(depth-1)), Num(97))
		case 2:
			return Div(number(depth-1), number(depth-1)) // which may have no value
		case 3:
			if t := call(depth, Bool); t != nil {
				return Ite(t, number(depth-1), number(depth-1))
			}
		case 4:
			if t := call(depth, ListOf(Int)); t != nil {
				return At(t, number(0)) // which may lie outside
			}
		case 5:
			if t := call(depth, pair); t != nil {
				return Field(t, 0, r.Intn(2), Int)
			}
		}
		return call(depth, Int)
	}
	value := func(want Sort, depth int) *Term {
		switch want {
		case Bool:
			return Le(number(depth), number(depth))
		case ListOf(Int):
			return Slice(Push(Push(Push(Empty(want), number(depth)), number(0)), number(depth)), Num(0), Num(int64(1+r.Intn(3))))
		case pair:
			return Con(pair, 0, number(depth), number(depth))
		}
		return number(depth)
	}
	env := &Env{Defs: map[string]*Def{}, Data: map[Sort]*Data{pair: {Name: "Pair", Variants: []Variant{{Name: "Pair", Fields: []Sort{Int, Int}}}}}}
	for i, name := range names {
		env.Defs[name] = &Def{Name: name, Params: []*Term{a, b}, Sort: of[i], Body: Ite(Le(a, Num(0)), value(of[i], 0), value(of[i], 2))}
	}
	return env
}

// A call that is remembered gives what computing it again gives, and costs no more.
func TestRememberedCallsAreAsComputed(t *testing.T) {
	r := maker{rand.New(rand.NewSource(1))}
	computed, refused, shorter := 0, 0, 0
	for range 4000 {
		env := r.calling(2+r.Intn(7), "Pair")
		x := App("f", Int, Num(int64(r.Intn(9))), Num(int64(r.Intn(9)-4)))
		plain := &machine{env: env, left: 1 << 18, bits: map[*Def]atOnce{}} // without room for calls
		is, err := plain.value(x, &frame{})
		if err == ErrLarge {
			continue
		}
		f, took, again := Value(env, x, 1<<18)
		if err != again {
			t.Fatalf("%s has the error %v, and %v with what is remembered", x, err, again)
		}
		if all := 1<<18 - plain.left; took > all {
			t.Fatalf("%s takes %d steps, and %d with what is remembered", x, all, took)
		} else if took < all {
			shorter++
		}
		if err != nil {
			refused++
			continue
		}
		computed++
		if want := Eq(x, (&writer{env, map[*any]*Term{}}).literal(is, Int)); f.Key() != want.Key() {
			t.Fatalf("%s is remembered as %s", want, f)
		}
	}
	if computed < 1000 || refused < 300 || shorter < 1000 {
		t.Errorf("%d were computed, %d refused, and %d took fewer steps", computed, refused, shorter)
	}
}

// Two definitions of one name are two, and so are arguments that look alike side by side.
func TestCallsAreToldApart(t *testing.T) {
	a, b := Var("a", Int), Var("b", Int)
	d, other := &Def{Name: "f", Params: []*Term{a, b}}, &Def{Name: "f", Params: []*Term{a, b}}
	seen := map[call]bool{}
	for _, of := range []*Def{d, other} {
		for _, x := range []int64{-11, -1, 0, 1, 11, 111} {
			for _, y := range []int64{-11, -1, 0, 1, 11, 111} {
				name, known := of.named(map[string]any{"a": Num(x).Num, "b": Num(y).Num})
				if !known || seen[name] {
					t.Errorf("f(%d, %d) is known: %t, or taken for another call", x, y, known)
				}
				seen[name] = true
			}
		}
	}
	if _, known := d.named(map[string]any{"a": Num(1).Num, "b": hidden{}}); known {
		t.Error("a call with an argument that nobody knows has a name")
	}
}

// However much a claim calls, what is remembered stays within its bound.
func TestRememberedCallsAreBounded(t *testing.T) {
	a, b := Var("a", Int), Var("b", Int)
	next := func(x *Term) *Term { return App("f", Int, Sub(a, Num(1)), x) }
	env := &Env{Defs: map[string]*Def{
		"f": {Name: "f", Params: []*Term{a, b}, Sort: Int, Body: Ite(Le(a, Num(0)), b, Add(next(Mul(Num(2), b)), next(Add(Mul(Num(2), b), Num(1)))))},
	}}
	m := &machine{env: env, left: 1 << 40, bits: map[*Def]atOnce{}, calls: calls{map[call]any{}, MaxSteps}}
	if _, err := m.value(App("f", Int, Num(18), Num(1)), &frame{}); err != nil {
		t.Fatal(err)
	}
	words := 0
	for name := range m.calls.values {
		words += aCall + len(name.with)/8
	}
	if words+m.calls.room != MaxSteps || m.calls.room < 0 || m.calls.room > aCall {
		t.Errorf("%d words are remembered, and there is room for %d more", words, m.calls.room)
	}
}
