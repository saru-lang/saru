package prover

import (
	"fmt"
	"slices"
	"testing"

	. "github.com/saru-lang/saru/pkg/kernel"
)

// member says that x is an element of l.
func member(x, l *Term) *Term {
	k := Var("#k", Int)
	return Not(Forall(k, Or(Lt(k, Num(0)), Le(Len(l), k), Not(Eq(At(l, k), x)))))
}

// among gives facts such as a long function knows, of which a claim about xs and ys
// needs none: more lists that are joined, cut and changed, what holds for their
// elements, and choices that are still open.
func among(n int) (out []*Term) {
	k, list := Var("#k", Int), ListOf(Int)
	xs, ys, p := Var("xs", list), Var("ys", list), Var("p", Int)
	before := Var("l0", list)
	for i := range n {
		l, x, at := Var(fmt.Sprintf("l%d", i+1), list), Var(fmt.Sprintf("x%d", i), Int), Var(fmt.Sprintf("i%d", i), Int)
		out = append(out,
			Le(Num(0), at), Lt(at, Len(before)),
			Eq(l, Concat(Push(Slice(before, Num(0), at), x), Concat(xs, Slice(before, at, Len(before))))),
			Forall(k, Or(Lt(k, Num(0)), Le(Len(ys), k), member(At(ys, k), l), Le(x, At(ys, k)))),
			Or(member(x, before), member(x, xs), member(p, Slice(l, at, Len(l)))),
		)
		before = l
	}
	return out
}

func TestFactsNearTheGoalComeFirst(t *testing.T) {
	env, list := &Env{Defs: map[string]*Def{}, Data: map[Sort]*Data{}}, ListOf(Int)
	xs, ys, x := Var("xs", list), Var("ys", list), Var("p", Int)
	joined := []*Term{member(x, Concat(xs, ys))}
	for name, c := range map[string]Sequent{
		"in one of two lists":  sq(append(joined, among(24)...), Or(member(x, xs), member(x, ys))),
		"wherever the fact is": sq(append(among(24), joined...), Or(member(x, xs), member(x, ys))),
	} {
		t.Run(name, func(t *testing.T) {
			p := Prove(env, c)
			if p == nil {
				t.Fatal("not proved")
			}
			if err := Check(env, c, p); err != nil {
				t.Fatal(err)
			}
		})
	}
	if Prove(env, sq(append(among(24), joined...), member(x, xs))) != nil {
		t.Error("an element of either list is said to be one of the first")
	}
}

func TestNearestLeavesOutWhatTellsNothing(t *testing.T) {
	a, b, c, d := Var("a", Int), Var("b", Int), Var("c", Int), Var("d", Int)
	facts := []*Term{Le(d, d), Eq(a, a), Le(c, d), Le(b, c), Le(a, b), Le(a, b), Not(Le(a, c))}
	if got, want := fmt.Sprint(newSaid().nearest(facts, nil, 4)), "[6 3 5 2]"; got != want && got != "[6 5 3 2]" {
		t.Errorf("the nearest are %s, want %s in some order of the middle two", got, want)
	}
}

// xs == [xs[0]] + xs[1:] is true, and says of a place in xs that it is the one before
// it in xs[1:], which is that place in xs again.
func TestListsMadeOfTheirOwnPartsEnd(t *testing.T) {
	env, list := &Env{Defs: map[string]*Def{}, Data: map[Sort]*Data{}}, ListOf(Int)
	xs, x := Var("xs", list), Var("x", Int)
	first, rest := At(xs, Num(0)), Slice(xs, Num(1), Len(xs))
	again := []*Term{Lt(Num(0), Len(xs)), Eq(xs, Concat(Push(Empty(list), first), rest))}
	c := sq(append(again, Not(Eq(x, first)), member(x, xs)), member(x, rest))
	p := Prove(env, c)
	if p == nil {
		t.Fatal("what is in a list and is not its first element is not found in the rest")
	}
	if err := Check(env, c, p); err != nil {
		t.Fatal(err)
	}
	if p, more, _, _ := attempt(env, sq(again, Eq(first, x)), newNotes(newSaid()), try{usual, 2, 250000, 0, true}); p != nil || more {
		t.Error("the search for a proof of what is not true does not end")
	}
}

// What a call reads of a list may be known although some of its elements hold
// something that has no value, such as a function that is kept.
func TestListsArePutTogetherFromKnownParts(t *testing.T) {
	route, handler := Sort("Route"), Sort("Handler")
	routes, rs, n := ListOf(route), Var("rs", ListOf(route)), Var("n", Int)
	path := func(at *Term) *Term { return Field(at, 0, 0, Int) }
	i, j := Var("#1", Int), Var("#2", Int)
	clear := Forall(i, Or(Lt(i, Num(0)), Le(Len(rs), i), Forall(j, Or(Lt(j, Num(0)), Le(i, j), Not(Eq(path(At(rs, i)), path(At(rs, j))))))))
	env := &Env{
		Defs: map[string]*Def{
			"clear": {Name: "clear", Params: []*Term{rs}, Sort: Bool, Body: clear},
			"route": {Name: "route", Params: []*Term{n, Var("h", handler)}, Sort: route, Body: Con(route, 0, Mul(n, n), Var("h", handler))},
			"serve": {Name: "serve", Params: []*Term{n}, Sort: handler},
		},
		Data:   map[Sort]*Data{route: {Name: "Route", Variants: []Variant{{Name: "Route", Fields: []Sort{Int, handler}}}}},
		Opaque: map[Sort]bool{handler: true},
	}
	table := func(paths int, twice bool) Sequent {
		var facts []*Term
		all := Empty(routes)
		for k := range paths {
			h, r := Var(fmt.Sprintf("h%d", k), handler), Var(fmt.Sprintf("r%d", k), route)
			at := k
			if twice && k == paths-1 {
				at = 0
			}
			facts = append(facts, Eq(h, App("serve", handler, Num(int64(k)))), Eq(r, App("route", route, Num(int64(at)), h)))
			all = Push(all, r)
		}
		return sq(facts, App("clear", Bool, all))
	}
	good := table(40, false)
	p := Prove(env, good)
	if p == nil {
		t.Fatal("forty routes are not shown to be clear")
	}
	if err := Check(env, good, p); err != nil {
		t.Fatal(err)
	}
	if Prove(env, table(40, true)) != nil {
		t.Error("two routes for one path are said to be clear")
	}
}

// A call can have a truth for an argument, which has no class of equal terms.
func TestTruthsAsArguments(t *testing.T) {
	x, b, n := Var("x", Int), Var("b", Bool), Var("n", Int)
	env := &Env{Data: map[Sort]*Data{}, Defs: map[string]*Def{
		"small":  {Name: "small", Params: []*Term{n}, Sort: Bool, Body: Lt(n, Num(10))},
		"either": {Name: "either", Params: []*Term{b, n}, Sort: Int, Body: Ite(b, n, Num(0))},
	}}
	c := sq([]*Term{Eq(x, Num(2))}, Eq(App("either", Int, App("small", Bool, x), Num(7)), Num(7)))
	for _, m := range []mode{folded, usual, thorough} {
		p, _, _, _ := attempt(env, c, newNotes(newSaid()), try{m, 2, 25000, 0, false})
		if p == nil && m != folded {
			t.Errorf("mode %d does not work out the call", m)
		} else if p != nil {
			if err := Check(env, c, p); err != nil {
				t.Error(err)
			}
		}
	}
}

// What a variable of the goal was made with is told, however near other facts are.
func TestWhatTheGoalWasMadeWithComesAlong(t *testing.T) {
	m, old, other, x := Var("m", ListOf(Int)), Var("old", ListOf(Int)), Var("other", ListOf(Int)), Var("x", Int)
	made := func(of, by *Term) *Term { return Eq(of, App("put", ListOf(Int), by, x)) }
	facts := []*Term{made(m, old), Le(Len(m), x), made(other, old), Eq(m, old), Eq(Len(m), x)}
	if got := withOrigins(facts, []int{4, 1}); !slices.Equal(got, []int{4, 1, 0}) {
		t.Errorf("got %v", got)
	}
	if got := withOrigins(facts, []int{4, 0}); !slices.Equal(got, []int{4, 0}) {
		t.Errorf("twice: %v", got)
	}
}

// What a call gives for a value that is put together again from its own fields is what it gives
// for the value.
func TestValuesPutTogetherAgain(t *testing.T) {
	value := Sort("Value")
	a, r, x, y := Var("a", value), Var("r", Int), Var("x", value), Var("y", Int)
	env := &Env{Defs: map[string]*Def{"f": {Name: "f", Params: []*Term{x, y}, Sort: Int}},
		Data: map[Sort]*Data{value: {Name: "Value", Variants: []Variant{{Name: "None"}, {Name: "One", Fields: []Sort{Int}}, {Name: "Two", Fields: []Sort{Int, Int}}}}}}
	for k, again := range map[int]*Term{1: Con(value, 1, Field(a, 1, 0, Int)), 2: Con(value, 2, Field(a, 2, 0, Int), Field(a, 2, 1, Int))} {
		facts := []*Term{Eq(Tag(a), Num(int64(k))), Eq(r, App("f", Int, again, y))}
		good := sq(facts, Eq(r, App("f", Int, a, y)))
		prove := func(sq Sequent) *Step {
			e := NewEffort(Limit)
			if p := Soon(env, sq, e); p != nil || !e.again {
				return p
			}
			e.Left = 2000
			return Rest(env, sq, e)
		}
		if p := prove(good); p == nil {
			t.Errorf("variant %d is not known to be itself", k)
		} else if err := Check(env, good, p); err != nil {
			t.Error(err)
		}
		first := Var("first", Int) // as a match names it
		named := []*Term{facts[0], Eq(first, Field(a, k, 0, Int)), Eq(r, App("f", Int, Con(value, k, append([]*Term{first}, again.Args[1:]...)...), y))}
		if prove(sq(named, Eq(r, App("f", Int, a, y)))) == nil {
			t.Errorf("variant %d with a name for a field is not known to be itself", k)
		}
		if Prove(env, sq(facts[1:], Eq(r, App("f", Int, a, y)))) != nil {
			t.Error("a value of any variant is said to be this one")
		}
	}
}

// A value with one case is what is made of its fields. Of one with several a search does not even
// try that where nothing says which it is, and the kernel would refuse it.
func TestOneCaseNeedsNoFactThatTellsIt(t *testing.T) {
	value := Sort("Value")
	a, r, x, y := Var("a", value), Var("r", Int), Var("x", value), Var("y", Int)
	one := Variant{Name: "One", Fields: []Sort{Int, Int}}
	for _, c := range []struct {
		cases []Variant
		holds bool
	}{{[]Variant{one}, true}, {[]Variant{one, {Name: "None"}}, false}} {
		env := &Env{Defs: map[string]*Def{"f": {Name: "f", Params: []*Term{x, y}, Sort: Int}}, Data: map[Sort]*Data{value: {Name: "Value", Variants: c.cases}}}
		again := Con(value, 0, Field(a, 0, 0, Int), Field(a, 0, 1, Int))
		claim := sq([]*Term{Eq(r, App("f", Int, again, y))}, Eq(r, App("f", Int, a, y)))
		e := NewEffort(Limit)
		p := Soon(env, claim, e)
		if e.again != c.holds {
			t.Errorf("of %d cases: noted %v", len(c.cases), e.again)
		}
		if p == nil {
			p = Rest(env, claim, e)
		}
		if (p != nil) != c.holds {
			t.Errorf("of %d cases: proved %v", len(c.cases), p != nil)
		} else if p != nil {
			if err := Check(env, claim, p); err != nil {
				t.Error(err)
			}
		}
	}
}
