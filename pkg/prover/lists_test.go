package prover

import (
	"testing"

	. "github.com/saru-lang/saru/pkg/kernel"
)

func TestElementsOfPartsAreElements(t *testing.T) {
	env, list := &Env{Defs: map[string]*Def{}, Data: map[Sort]*Data{}}, ListOf(Int)
	a, b, c, d, xs := Var("a", list), Var("b", list), Var("c", list), Var("d", list), Var("xs", list)
	x, y, i := Var("x", Int), Var("y", Int), Var("i", Int)
	k := Var("#k", Int)
	one := func(e *Term) *Term { return Push(Empty(list), e) }
	rest := Slice(xs, Num(1), Len(xs))
	restOf := func(x *Term) *Term { // x is in xs, and not only as the first
		return Not(Forall(k, Or(Lt(k, Num(1)), Le(Len(xs), k), Not(Eq(At(xs, k), x)))))
	}
	below := func(l *Term) *Term { return Forall(k, Or(Lt(k, Num(0)), Le(Len(l), k), Le(At(l, k), y))) }
	for _, q := range []struct {
		name string
		s    Sequent
		want bool
	}{
		{"in the middle of three", sq([]*Term{member(x, b)}, member(x, Concat(Concat(a, b), c))), true},
		{"in the middle of three, joined from behind", sq([]*Term{member(x, b)}, member(x, Concat(a, Concat(b, c)))), true},
		{"in one of four", sq([]*Term{member(x, c)}, member(x, Concat(Concat(a, Concat(b, c)), d))), true},
		{"a single element in the middle", sq(nil, member(x, Concat(Concat(a, one(x)), c))), true},
		{"in a list with a name", sq([]*Term{Eq(d, Concat(a, b)), Eq(xs, Concat(d, c)), member(x, b)}, member(x, xs)), true},
		{"in a part of what follows the first", sq([]*Term{Lt(Num(0), Len(xs)), Eq(rest, Concat(a, b)), member(x, b)}, restOf(x)), true},
		{"in the list of a slice", sq([]*Term{Le(Num(0), i), Le(i, Len(xs)), Eq(a, Slice(xs, i, Len(xs))), member(x, a)}, member(x, Concat(b, xs))), true},
		{"what holds for all holds for those of a part", sq([]*Term{below(Concat(Concat(a, b), c))}, below(b)), true},
		{"what replaced an element is in the list", sq([]*Term{Le(Num(0), i), Lt(i, Len(xs))}, member(x, Set(xs, i, x))), true},
		{"in a part of a list with an element replaced", sq([]*Term{Le(Num(0), i), Lt(i, y), Lt(y, Len(xs))}, member(x, Slice(Set(xs, i, x), Num(0), y))), true},
		{"what replaced an element that is not there", sq([]*Term{Le(Len(xs), i)}, member(x, Set(xs, i, x))), false},
		{"in another list", sq([]*Term{member(x, d)}, member(x, Concat(Concat(a, b), c))), false},
		{"another element", sq([]*Term{member(x, b)}, member(y, Concat(Concat(a, b), c))), false},
		{"in a part of a slice that may not be there", sq([]*Term{Eq(a, Slice(xs, i, Len(xs))), member(x, xs)}, member(x, a)), false},
	} {
		t.Run(q.name, func(t *testing.T) {
			p := Quick(env, q.s)
			if p == nil {
				p = Steady(env, q.s)
			}
			if (p != nil) != q.want {
				t.Fatalf("proved = %v, want %v", p != nil, q.want)
			}
			if p != nil {
				if err := Check(env, q.s, p); err != nil {
					t.Fatal(err)
				}
			}
		})
	}
}

// That "ab" is [] + "ab" as well does not hide what it is put together from.
func TestListsJoinedWithNothing(t *testing.T) {
	env, list := &Env{Defs: map[string]*Def{}, Data: map[Sort]*Data{}}, ListOf(Int)
	a, b, c, out, x := Var("a", list), Var("b", list), Var("c", list), Var("out", list), Var("x", Int)
	text := func(to *Term) *Term {
		for _, n := range "took " {
			to = Push(to, Num(int64(n)))
		}
		return to
	}
	five := text(Empty(list))
	from := Concat(Empty(list), five)
	same := []*Term{Eq(from, five), Eq(out, Concat(from, b)), Eq(a, Concat(Push(b, x), c))}
	whole := Concat(Concat(Push(Concat(Concat(five, b), b), x), c), b)
	for _, q := range []struct {
		name string
		s    Sequent
		want bool
	}{
		{"the same pieces", sq(same, Eq(Concat(Concat(out, a), b), whole)), true},
		{"other pieces", sq(same, Eq(Concat(Concat(out, a), c), whole)), false},
		{"a list that is only known to be itself with nothing", sq([]*Term{Eq(a, Concat(Empty(list), a))}, Eq(Concat(a, b), b)), false},
	} {
		t.Run(q.name, func(t *testing.T) {
			p, _ := attempt(env, q.s, newNotes(), try{folded, 1, 500, 0}) // enough to compare the pieces
			if (p != nil) != q.want {
				t.Fatalf("proved = %v, want %v", p != nil, q.want)
			}
			if p != nil {
				if err := Check(env, q.s, p); err != nil {
					t.Fatal(err)
				}
			}
		})
	}
}

// Lists that are parts of each other lead back to themselves.
func TestLookingThroughPartsEnds(t *testing.T) {
	env, list := &Env{Defs: map[string]*Def{}, Data: map[Sort]*Data{}}, ListOf(Int)
	xs, ys, x := Var("xs", list), Var("ys", list), Var("x", Int)
	first, rest := At(xs, Num(0)), Slice(xs, Num(1), Len(xs))
	c := sq([]*Term{
		Lt(Num(0), Len(xs)), Eq(xs, Concat(Push(Empty(list), first), rest)),
		Eq(ys, Concat(rest, Slice(ys, Len(rest), Len(ys)))), member(x, ys),
	}, member(x, xs))
	if p, more := attempt(env, c, newNotes(), try{thorough, 2, effortLimit, 0}); p != nil || more {
		t.Errorf("proved = %v, and more could be tried = %v", p != nil, more)
	}
}
