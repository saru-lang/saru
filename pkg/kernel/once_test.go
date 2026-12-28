package kernel

import (
	"math/big"
	"math/rand/v2"
	"testing"
	"time"
)

// These are Reduce, Subst and what writes values as they were before they remembered anything.
// They say what these have to give.

func plainReduce(t *Term) *Term {
	if t.Op == OpForall || len(t.Args) == 0 {
		return t
	}
	if t.Op == OpIte {
		if yes, known := plainTruth(t.Args[0]); known {
			if yes {
				return plainReduce(t.Args[1])
			}
			return plainReduce(t.Args[2])
		}
	}
	if t.Op == OpField {
		if part := partOf(plainReduce(t.Args[0]), t); part != nil {
			return part
		}
	}
	if t.Sort == Bool {
		if yes, known := plainTruth(t); known {
			if yes {
				return True()
			}
			return False()
		}
	}
	args := make([]*Term, 0, len(t.Args))
	same := true
	for _, a := range t.Args {
		r := plainReduce(a)
		if t.Op == OpOr && r.Op == OpFalse || t.Op == OpAnd && r.Op == OpTrue {
			same = false
			continue
		}
		same = same && r == a
		args = append(args, r)
	}
	if same {
		return t
	}
	switch t.Op {
	case OpOr:
		return Or(args...)
	case OpAnd:
		return And(args...)
	}
	return &Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Args: args, Variant: t.Variant, Index: t.Index}
}

func plainTruth(t *Term) (value, known bool) {
	switch t.Op {
	case OpTrue, OpFalse:
		return t.Op == OpTrue, true
	case OpNot:
		v, ok := plainTruth(t.Args[0])
		return !v, ok
	case OpAnd, OpOr:
		stop := t.Op == OpOr
		known = true
		for _, a := range t.Args {
			v, ok := plainTruth(a)
			if ok && v == stop {
				return stop, true
			}
			known = known && ok
		}
		return !stop, known
	case OpLe, OpEq:
		a, b := Constant(t.Args[0]), Constant(t.Args[1])
		if a == nil || b == nil {
			return false, false
		}
		if t.Op == OpEq {
			return a.Cmp(b) == 0, true
		}
		return a.Cmp(b) <= 0, true
	}
	return false, false
}

func plainSubst(t *Term, m map[string]*Term) *Term {
	touched := false
	for n := range t.Free() {
		if m[n] != nil {
			touched = true
			break
		}
	}
	if !touched {
		return t
	}
	if t.Op == OpVar {
		return m[t.Name]
	}
	if t.Op == OpForall {
		bound, body := t.Args[0], t.Args[1]
		inner, clash := map[string]*Term{}, false
		for k, v := range m {
			if k != bound.Name && t.Free()[k] {
				inner[k], clash = v, clash || v.Free()[bound.Name]
			}
		}
		if clash {
			// What is put in speaks of another variable of the same name.
			apart := bound
			for clash = true; clash; {
				apart, clash = Var(apart.Name+"'", bound.Sort), body.Free()[apart.Name+"'"]
				for _, v := range inner {
					clash = clash || v.Free()[apart.Name+"'"]
				}
			}
			bound, body = apart, plainSubst(body, map[string]*Term{bound.Name: apart})
		}
		return Forall(bound, plainSubst(body, inner))
	}
	args := make([]*Term, len(t.Args))
	for i, a := range t.Args {
		args[i] = plainSubst(a, m)
	}
	return &Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Args: args, Variant: t.Variant, Index: t.Index}
}

func plainLiteral(e *Env, v any, s Sort) *Term {
	switch v := v.(type) {
	case *big.Int:
		return BigNum(v)
	case bool:
		if v {
			return True()
		}
		return False()
	case []any:
		list := Empty(s)
		for _, x := range v {
			is := plainLiteral(e, x, s.Elem())
			if is == nil {
				return nil
			}
			list = Push(list, is)
		}
		return list
	case hidden:
		return nil
	}
	r := v.(record)
	args := make([]*Term, len(r.fields))
	for i, f := range r.fields {
		if args[i] = plainLiteral(e, f, e.Data[s].Variants[r.variant].Fields[i]); args[i] == nil {
			return nil
		}
	}
	return Con(s, r.variant, args...)
}

// some gives random terms that share parts: each is made from any of those before it.
func some(r *rand.Rand, n int) (ints, truths []*Term) {
	ints = []*Term{Num(0), Num(1), Num(3), Var("x", Int), Var("y", Int), Var("#1", Int)}
	truths = []*Term{True(), False(), Var("p", Bool)}
	number := func() *Term { return ints[r.IntN(len(ints))] }
	truth := func() *Term { return truths[r.IntN(len(truths))] }
	for range n {
		switch r.IntN(14) {
		case 0:
			ints = append(ints, Add(number(), number(), number()))
		case 1:
			ints = append(ints, Sub(number(), number()))
		case 2:
			ints = append(ints, Mul(Num(int64(r.IntN(3))), number()))
		case 3, 4:
			ints = append(ints, Ite(truth(), number(), number()))
		case 5:
			ints = append(ints, App("f", Int, number(), number()))
		case 6:
			truths = append(truths, Le(number(), number()))
		case 7:
			truths = append(truths, Eq(number(), number()))
		case 8:
			truths = append(truths, Not(truth()))
		case 9:
			truths = append(truths, And(truth(), truth(), truth()))
		case 10:
			truths = append(truths, Or(truth(), truth()))
		case 11:
			truths = append(truths, Ite(truth(), truth(), truth()))
		case 12:
			bound := []*Term{Var("#1", Int), Var("x", Int)}[r.IntN(2)]
			truths = append(truths, Forall(bound, truth()))
		case 13:
			made := Con("R", r.IntN(2), number(), number())
			ints = append(ints, Field(Ite(truth(), made, made), r.IntN(2), r.IntN(2), Int))
		}
	}
	return ints, truths
}

func TestWhatIsRememberedChangesNothing(t *testing.T) {
	differ := 0
	for seed := range uint64(4000) {
		r := rand.New(rand.NewPCG(seed, 1))
		ints, truths := some(r, 24)
		m := map[string]*Term{"x": ints[r.IntN(len(ints))], "p": truths[r.IntN(len(truths))]}
		if seed%2 == 0 {
			m["y"] = App("f", Int, Var("x", Int), Var("#1", Int))
		}
		for _, x := range append(ints, truths...) {
			got, want := Reduce(x), plainReduce(x)
			if got.Key() != want.Key() || got.Print() != want.Print() {
				t.Fatalf("seed %d: %s is reduced to %s and not to %s", seed, x, got, want)
			}
			if got != x {
				differ++
			}
			if got, want := x.Subst(m), plainSubst(x, m); got.Key() != want.Key() || got.Print() != want.Print() {
				t.Fatalf("seed %d: %s becomes %s and not %s", seed, x, got, want)
			}
		}
	}
	if differ < 1000 {
		t.Errorf("only %d of the terms had something to reduce", differ)
	}
}

func TestValuesAreWrittenAsBefore(t *testing.T) {
	const tree = Sort("Tree")
	env := &Env{Data: map[Sort]*Data{tree: {Variants: []Variant{{}, {Fields: []Sort{tree, Int, ListOf(tree)}}}}}}
	for seed := range uint64(500) {
		r := rand.New(rand.NewPCG(seed, 2))
		values := []any{record{0, nil}}
		for range 12 {
			any1 := func() any { return values[r.IntN(len(values))] }
			fields := []any{any1(), big.NewInt(int64(r.IntN(3))), []any{any1(), any1()}[:r.IntN(3)]}
			if r.IntN(12) == 0 {
				fields[r.IntN(3)] = hidden{}
			}
			values = append(values, record{1, fields})
		}
		for _, v := range values {
			got, want := (&writer{env, map[*any]*Term{}}).literal(v, tree), plainLiteral(env, v, tree)
			if (got == nil) != (want == nil) || got != nil && got.Print() != want.Print() {
				t.Fatalf("seed %d: %v and not %v", seed, got, want)
			}
		}
	}
}

// Each step has the one before it twice, so whoever walks through it as if it were a tree
// takes twice as long for each.
func TestDeepTermsAreWalkedOnce(t *testing.T) {
	const deep = 200
	grown := func(from *Term, step func(x *Term) *Term) *Term {
		for range deep {
			from = step(from)
		}
		return from
	}
	x, p := Var("x", Int), Var("p", Bool)
	const tree = Sort("Tree")
	env := &Env{Data: map[Sort]*Data{tree: {Variants: []Variant{{}, {Fields: []Sort{tree, tree}}}}}}
	leaf := App("leaf", tree)
	env.Defs = map[string]*Def{"leaf": {Name: "leaf", Sort: tree, Body: Con(tree, 0)}}
	for name, walk := range map[string]func(){
		"reduce calls":  func() { Reduce(grown(x, func(x *Term) *Term { return App("f", Int, x, x) })) },
		"reduce truths": func() { Reduce(grown(p, func(p *Term) *Term { return And(Or(p, p), Not(And(p, p))) })) },
		"reduce cases":  func() { Reduce(grown(x, func(x *Term) *Term { return Ite(Le(x, Num(3)), x, x) })) },
		"replace": func() {
			grown(x, func(x *Term) *Term { return App("f", Int, x, x) }).Subst(map[string]*Term{"x": Num(1)})
		},
		"add up": func() { grown(x, func(x *Term) *Term { return Add(x, x) }).Key() },
		"write a value": func() {
			if v, _, err := Value(env, grown(leaf, func(x *Term) *Term { return Con(tree, 1, x, x) }), MaxSteps); err != nil || v == nil {
				t.Errorf("it has no value: %v", err)
			}
		},
	} {
		t.Run(name, func(t *testing.T) {
			done := make(chan bool)
			go func() { walk(); close(done) }()
			select {
			case <-done:
			case <-time.After(20 * time.Second):
				t.Error("it goes on and on")
			}
		})
	}
}

// A part of what is put together is what it was put together from. One that it does not have, such as
// the value of an Err that is an Ok, is any value of its type, and so stays.
func TestPartsOfWhatIsPutTogether(t *testing.T) {
	x, y, p := Var("x", Int), Var("y", Int), Var("p", Bool)
	pair := Con("Pair", 0, x, p)
	other := Con("Pair", 1, y)
	for name, c := range map[string]struct{ of, is *Term }{
		"a number":       {Field(pair, 0, 0, Int), x},
		"a truth":        {Field(pair, 0, 1, Bool), p},
		"within others":  {Add(Field(pair, 0, 0, Int), y), Add(x, y)},
		"twice":          {Field(Field(Con("Two", 0, y, pair), 0, 1, "Pair"), 0, 0, Int), x},
		"of the chosen":  {Field(Ite(Le(Num(1), Num(2)), pair, other), 0, 0, Int), x},
		"another case":   {Field(other, 0, 0, Int), Field(other, 0, 0, Int)},
		"of either":      {Field(Ite(p, pair, other), 0, 0, Int), Field(Ite(p, pair, other), 0, 0, Int)},
		"no such part":   {Field(pair, 0, 2, Int), Field(pair, 0, 2, Int)},
		"below zero":     {Field(pair, 0, -1, Int), Field(pair, 0, -1, Int)},
		"another sort":   {Field(pair, 0, 0, Bool), Field(pair, 0, 0, Bool)},
		"what has names": {Field(Var("v", "Pair"), 0, 0, Int), Field(Var("v", "Pair"), 0, 0, Int)},
	} {
		if got := Reduce(c.of); got.Key() != c.is.Key() {
			t.Errorf("%s: %s is reduced to %s and not to %s", name, c.of, got, c.is)
		}
	}
}

// A proof can ask for a part that a value does not have. That shows nothing, and does no harm.
func TestProofsThatAskForPartsThatAreNotThere(t *testing.T) {
	x, n := Var("x", Int), Var("n", "Pair")
	pair := Con("Pair", 0, x)
	for name, c := range map[string]struct {
		field *Term
		holds bool
	}{
		"the part":     {Field(n, 0, 0, Int), true},
		"no such part": {Field(n, 0, 1, Int), false},
		"below zero":   {Field(n, 0, -1, Int), false},
		"another sort": {Field(n, 0, 0, Bool), false},
	} {
		env := &Env{
			Defs: map[string]*Def{"part": {Name: "part", Params: []*Term{n}, Sort: c.field.Sort, Body: c.field}},
			Data: map[Sort]*Data{"Pair": {Name: "Pair", Variants: []Variant{{Name: "Pair", Fields: []Sort{Int}}}}},
		}
		call := App("part", c.field.Sort, pair)
		goal := Eq(App("part", Int, pair), x)
		proof := &Step{Rule: Unfold, Terms: []*Term{call}, Out: 1, Next: []*Step{{Rule: Contradiction, Hyps: []int{0, 1}}}}
		if err := Check(env, Sequent{Goal: goal}, proof); (err == nil) != c.holds {
			t.Errorf("%s: the proof is checked with %v", name, err)
		}
	}
}
