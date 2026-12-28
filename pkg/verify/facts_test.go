package verify

import (
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/std"
)

// What is known of a veiled value because of its type is trusted. So here values are made as
// they are stored, and each such fact is computed for what they stand for. It has to be true.

// factTypes are of a program: one that only hides a field, some that hold these in tables of the
// library, up to three deep, and some with conditions on what is shown and on what is not.
const factTypes = `use std::collections::deque

type Bar(n: int) implements Clone

type Own(has: Set[Bar]) implements Clone

type Few(numbers: List[int]) implements Clone

type Low(n: int) implements Clone:
    invariant 10 <= self.n < 100

type Deep(owns: Map[int, Own], rest: List[Own], low: Low)

type Lows(every: Set[Low], by: Map[string, Low])

type Through(least: int, rest: List[Own], numbers: List[int]):
    invariant self.least >= 10

type Pair(low: Low, owns: Set[Own])

type Choice = Nothing | With(low: Low, bars: Map[int, Set[Bar]])

type Sum(n: int, half: int)

type Line = List[int]:
    invariant len(self) < 4

type Leaves = List[int]

type Held(n: int, sum: Sum, line: Line, leaves: Leaves, deep: Deep, lows: Map[int, List[Low]], choice: Choice, queue: deque.Deque[Low], through: Through)

type Wide(held: Map[int, Map[int, Set[Own]]], pairs: List[Pair], some: Option[Lows], sets: Set[bytes], few: Set[Few])

fn told(held: Held, wide: Wide, own: Own) -> int:
    ensure result == 0
`

const factCode = `use std::collections::deque

impl Bar:
    small: u8
    other: u8

    represents Bar(self.small)

impl Own:
    kept: Set[Bar]
    more: u8

    represents Own(self.kept)

impl Few:
    kept: List[u32]
    more: int

    represents Few(self.kept)

impl Low:
    small: u8
    hidden: u8

    represents Low(self.small)
    invariant self.hidden < 200 and self.small < 90

impl Deep:
    kept: Map[int, Own]
    more: bytes
    others: List[Own]
    least: Low

    represents Deep(self.kept, self.others, self.least)
    invariant len(self.others) < 2 and len(self.more) < 2

impl Lows:
    names: Map[string, Low]
    each: Set[Low]

    represents Lows(self.each, self.names)

impl Through:
    deep: Deep
    few: Few
    more: u8

    represents Through(self.deep.low.n, self.deep.rest, self.few.numbers)
    invariant self.more < 9

impl Sum:
    small: u8
    other: u8

    represents Sum(self.small + self.other, self.small)
    invariant self.small < 100 and self.other >= 1

impl Line:
    few: List[u32]
    more: u8

    represents self.few + [self.more]
    invariant len(self.few) < 3

impl Leaves:
    root: Node

    represents leaves(self.root)

type Node(own: int, more: List[Node])

fn leaves(node: Node) -> List[int]:
    decreases size(node)
    if len(node.more) == 0:
        return [node.own]
    return [node.own] + leaves(node.more[0])

impl told(held: Held, wide: Wide, own: Own) -> int:
    return 0
`

func factProgram(t *testing.T) *core.Program {
	t.Helper()
	prog, d := frontend.Load(&frontend.Package{Shown: true, Files: map[string]string{"spec.sa": factTypes, "a.sa": factCode}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	return prog
}

// made is a value as it is stored.
type made struct {
	t       *core.Type
	variant int
	parts   []*made
	is      *kernel.Term // a number or a truth
}

// maker makes values at random. With right they are such as a program can store. Else what
// always holds of their types may be broken.
type maker struct {
	t     *testing.T
	r     *rand.Rand
	prog  *core.Program
	open  *gen // to which nothing is veiled
	right bool
}

func (m *maker) value(t *core.Type, depth int) *made {
	number := func(most int64) *made {
		few := []int64{0, 0, 1, 1, 2, 9, 10, 50, 89, 95, 100, 199, 255, most}
		return &made{t: t, is: kernel.Num(min(most, few[m.r.IntN(len(few))]))}
	}
	switch {
	case t.Kind == core.Lent:
		return m.value(t.Elem, depth)
	case t.IsSeq():
		out := &made{t: t}
		for range []int{0, 1, 1, 2, 2}[m.r.IntN(5)] {
			if depth > 0 {
				if x := m.value(t.Elem, depth-1); x != nil {
					out.parts = append(out.parts, x)
				}
			}
		}
		return out
	case t.Unsigned() > 0 && t.Unsigned() < 64:
		return number(t.Most().Int64())
	case t.Kind == core.I64, t.Kind == core.U64, t.Kind == core.Int:
		return number(1 << 40)
	case t.Kind == core.Bool:
		return &made{t: t, is: []*kernel.Term{kernel.True(), kernel.False()}[m.r.IntN(2)]}
	case t.Kind != core.Named || m.prog.Type(t.Name).Opaque:
		return nil
	}
	_, how := m.prog.Telling(m.prog.Type(t.Name))
	for range 300 {
		// What represents computes may have no value for one that breaks what always holds.
		if x := m.record(t, depth); x == nil || !m.right && how != core.Unclear || m.isRight(x) {
			return x
		}
	}
	return nil
}

// isRight says that a record keeps what its type asks for. Those in it were asked before, and
// numbers are made as large as they may be, so this needs none of the facts that are tested.
func (m *maker) isRight(x *made) bool {
	return holds(m.open, m.open.always(x.term(m.t, m.open, m.open), x.t))
}

func (m *maker) record(t *core.Type, depth int) *made {
	cases := m.prog.Type(t.Name).Machine
	if cases == nil {
		cases = m.prog.Type(t.Name).Logic
	}
	out := &made{t: t, variant: m.r.IntN(len(cases))}
	for _, f := range cases[out.variant].Fields {
		x := m.value(f.Type, depth-1)
		if x == nil {
			return nil
		}
		out.parts = append(out.parts, x)
	}
	return out
}

// lists says how many lists with something in them are within each other.
func (x *made) lists() (n int) {
	for _, p := range x.parts {
		n = max(n, p.lists())
	}
	if x.t.IsSeq() && len(x.parts) > 0 {
		n++
	}
	return n
}

// valueOf computes a term, or whether a fact is true.
func valueOf(t *testing.T, g *gen, f *kernel.Term) *kernel.Term {
	t.Helper()
	is, _, err := kernel.Value(g.env, f, 1<<20)
	if err != nil {
		t.Fatalf("%v: %s", err, f)
	}
	if f.Sort != kernel.Bool {
		return is.Args[1]
	}
	return is
}

// term writes a value for g. What is veiled there is what the value stands for, which open tells.
func (x *made) term(t *testing.T, g, open *gen) *kernel.Term {
	if x.is != nil {
		return x.is
	}
	if g.veiled(x.t) {
		d := open.standing(x.t)
		return seenBy(g, open, valueOf(t, open, open.meaning(d.Model, env{"self": x.term(t, open, open)})), d.Model.Type)
	}
	parts := make([]*kernel.Term, len(x.parts))
	for i, p := range x.parts {
		parts[i] = p.term(t, g, open)
	}
	if x.t.IsSeq() {
		out := kernel.Empty(g.sortOf(x.t))
		for _, p := range parts {
			out = kernel.Push(out, p)
		}
		return out
	}
	return g.made(x.t, x.variant, parts)
}

// seenBy gives a value that promises speak of, as open has it, in the way that g has it, which
// may leave out other types with one field.
func seenBy(g, open *gen, v *kernel.Term, t *core.Type) *kernel.Term {
	switch {
	case t.IsSeq() && v.Op == kernel.OpPush:
		return kernel.Push(seenBy(g, open, v.Args[0], t), seenBy(g, open, v.Args[1], t.Elem))
	case t.IsSeq():
		return kernel.Empty(g.sortOf(t))
	case t.Kind != core.Named:
		return v
	}
	parts, variant := v.Args, v.Variant
	if open.thin(t) {
		parts, variant = []*kernel.Term{v}, 0
	}
	var out []*kernel.Term
	for i, f := range open.prog.Type(t.Name).Logic[variant].Fields {
		out = append(out, seenBy(g, open, parts[i], f.Type))
	}
	return g.made(t, variant, out)
}

// kinds are the facts that a type tells of a value.
var kinds = map[string]func(g *gen, v *kernel.Term, t *core.Type) []*kernel.Term{
	"plain":  func(g *gen, v *kernel.Term, t *core.Type) []*kernel.Term { return g.plain(v, t) },
	"held":   func(g *gen, v *kernel.Term, t *core.Type) []*kernel.Term { return g.held(v, t) },
	"always": func(g *gen, v *kernel.Term, t *core.Type) []*kernel.Term { return g.always(v, t) },
	"fits":   func(g *gen, v *kernel.Term, t *core.Type) []*kernel.Term { return g.fits(v, t, 0) },
	"inside": func(g *gen, v *kernel.Term, t *core.Type) []*kernel.Term { return claimsOf(g.inside(v, t, 0, nil)) },
	"narrow": func(g *gen, v *kernel.Term, t *core.Type) []*kernel.Term {
		// The goal is about the elements of every list that is known by a path from v.
		var goal []*kernel.Term
		var in func(v *kernel.Term, t *core.Type, depth int)
		in = func(v *kernel.Term, t *core.Type, depth int) {
			switch {
			case depth == 0:
			case v.Sort.Elem() == kernel.Int:
				each := indexOf("goal", 0, v)
				goal = append(goal, kernel.Forall(each, kernel.Le(kernel.At(v, each), kernel.Num(0))))
			case t.Kind != core.Named:
			case g.hides(v, t):
				for _, p := range g.showsOf(v, t) {
					in(p.v, p.t, depth-1)
				}
			case g.prog.Type(t.Name).Struct && g.prog.Type(t.Name).Machine != nil:
				for i, f := range g.prog.Type(t.Name).Machine[0].Fields {
					in(g.fieldOf(v, t, 0, i, f.Type), f.Type, depth-1)
				}
			}
		}
		in(v, t, 4)
		g.fn = &core.Fn{Locals: map[string]core.Param{"v": {Type: t}}}
		return g.narrow(&state{env: env{"v": v}}, kernel.And(goal...))
	},
}

func TestWhatIsKnownOfVeiledValuesIsTrue(t *testing.T) {
	t.Parallel()
	factsAreTrue(t, factProgram(t), 4, func(g *gen, of *core.Type) bool {
		return g.standing(of).Model != nil && g.prog.Holds(of, g.veiled)
	})
}

// A Shared is what is in it to a proof, in a program in which nothing else is stored in another way
// than promises see it.
func TestWhatIsKnownOfASharedIsTrue(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Shown: true, Files: map[string]string{"spec.sa": sharedFacts, "a.sa": "impl told(held: Held) -> int:\n    return 0\n"}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	factsAreTrue(t, prog, 2, func(g *gen, of *core.Type) bool { return prog.Holds(of, g.thin) })
}

const sharedFacts = `type Low(n: int):
    invariant 10 <= self.n < 100

type Twice(low: Shared[Low], other: Shared[Low]):
    invariant self.low.value.n <= self.other.value.n
    invariant self.other.value.n < 99

type Held(own: Shared[Low], lows: Shared[List[Shared[List[Low]]]], some: Option[Shared[Low]], twice: List[Twice], deep: Shared[Shared[Twice]], raw: Shared[bytes])

fn told(held: Held) -> int:
    ensure result == 0
`

// factsAreTrue computes what is known of the types that told is given and that are asked for, of
// which some values have as many lists in each other as it says.
func factsAreTrue(t *testing.T, prog *core.Program, lists int, about func(*gen, *core.Type) bool) {
	open := declared(prog, true, func(*core.TypeDecl) bool { return false })
	for name, before := range map[string]func(*core.TypeDecl) bool{
		"types of the library": func(d *core.TypeDecl) bool { return strings.HasPrefix(d.Pos.File, "std/") },
		"and of the program":   func(*core.TypeDecl) bool { return true },
	} {
		t.Run(name, func(t *testing.T) {
			g := declared(prog, true, before)
			asked, deepest := map[string]int{}, 0
			for _, of := range storedTypes(prog, prog.Fn("told")) {
				if !about(g, of) {
					continue
				}
				v, facts := kernel.Var("v", g.sortOf(of)), map[string][]*kernel.Term{}
				for kind, tell := range kinds {
					if kind == "fits" && g.endless(of, nil) {
						continue
					}
					facts[kind] = tell(g, v, of)
					for _, f := range facts[kind] {
						for n := range f.Free() {
							if n != "v" {
								t.Fatalf("%s %s: %s is bound by nothing: %s", of, kind, n, f)
							}
						}
					}
				}
				for _, right := range []bool{true, false} {
					m := &maker{t, rand.New(rand.NewPCG(1, 2)), prog, open, right}
					found := 0
					for range 60 {
						x := m.value(of, 24)
						if x == nil {
							continue
						}
						at := map[string]*kernel.Term{"v": x.term(t, g, open)}
						for kind, facts := range facts {
							if !right && kind != "plain" {
								continue
							}
							for _, f := range facts {
								if !isTrue(g, f.Subst(at)) {
									t.Fatalf("%s %s: %s\nis not true of %s", of, kind, f, at["v"])
								}
								asked[kind]++
							}
						}
						deepest = max(deepest, x.lists())
						if found++; found == 12 {
							break
						}
					}
					if found < 6 {
						t.Errorf("only %d values of %s", found, of)
					}
				}
			}
			if deepest < lists {
				t.Errorf("no value has more than %d lists in each other", deepest)
			}
			for kind := range kinds {
				if asked[kind] < 20 {
					t.Errorf("only %d facts of the kind %s were computed", asked[kind], kind)
				}
			}
		})
	}
}

// isTrue computes a fact about lists that have no more than two elements, so it tries the
// places of these and some beside them.
func isTrue(g *gen, f *kernel.Term) (is bool) {
	switch f.Op {
	case kernel.OpAnd:
		return !slices.ContainsFunc(f.Args, func(a *kernel.Term) bool { return !isTrue(g, a) })
	case kernel.OpOr:
		return slices.ContainsFunc(f.Args, func(a *kernel.Term) bool { return isTrue(g, a) })
	case kernel.OpForall:
		for i := range int64(5) {
			if !isTrue(g, f.Args[1].Subst(map[string]*kernel.Term{f.Args[0].Name: kernel.Num(i - 1)})) {
				return false
			}
		}
		return true
	}
	defer func() {
		if why := recover(); why != nil {
			is = false // it speaks of a value as if that had another type
		}
	}()
	truth, _, err := kernel.Value(g.env, f, 1<<20)
	return err == nil && truth.Key() == f.Key()
}

// holds says that all these facts are true, and so that a program can store the value.
func holds(g *gen, facts []*kernel.Term) bool {
	return !slices.ContainsFunc(facts, func(f *kernel.Term) bool { return !isTrue(g, f) })
}

// storedTypes gives the types of what a function is given, and of all that is in these.
func storedTypes(prog *core.Program, f *core.Fn) (out []*core.Type) {
	seen := map[string]bool{}
	var in func(t *core.Type)
	in = func(t *core.Type) {
		if t.Elem != nil {
			in(t.Elem)
		}
		if t.Kind != core.Named || seen[t.Name] {
			return
		}
		seen[t.Name], out = true, append(out, t)
		cases := prog.Type(t.Name).Machine
		if cases == nil {
			cases = prog.Type(t.Name).Logic
		}
		for _, v := range cases {
			for _, p := range v.Fields {
				in(p.Type)
			}
		}
	}
	for _, p := range f.Params {
		in(p.Type)
	}
	return out
}
