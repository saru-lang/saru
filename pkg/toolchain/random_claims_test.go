package toolchain

import (
	"fmt"
	"maps"
	"math/rand"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// TestRandomClaims writes functions whose proofs change variables of their own, follow loops, and
// take values apart, and makes one claim in each that is false. Whoever writes the program also runs
// it, code and proofs alike, for some inputs. So it is known of each place what the variables are
// there: an invariant or an assertion that is no claim is true in all these runs, and the claim is
// false in one that comes to it. All that a check may take for known is true in that run, so a proof
// of the claim is a hole in Saru, whatever else of the function has no proof. CLAIMS sets how many
// programs are tried, and SEED the number of the first one.
func TestRandomClaims(t *testing.T) {
	t.Parallel()
	count, first := 60, 1
	if n, err := strconv.Atoi(os.Getenv("CLAIMS")); err == nil {
		count = n
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	proofs := t.TempDir()
	saw := make([]string, count)
	t.Run("seed", func(t *testing.T) {
		for i := range count {
			t.Run(strconv.Itoa(first+i), func(t *testing.T) {
				t.Parallel()
				saw[i] = tryClaim(t, int64(first+i), proofs)
			})
		}
	})
	often := map[string]int{}
	for _, s := range saw {
		often[s]++
	}
	t.Logf("%v", often)
	if !t.Failed() && often["refused"] < count/2 {
		t.Errorf("only %d of %d claims were looked at, so the test says little: %v", often["refused"], count, often)
	}
}

// tryClaim checks one program and says what became of its claim.
func tryClaim(t *testing.T, seed int64, proofs string) string {
	g := &claiming{Rand: rand.New(rand.NewSource(seed))}
	code, line := g.program()
	if code == "" {
		return "nothing to claim"
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": claimedSpec, "a.sa": code}, Shown: true}, std.Module)
	if d != nil {
		t.Fatalf("seed %d: the test writes what is no program: %v\n%s", seed, d, code)
	}
	isClaim := func(fn string, at core.Pos, what string) bool {
		return fn == "f" && (at.Line == line || line == 0 && strings.Contains(what, "a promise of f"))
	}
	// A claim that follows from facts that contradict each other is mostly shown soon. To refuse one
	// with all that a search may do takes ten times as long.
	r, err := verify.Verify(prog, verify.Options{StdProved: true, Proofs: proofs, Quick: seed%10 != 0, Alone: isClaim})
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range r.Failures {
		if f.Code == verify.Fault {
			t.Fatalf("seed %d: %v\n%s", seed, f, code)
		}
	}
	if len(r.Failures) > 0 {
		return "refused"
	}
	if r.Untried > 0 {
		return "not looked at"
	}
	t.Errorf("seed %d: a false claim is proved, that of line %d, or the ensure if that is 0\n%s", seed, line, code)
	return "proved"
}

// claimedTypes stands ahead of each program. A caller knows of these functions what they promise.
const claimedTypes = `type Pair(first: int, second: int) implements Clone

type Told(ghost was: int, now: int)

type Kind = Bare | Full(ghost was: int, at: int, more: List[int]) implements Clone

type Span(low: int, high: int) implements Clone:
    invariant self.low <= self.high

    fn widen(mut self, by: int):
        require 0 <= by < 10 and -1000 < self.low and self.high < 1000
        ensure self.low == old(self).low - by and self.high == old(self).high + by
        self.low -= by
        self.high += by

    fn shift(mut self, by: int) -> int:
        require 0 <= by < 10 and -1000 < self.low and self.high < 1000
        ensure self.low == old(self).low + by and self.high == old(self).high + by
        ensure result == old(self).low
        was = self.low
        self.high += by
        self.low += by
        return was

fn bump(mut n: int) -> int:
    require -1000 < n < 1000
    ensure n == old(n) + 1 and result == old(n)
    n += 1
    return n - 1

fn keep(mut xs: List[int], n: int, ghost was: int):
    ensure xs == old(xs) + [n + was - was]
    xs.push(n)

fn atMost(n: int, most: int) -> int:
    ensure result <= most and (n <= most implies result == n)
    return min(n, most)

fn split(n: int) -> (low: int, high: int):
    require 0 <= n < 1000
    ensure low + high == n and 0 <= low <= high
    return (n // 2, n - n // 2)

fn pick[T: Clone](xs: List[T], other: T) -> T:
    ensure result == (xs[0] if len(xs) > 0 else other)
    if len(xs) > 0:
        return xs[0].clone()
    return other.clone()

lemma isWithin(n: int, most: int):
    require 0 <= n < most
    ensure n % most == n
    pass

impl Tally:
    ghost seen: List[int]
    newest: int

    represents Tally(self.seen)
    invariant len(self.seen) > 0 implies self.newest == self.seen[len(self.seen) - 1]

    impl new() -> Tally:
        return Tally([], 0)

    impl add(mut self, n: int):
        self.newest = n
        proof:
            self.seen = self.seen + [n]

    impl last(self) -> int:
        return self.newest

`

// claimedSpec has a type that hides how its values are kept.
const claimedSpec = `type Tally(ghost seen: List[int]):
    fn new() -> Tally:
        ensure result.seen == []

    fn add(mut self, n: int):
        require 0 <= n < 7 and len(self.seen) < 1000
        ensure self.seen == old(self).seen + [n]

    fn last(self) -> int:
        ensure len(self.seen) > 0 implies result == self.seen[len(self.seen) - 1]
`

// thing is a value of a program: an int64, or one of the following.
type thing any

type (
	pairOf struct{ first, second int64 }
	toldOf struct{ was, now int64 }
	spanOf struct{ low, high int64 }
	maybe  struct {
		is bool
		of int64
	}
	tallyOf  struct{ seen []int64 }
	sharedOf struct{ first, second int64 }
	addsOf   struct{ by int64 } // the function that adds a number
	kindOf   struct {
		full    bool
		was, at int64
		more    []int64
	}
)

func isSame(a, b thing) bool { return fmt.Sprint(a) == fmt.Sprint(b) }

func copied(v thing) thing {
	switch v := v.(type) {
	case []int64:
		return slices.Clone(v)
	case []pairOf:
		return slices.Clone(v)
	case tallyOf:
		return tallyOf{slices.Clone(v.seen)}
	case kindOf:
		v.more = slices.Clone(v.more)
		return v
	}
	return v
}

// world has the variables of one run by their number, so that two with one name are apart.
type trial struct {
	vars map[int]thing
	left int
	gave int64
	seen map[*spotOfClaim][]map[int]thing
}

func (w *trial) int(id int) int64 { return w.vars[id].(int64) }

type leaving uint8

const (
	goesOn leaving = iota
	leavesLoop
	nextRound
	gaveBack
	tooLong // it takes too long
)

// named is a variable of the program.
type varOf struct {
	id    int
	name  string
	kind  string
	mut   bool
	ghost bool
	bound bool // by a loop or a case, which alone change it
}

// term is an expression for a number or a truth.
type termOf[T any] struct {
	text string
	of   func(w *trial) T
}

// act is a statement.
type deed struct {
	write func(p *sheet, in string)
	run   func(w *trial) leaving
}

// spotOfClaim is a place where a run notes what the variables are. Invariants and true assertions
// are chosen by that, and the claim.
type spotOfClaim struct {
	vars  []varOf
	round *varOf  // of the loop at hand
	stale []varOf // a variable and what a proof took it for ahead of the statement before
	says  []string
	claim bool
}

type sheet struct {
	strings.Builder
	line int // of the claim
}

func (p *sheet) put(in, format string, args ...any) {
	p.WriteString(in + fmt.Sprintf(format, args...) + "\n")
}

// reads writes a step that reads some names, because one that nothing reads is refused.
func (p *sheet) reads(in string, ghost bool, names ...string) {
	if !ghost {
		p.put(in, "proof:")
		in += "    "
	}
	for _, n := range names {
		p.put(in, "assert %s == %s", n, n)
	}
}

type claiming struct {
	*rand.Rand
	vars   []varOf
	ids    int
	budget int
	loops  int
	ghost  bool
	aim    int // the variable that a proof keeps, which changes more often than others
	spots  []*spotOfClaim
	places []*spotOfClaim // where the claim can stand
	result *spotOfClaim
}

const manyInputs = 12

var claimedKinds = []string{"int", "int", "List[int]", "Pair", "Told", "Kind", "Span", "Option[int]", "Tally", "Shared[Pair]", "fn(int) -> int", "List[Pair]"}

// program writes a function f and gives the line of its claim, or 0 if that is its ensure line.
func (g *claiming) program() (code string, line int) {
	g.budget = 6 + g.Intn(14)
	g.declare("n", "int", false, false)
	g.declare("isOn", "bool", false, false)
	g.declare("given", "List[int]", false, false)
	g.declare("some", "Option[int]", false, false)
	params := slices.Clone(g.vars)
	g.result = &spotOfClaim{vars: params}
	var body []deed
	for range 2 + g.Intn(3) {
		body = append(body, g.fresh(pickOf(g.Rand, claimedKinds...), false))
	}
	if g.Intn(4) > 0 {
		for range 1 + g.Intn(2) {
			body = append(body, g.fresh(pickOf(g.Rand, "int", "int", "List[int]"), true))
		}
	}
	for g.budget > 0 {
		body = append(body, g.act())
	}
	if g.Intn(4) == 0 {
		body = append(body, g.manyWays()...)
	}
	last := g.place()
	body = append(body, last, g.returns())
	var worlds []*trial
	for range manyInputs {
		w := &trial{vars: map[int]thing{}, left: 4000, seen: map[*spotOfClaim][]map[int]thing{}}
		given := make([]int64, g.Intn(5))
		for i := range given {
			given[i] = g.Int63n(7)
		}
		w.vars[params[0].id], w.vars[params[1].id], w.vars[params[2].id] = g.Int63n(7), g.Intn(2) == 0, given
		w.vars[params[3].id] = maybe{g.Intn(2) == 0, g.Int63n(7)}
		if x := w.vars[params[3].id].(maybe); !x.is {
			w.vars[params[3].id] = maybe{}
		}
		if runActs(body, w) == gaveBack {
			worlds = append(worlds, w)
		}
	}
	if len(worlds) == 0 {
		return "", 0
	}
	seen := func(s *spotOfClaim) (all []map[int]thing) {
		for _, w := range worlds {
			all = append(all, w.seen[s]...)
		}
		return all
	}
	for _, s := range g.spots {
		if at := seen(s); len(at) > 0 {
			for range g.Intn(4) {
				if f := g.fact(s, at, true); f != "" && !slices.Contains(s.says, f) {
					s.says = append(s.says, f)
				}
			}
		}
	}
	ensure := ""
	if at := seen(g.result); g.Intn(5) == 0 && len(at) > 0 {
		s := &spotOfClaim{vars: []varOf{{id: -1, name: "result", kind: "int"}, params[0]}}
		if ensure = g.fact(s, at, false); ensure != "" {
			ensure = "    ensure " + ensure + "\n"
		}
	}
	if ensure == "" {
		places := slices.DeleteFunc(slices.Clone(g.places), func(s *spotOfClaim) bool { return len(seen(s)) == 0 })
		if len(places) == 0 {
			return "", 0
		}
		isStale := func(s *spotOfClaim) bool {
			return s.stale != nil && slices.ContainsFunc(seen(s), func(now map[int]thing) bool { return !isSame(now[s.stale[0].id], now[s.stale[1].id]) })
		}
		late := slices.DeleteFunc(slices.Clone(places), func(s *spotOfClaim) bool { return !isStale(s) })
		if len(late) > 0 && g.Intn(4) > 0 {
			places = late
		}
		s := places[g.Intn(len(places))]
		says := "0 == 1"
		switch k := g.Intn(4); {
		case k < 2 && isStale(s): // which follows where a check forgets that it was changed
			says = s.stale[0].name + " == " + s.stale[1].name
		case k > 0:
			if f := g.fact(s, seen(s), false); f != "" {
				says = f
			}
		}
		s.says, s.claim = []string{says}, true
	}
	p := &sheet{}
	p.WriteString(claimedTypes)
	p.WriteString("fn f(n: int, isOn: bool, given: List[int], some: Option[int]) -> int:\n    require 0 <= n < 7 and len(given) < 5 and all(0 <= x < 7 for x in given)\n    require some is Some implies 0 <= some.value < 7\n" + ensure)
	writeActs(body, p, "    ")
	return p.String(), p.line
}

func runActs(b []deed, w *trial) leaving {
	for _, s := range b {
		if w.left--; w.left < 0 {
			return tooLong
		}
		if how := s.run(w); how != goesOn {
			return how
		}
	}
	return goesOn
}

func writeActs(b []deed, p *sheet, in string) {
	from := p.Len()
	for _, s := range b {
		s.write(p, in)
	}
	if p.Len() == from {
		p.put(in, "pass")
	}
}

// fact gives something that is true at all of some places, or false at one of them.
func (g *claiming) fact(s *spotOfClaim, at []map[int]thing, isTrue bool) string {
	for range 30 {
		f := g.guess(s, at[g.Intn(len(at))])
		if f.text == "" {
			continue
		}
		holds := !slices.ContainsFunc(at, func(vars map[int]thing) bool { return !f.of(&trial{vars: vars}) })
		if holds == isTrue {
			if s.round != nil && isTrue || f.text != "" {
				return f.text
			}
		}
	}
	return ""
}

// guess says something of the variables at a place, which is mostly true for what they are in one run.
func (g *claiming) guess(s *spotOfClaim, now map[int]thing) termOf[bool] {
	var out termOf[bool]
	v := s.vars[g.Intn(len(s.vars))]
	if g.Intn(2) == 0 { // the latest are the most interesting
		v = s.vars[len(s.vars)-1-g.Intn(min(4, len(s.vars)))]
	}
	if now[v.id] == nil {
		return out
	}
	var numbers []termOf[int64]
	for _, x := range s.vars {
		if now[x.id] != nil {
			numbers = append(numbers, numbersOf(x, now[x.id])...)
		}
	}
	is := func(format string, of func(w *trial) bool, args ...any) {
		out = termOf[bool]{fmt.Sprintf(format, args...), of}
	}
	about := func(x termOf[int64]) {
		c := x.of(&trial{vars: now})
		y := numbers[g.Intn(len(numbers))]
		switch g.Intn(6) {
		case 0, 1:
			is("%s == %d", func(w *trial) bool { return x.of(w) == c }, x.text, c)
		case 2:
			is("%s <= %d", func(w *trial) bool { return x.of(w) <= c }, x.text, c)
		case 3:
			is("%d <= %s", func(w *trial) bool { return x.of(w) >= c }, c, x.text)
		case 4:
			is("%s == %s", func(w *trial) bool { return x.of(w) == y.of(w) }, x.text, y.text)
		case 5:
			is("%s <= %s", func(w *trial) bool { return x.of(w) <= y.of(w) }, x.text, y.text)
		}
	}
	mine := numbersOf(v, now[v.id])
	var others []varOf
	for _, x := range s.vars {
		if x.kind == v.kind && x.id != v.id && now[x.id] != nil {
			others = append(others, x)
		}
	}
	switch {
	case v.kind == "bool":
		is("%s == %v", func(w *trial) bool { return w.vars[v.id] == now[v.id] }, v.name, now[v.id])
	case v.kind == "Tally" && g.Intn(2) == 0:
		what := now[v.id].(tallyOf).seen
		is("%s.seen == %s", func(w *trial) bool { return isSame(w.vars[v.id].(tallyOf).seen, what) }, v.name, listed(what))
	case len(others) > 0 && v.kind != "int" && v.kind != "fn(int) -> int" && g.Intn(4) == 0:
		x := others[g.Intn(len(others))]
		is("%s == %s", func(w *trial) bool { return isSame(w.vars[v.id], w.vars[x.id]) }, v.name, x.name)
	case v.kind == "Option[int]" && g.Intn(2) == 0:
		what := now[v.id].(maybe)
		text := "None"
		if what.is {
			text = fmt.Sprintf("Some(%d)", what.of)
		}
		is("%s == %s", func(w *trial) bool { return w.vars[v.id] == thing(what) }, v.name, text)
	case v.kind == "List[int]" && g.Intn(3) == 0:
		what := now[v.id]
		is("%s == %s", func(w *trial) bool { return isSame(w.vars[v.id], what) }, v.name, listed(what.([]int64)))
	case v.kind == "List[int]" && g.Intn(3) == 0:
		c := g.Int63n(7)
		is("all(x <= %d for x in %s)", func(w *trial) bool {
			return !slices.ContainsFunc(w.vars[v.id].([]int64), func(x int64) bool { return x > c })
		}, c, v.name)
	case len(mine) == 0:
		return out
	default:
		about(mine[g.Intn(len(mine))])
	}
	if r := s.round; r != nil && g.Intn(2) == 0 && now[r.id] != nil {
		inner, k := out, g.Int63n(3)
		is("%s >= %d implies %s", func(w *trial) bool { return w.int(r.id) < k || inner.of(w) }, r.name, k, inner.text)
	}
	return out
}

func listed(xs []int64) string { return strings.ReplaceAll(fmt.Sprint(xs), " ", ", ") }

// numbersOf gives the numbers that can be read of a variable that is now v, in promises and proofs.
func numbersOf(x varOf, v thing) []termOf[int64] {
	one := func(text string, of func(v thing) int64) termOf[int64] {
		return termOf[int64]{text, func(w *trial) int64 { return of(w.vars[x.id]) }}
	}
	switch x.kind {
	case "int":
		return []termOf[int64]{one(x.name, func(v thing) int64 { return v.(int64) })}
	case "List[int]":
		return []termOf[int64]{one("len("+x.name+")", func(v thing) int64 { return int64(len(v.([]int64))) })}
	case "Pair":
		return []termOf[int64]{one(x.name+".first", func(v thing) int64 { return v.(pairOf).first }), one(x.name+".second", func(v thing) int64 { return v.(pairOf).second })}
	case "Told":
		return []termOf[int64]{one(x.name+".was", func(v thing) int64 { return v.(toldOf).was }), one(x.name+".now", func(v thing) int64 { return v.(toldOf).now })}
	case "Span":
		return []termOf[int64]{one(x.name+".low", func(v thing) int64 { return v.(spanOf).low }), one(x.name+".high", func(v thing) int64 { return v.(spanOf).high })}
	case "Tally":
		return []termOf[int64]{one("len("+x.name+".seen)", func(v thing) int64 { return int64(len(v.(tallyOf).seen)) })}
	case "Shared[Pair]":
		return []termOf[int64]{one(x.name+".value.first", func(v thing) int64 { return v.(sharedOf).first }), one(x.name+".value.second", func(v thing) int64 { return v.(sharedOf).second })}
	case "List[Pair]":
		return []termOf[int64]{one("len("+x.name+")", func(v thing) int64 { return int64(len(v.([]pairOf))) }), one("("+x.name+"[0].first if len("+x.name+") > 0 else -1)", func(v thing) int64 {
			if xs := v.([]pairOf); len(xs) > 0 {
				return xs[0].first
			}
			return -1
		})}
	case "fn(int) -> int":
		return []termOf[int64]{one(x.name+"(3)", func(v thing) int64 { return (3 + v.(addsOf).by) % 7 })}
	case "Kind":
		return []termOf[int64]{one("("+x.name+".at if "+x.name+" is Full else -1)", func(v thing) int64 {
			if k := v.(kindOf); k.full {
				return k.at
			}
			return -1
		}), one("("+x.name+".was if "+x.name+" is Full else -2)", func(v thing) int64 {
			if k := v.(kindOf); k.full {
				return k.was
			}
			return -2
		})}
	}
	return nil
}

func (g *claiming) declare(name, kind string, mut, ghost bool) varOf {
	g.ids++
	v := varOf{id: g.ids, name: name, kind: kind, mut: mut, ghost: ghost}
	g.vars = append(g.vars, v)
	return v
}

// newName takes one that is not in reach. So names come again where the ones before have ended.
func (g *claiming) newName() string {
	for k := 0; ; k++ {
		for _, n := range []string{"alpha", "beta", "gamma", "delta", "kappa", "sigma"} {
			if k > 0 {
				n += strconv.Itoa(k)
			}
			if !slices.ContainsFunc(g.vars, func(v varOf) bool { return v.name == n }) {
				return n
			}
		}
	}
}

// of gives a variable that the place at hand can read, or change.
func (g *claiming) of(kind string, changes bool) (varOf, bool) {
	var all []varOf
	for _, v := range g.vars {
		if v.kind != kind || v.ghost && !g.ghost || changes && (!v.mut || v.bound || v.ghost != g.ghost) {
			continue
		}
		all = append(all, v)
	}
	if len(all) == 0 {
		return varOf{}, false
	}
	if k := slices.IndexFunc(all, func(v varOf) bool { return v.id == g.aim }); k >= 0 && changes {
		return all[k], true
	}
	return all[g.Intn(len(all))], true
}

// number gives an expression for a number from 0 to 6, and what it is.
func (g *claiming) number() termOf[int64] {
	var all []termOf[int64]
	add := func(text string, of func(w *trial) int64) { all = append(all, termOf[int64]{text, of}) }
	c := g.Int63n(7)
	add(fmt.Sprint(c), func(*trial) int64 { return c })
	for _, v := range g.vars {
		if v.ghost && !g.ghost {
			continue
		}
		switch v.kind {
		case "int":
			add(v.name, func(w *trial) int64 { return w.int(v.id) })
		case "Pair":
			add(v.name+".first", func(w *trial) int64 { return w.vars[v.id].(pairOf).first })
			add(v.name+".second", func(w *trial) int64 { return w.vars[v.id].(pairOf).second })
		case "Told":
			add(v.name+".now", func(w *trial) int64 { return w.vars[v.id].(toldOf).now })
			if g.ghost {
				add(v.name+".was", func(w *trial) int64 { return w.vars[v.id].(toldOf).was })
			}
		case "Tally":
			if g.ghost {
				add("len("+v.name+".seen)", func(w *trial) int64 { return int64(len(w.vars[v.id].(tallyOf).seen)) })
			}
		case "Shared[Pair]":
			add(v.name+".value.second", func(w *trial) int64 { return w.vars[v.id].(sharedOf).second })
		case "fn(int) -> int":
			add(v.name+"(5)", func(w *trial) int64 { return (5 + w.vars[v.id].(addsOf).by) % 7 })
		case "Span":
			add(v.name+".high", func(w *trial) int64 { return w.vars[v.id].(spanOf).high })
		case "List[int]":
			add("len("+v.name+")", func(w *trial) int64 { return int64(len(w.vars[v.id].([]int64))) })
			add(v.name+"[0] if len("+v.name+") > 0 else 4", func(w *trial) int64 {
				if xs := w.vars[v.id].([]int64); len(xs) > 0 {
					return xs[0]
				}
				return 4
			})
		}
	}
	x, y := all[g.Intn(len(all))], all[g.Intn(len(all))]
	within := func(text string, of func(w *trial) int64) termOf[int64] {
		return termOf[int64]{"(" + text + ") % 7", func(w *trial) int64 { return ((of(w) % 7) + 7) % 7 }}
	}
	switch g.Intn(5) {
	case 0:
		return termOf[int64]{fmt.Sprint(c), func(*trial) int64 { return c }}
	case 1:
		return within("("+x.text+") + ("+y.text+")", func(w *trial) int64 { return x.of(w) + y.of(w) })
	case 2:
		return within("("+x.text+") - ("+y.text+")", func(w *trial) int64 { return x.of(w) - y.of(w) })
	}
	return within(x.text, x.of)
}

func (g *claiming) truth() termOf[bool] {
	x, y := g.number(), g.number()
	switch g.Intn(6) {
	case 0:
		if v, ok := g.of("bool", false); ok {
			return termOf[bool]{v.name, func(w *trial) bool { return w.vars[v.id].(bool) }}
		}
	case 1:
		if v, ok := g.of("Option[int]", false); ok {
			return termOf[bool]{v.name + " is Some", func(w *trial) bool { return w.vars[v.id].(maybe).is }}
		}
	case 2:
		if v, ok := g.of("Kind", false); ok {
			return termOf[bool]{v.name + " is not Full", func(w *trial) bool { return !w.vars[v.id].(kindOf).full }}
		}
	case 3:
		return termOf[bool]{x.text + " == " + y.text, func(w *trial) bool { return x.of(w) == y.of(w) }}
	}
	return termOf[bool]{x.text + " < " + y.text, func(w *trial) bool { return x.of(w) < y.of(w) }}
}

// value gives an expression for a value of a kind, which is made for the place that it is given to.
func (g *claiming) value(kind string) termOf[thing] {
	x, y := g.number(), g.number()
	unseen := func() termOf[int64] { // what only proofs know of
		outer := g.ghost
		g.ghost = true
		defer func() { g.ghost = outer }()
		return g.number()
	}
	from, has := g.of(kind, false)
	clone := map[bool]string{false: ".clone()"}[g.ghost]
	if has && kind != "int" && kind != "Told" && kind != "Tally" && kind != "fn(int) -> int" && g.Intn(4) == 0 {
		return termOf[thing]{from.name + clone, func(w *trial) thing { return copied(w.vars[from.id]) }}
	}
	switch kind {
	case "int":
		return termOf[thing]{x.text, func(w *trial) thing { return x.of(w) }}
	case "Pair":
		if has && g.Intn(3) == 0 {
			return termOf[thing]{fmt.Sprintf("%s%s.with(second = %s)", from.name, clone, x.text), func(w *trial) thing { return pairOf{w.vars[from.id].(pairOf).first, x.of(w)} }}
		}
		return termOf[thing]{fmt.Sprintf("Pair(%s, %s)", x.text, y.text), func(w *trial) thing { return pairOf{x.of(w), y.of(w)} }}
	case "Told":
		z := unseen()
		return termOf[thing]{fmt.Sprintf("Told(%s, %s)", z.text, y.text), func(w *trial) thing { return toldOf{z.of(w), y.of(w)} }}
	case "Span":
		c := 7 + g.Int63n(3)
		return termOf[thing]{fmt.Sprintf("Span(%s, %d)", x.text, c), func(w *trial) thing { return spanOf{x.of(w), c} }}
	case "Tally":
		return termOf[thing]{"Tally.new()", func(*trial) thing { return tallyOf{[]int64{}} }}
	case "Shared[Pair]":
		return termOf[thing]{fmt.Sprintf("Shared.new(Pair(%s, %s))", x.text, y.text), func(w *trial) thing { return sharedOf{x.of(w), y.of(w)} }}
	case "List[Pair]":
		return termOf[thing]{fmt.Sprintf("[Pair(%s, 1), Pair(2, %s)]", x.text, y.text), func(w *trial) thing { return []pairOf{{x.of(w), 1}, {2, y.of(w)}} }}
	case "fn(int) -> int":
		if n, ok := g.of("int", false); ok && !g.ghost {
			return termOf[thing]{fmt.Sprintf("fn(x) = (x %% 7 + %s %% 7) %% 7", n.name), func(w *trial) thing { return addsOf{(w.int(n.id)%7 + 7) % 7} }}
		}
		return termOf[thing]{"fn(x) = (x % 7 + 2) % 7", func(*trial) thing { return addsOf{2} }}
	case "Kind":
		if g.Intn(3) == 0 {
			return termOf[thing]{"Bare", func(*trial) thing { return kindOf{} }}
		}
		z := unseen()
		return termOf[thing]{fmt.Sprintf("Full(%s, %s, [%s])", z.text, x.text, y.text), func(w *trial) thing { return kindOf{true, z.of(w), x.of(w), []int64{y.of(w)}} }}
	case "Option[int]":
		if g.Intn(3) == 0 {
			return termOf[thing]{"None", func(*trial) thing { return maybe{} }}
		}
		return termOf[thing]{"Some(" + x.text + ")", func(w *trial) thing { return maybe{true, x.of(w)} }}
	}
	if has && g.ghost && g.Intn(2) == 0 {
		return termOf[thing]{fmt.Sprintf("%s + [%s]", from.name, x.text), func(w *trial) thing { return append(slices.Clone(w.vars[from.id].([]int64)), x.of(w)) }}
	}
	if has && g.Intn(3) == 0 {
		c := g.Int63n(7)
		return termOf[thing]{fmt.Sprintf("[(x + %d) %% 7 for x in %s if x != %d]", c, from.name, c), func(w *trial) thing {
			out := []int64{}
			for _, x := range w.vars[from.id].([]int64) {
				if x != c {
					out = append(out, (x+c)%7)
				}
			}
			return out
		}}
	}
	return termOf[thing]{fmt.Sprintf("[%s, %s]", x.text, y.text), func(w *trial) thing { return []int64{x.of(w), y.of(w)} }}
}

func (g *claiming) fresh(kind string, ghost bool) deed {
	outer := g.ghost
	g.ghost = outer || ghost
	x := g.value(kind)
	g.ghost = outer
	v := g.declare(g.newName(), kind, true, ghost || outer)
	unseen := ghost || outer
	return deed{func(p *sheet, in string) {
		if ghost && !outer {
			p.put(in, "proof:")
			in += "    "
		}
		p.put(in, "mut %s: %s = %s", v.name, kind, x.text)
		p.reads(in, unseen, v.name)
	}, func(w *trial) leaving { w.vars[v.id] = x.of(w); return goesOn }}
}

// block writes what stands below another line.
func (g *claiming) block(do func() []deed) []deed {
	had := len(g.vars)
	out := do()
	g.vars = g.vars[:had:had]
	return out
}

func (g *claiming) few(most int) []deed {
	return g.block(func() (out []deed) {
		for range 1 + g.Intn(most) {
			out = append(out, g.act())
		}
		return out
	})
}

func (g *claiming) spot(round *varOf) *spotOfClaim {
	return &spotOfClaim{vars: slices.Clone(g.vars), round: round}
}

func (s *spotOfClaim) note(w *trial) {
	now := map[int]thing{}
	for _, v := range s.vars {
		if x := w.vars[v.id]; x != nil {
			now[v.id] = copied(x)
		}
	}
	w.seen[s] = append(w.seen[s], now)
}

// place is where the claim can stand.
func (g *claiming) place() deed {
	s, ghost := g.spot(nil), g.ghost
	g.places = append(g.places, s)
	return deed{func(p *sheet, in string) {
		if !s.claim {
			return
		}
		if !ghost {
			p.put(in, "proof:")
			in += "    "
		}
		p.put(in, "assert %s", s.says[0])
		p.line = strings.Count(p.String(), "\n")
	}, func(w *trial) leaving { s.note(w); return goesOn }}
}

func (g *claiming) returns() deed {
	x := g.number()
	s := g.result
	return deed{func(p *sheet, in string) { p.put(in, "return %s", x.text) }, func(w *trial) leaving {
		w.gave = x.of(w)
		w.vars[-1] = w.gave
		s := s
		now := maps.Clone(map[int]thing{-1: w.gave})
		for _, v := range s.vars {
			now[v.id] = w.vars[v.id]
		}
		w.seen[s] = append(w.seen[s], now)
		return gaveBack
	}}
}

// oneLine is a statement that stands on one.
func oneLine(format string, does func(w *trial), args ...any) deed {
	text := fmt.Sprintf(format, args...)
	return deed{func(p *sheet, in string) { p.put(in, "%s", text) }, func(w *trial) leaving { does(w); return goesOn }}
}

func (g *claiming) act() deed {
	if g.budget--; g.budget < 0 { // nothing that has more within
		return g.change()
	}
	if g.Intn(5) == 0 {
		return g.place()
	}
	if g.Intn(4) == 0 {
		if d, ok := g.remembers(); ok {
			return d
		}
	}
	if g.ghost {
		return g.step()
	}
	switch k := g.Intn(24); {
	case k < 6:
		return g.proof()
	case k < 9:
		return g.change()
	case k < 11 && g.loops < 2:
		return g.loop()
	case k < 13 && g.loops < 2:
		return g.while()
	case k < 16:
		return g.choice()
	case k < 18:
		return g.cases()
	case k < 19:
		return g.fresh(pickOf(g.Rand, "int", "List[int]", "Pair", "Kind"), false)
	default:
		return g.call()
	}
}

// remembers does something behind a proof that keeps what a variable was.
func (g *claiming) remembers() (deed, bool) {
	var all []varOf
	for _, v := range g.vars {
		if v.mut && !v.bound && v.kind != "fn(int) -> int" {
			all = append(all, v)
		}
	}
	if len(all) == 0 {
		return deed{}, false
	}
	v, outer := all[g.Intn(len(all))], g.ghost
	was := g.declare(g.newName(), v.kind, false, true)
	aimed := g.aim
	g.aim = v.id
	var does deed
	switch k := g.Intn(6); {
	case k < 2 && !outer && g.loops < 2:
		does = g.loop()
	case k == 2 && !outer && g.loops < 2:
		does = g.while()
	case k == 3:
		does = g.choice()
	default:
		does = g.act()
	}
	g.aim = aimed
	at := g.place()
	g.places[len(g.places)-1].stale = []varOf{v, was}
	return deed{func(p *sheet, in string) {
		to := in
		if !outer {
			p.put(in, "proof:")
			to += "    "
		}
		p.put(to, "%s = %s", was.name, v.name)
		p.reads(to, true, was.name)
		does.write(p, in)
		at.write(p, in)
	}, func(w *trial) leaving {
		w.vars[was.id] = copied(w.vars[v.id])
		if how := does.run(w); how != goesOn {
			return how
		}
		return at.run(w)
	}}, true
}

func (g *claiming) proof() deed {
	outer := g.ghost
	g.ghost = true
	var body []deed
	for range 1 + g.Intn(3) { // a name of it can be read by the proofs behind it
		body = append(body, g.act())
	}
	g.ghost = outer
	return deed{func(p *sheet, in string) {
		p.put(in, "proof:")
		writeActs(body, p, in+"    ")
	}, func(w *trial) leaving { return runActs(body, w) }}
}

// change gives a variable another value.
func (g *claiming) change() deed {
	kinds := []string{"int", "List[int]"}
	if !g.ghost {
		kinds = append(kinds, claimedKinds...)
	}
	for range 10 {
		kind := kinds[g.Intn(len(kinds))]
		if k := slices.IndexFunc(g.vars, func(v varOf) bool { return v.id == g.aim }); k >= 0 && g.Intn(2) == 0 && slices.Contains(kinds, g.vars[k].kind) {
			kind = g.vars[k].kind
		}
		v, ok := g.of(kind, true)
		if !ok {
			continue
		}
		x := g.number()
		if !g.ghost && g.Intn(2) == 0 {
			switch kind {
			case "Pair":
				return oneLine("%s.first = %s", func(w *trial) {
					w.vars[v.id] = pairOf{x.of(w), w.vars[v.id].(pairOf).second}
				}, v.name, x.text)
			case "Shared[Pair]":
				return oneLine("%s.value.first = %s", func(w *trial) {
					w.vars[v.id] = sharedOf{x.of(w), w.vars[v.id].(sharedOf).second}
				}, v.name, x.text)
			case "List[Pair]":
				return deed{func(p *sheet, in string) {
					p.put(in, "if len(%s) > 0:", v.name)
					p.put(in, "    %s[0].first = %s", v.name, x.text)
				}, func(w *trial) leaving {
					if xs := w.vars[v.id].([]pairOf); len(xs) > 0 {
						xs[0].first = x.of(w)
					}
					return goesOn
				}}
			case "List[int]":
				return deed{func(p *sheet, in string) {
					p.put(in, "if len(%s) > 1:", v.name)
					p.put(in, "    %s[1] = %s", v.name, x.text)
				}, func(w *trial) leaving {
					if xs := w.vars[v.id].([]int64); len(xs) > 1 {
						xs[1] = x.of(w)
					}
					return goesOn
				}}
			}
		}
		y := g.value(kind)
		return oneLine("%s = %s", func(w *trial) { w.vars[v.id] = y.of(w) }, v.name, y.text)
	}
	return g.place()
}

// call does something by a function or a method that changes what it is given.
func (g *claiming) call() deed {
	x := g.number()
	switch g.Intn(14) {
	case 0:
		if v, ok := g.of("int", true); ok {
			to, has := g.of("int", true)
			if has && to.id != v.id {
				return oneLine("%s = bump(mut %s)", func(w *trial) { w.vars[to.id] = w.int(v.id); w.vars[v.id] = w.int(v.id) + 1 }, to.name, v.name)
			}
			return oneLine("_ = bump(mut %s)", func(w *trial) { w.vars[v.id] = w.int(v.id) + 1 }, v.name)
		}
	case 1:
		if v, ok := g.of("List[int]", true); ok {
			return oneLine("keep(mut %s, %s, %s)", func(w *trial) { w.vars[v.id] = append(slices.Clone(w.vars[v.id].([]int64)), x.of(w)) }, v.name, x.text, "3")
		}
	case 2:
		if v, ok := g.of("Span", true); ok {
			return oneLine("%s.widen(%s)", func(w *trial) {
				s, by := w.vars[v.id].(spanOf), x.of(w)
				w.vars[v.id] = spanOf{s.low - by, s.high + by}
			}, v.name, x.text)
		}
	case 3:
		v, ok := g.of("Span", true)
		if to, has := g.of("int", true); ok && has {
			return oneLine("%s = %s.shift(%s)", func(w *trial) {
				s, by := w.vars[v.id].(spanOf), x.of(w)
				w.vars[v.id], w.vars[to.id] = spanOf{s.low + by, s.high + by}, s.low
			}, to.name, v.name, x.text)
		}
	case 4:
		if v, ok := g.of("List[int]", true); ok {
			return oneLine("%s", func(w *trial) { w.vars[v.id] = append(slices.Clone(w.vars[v.id].([]int64)), x.of(w)) }, v.name+".push("+x.text+")")
		}
	case 5:
		if v, ok := g.of("int", true); ok {
			c := g.Int63n(7)
			start := map[bool]string{true: "spawn "}[g.Intn(2) == 0]
			if start != "" {
				name := g.newName()
				return deed{func(p *sheet, in string) {
					p.put(in, "if %d >= 0:", c)
					p.put(in, "    %s = spawn atMost(%s, %d)", name, x.text, c)
					p.put(in, "    %s = %s.wait()", v.name, name)
				}, func(w *trial) leaving { w.vars[v.id] = min(x.of(w), c); return goesOn }}
			}
			return oneLine("%s = atMost(%s, %d)", func(w *trial) { w.vars[v.id] = min(x.of(w), c) }, v.name, x.text, c)
		}
	case 7, 8:
		if v, ok := g.of("Tally", true); ok {
			return oneLine("%s.add(%s)", func(w *trial) { w.vars[v.id] = tallyOf{append(slices.Clone(w.vars[v.id].(tallyOf).seen), x.of(w))} }, v.name, x.text)
		}
	case 9:
		v, ok := g.of("Tally", false)
		if to, has := g.of("int", true); ok && has {
			return oneLine("%s = %s.last()", func(w *trial) {
				w.vars[to.id] = int64(0)
				if xs := w.vars[v.id].(tallyOf).seen; len(xs) > 0 {
					w.vars[to.id] = xs[len(xs)-1]
				}
			}, to.name, v.name)
		}
	case 10:
		v, ok := g.of("List[int]", false)
		if to, has := g.of("int", true); ok && has {
			c := g.Int63n(7)
			return oneLine("%s = pick(%s, %d)", func(w *trial) {
				w.vars[to.id] = c
				if xs := w.vars[v.id].([]int64); len(xs) > 0 {
					w.vars[to.id] = xs[0]
				}
			}, to.name, v.name, c)
		}
	case 11:
		if v, ok := g.of("Pair", true); ok {
			return oneLine("_ = bump(mut %s.second)", func(w *trial) {
				p := w.vars[v.id].(pairOf)
				w.vars[v.id] = pairOf{p.first, p.second + 1}
			}, v.name)
		}
	case 12:
		a, ok := g.of("int", true)
		if b, has := g.of("int", true); ok && has && a.id != b.id {
			return oneLine("%s, %s = (%s, %s)", func(w *trial) { w.vars[a.id], w.vars[b.id] = w.vars[b.id], w.vars[a.id] }, a.name, b.name, b.name, a.name)
		}
	case 13:
		if v, ok := g.of("List[int]", true); ok {
			to, has := g.of("int", true)
			if !has {
				break
			}
			return deed{func(p *sheet, in string) {
				p.put(in, "if len(%s) > 0:", v.name)
				p.put(in, "    %s = %s.pop()", to.name, v.name)
			}, func(w *trial) leaving {
				xs := w.vars[v.id].([]int64)
				if len(xs) == 0 {
					return goesOn
				}
				w.vars[to.id], w.vars[v.id] = xs[len(xs)-1], slices.Clone(xs[:len(xs)-1])
				return goesOn
			}}
		}
	case 6:
		a, ok := g.of("int", true)
		if b, has := g.of("int", true); ok && has && a.id != b.id {
			return oneLine("%s, %s = split(%s)", func(w *trial) {
				n := x.of(w)
				w.vars[a.id], w.vars[b.id] = n/2, n-n/2
			}, a.name, b.name, x.text)
		}
	}
	return g.change()
}

// manyWays gives more ways through the function than are looked at one by one, so that they meet.
func (g *claiming) manyWays() (out []deed) {
	for range 9 + g.Intn(3) {
		c := g.truth()
		yes, no := g.change(), g.change()
		both := g.Intn(3) == 0
		out = append(out, deed{func(p *sheet, in string) {
			p.put(in, "if %s:", c.text)
			writeActs([]deed{yes}, p, in+"    ")
			if both {
				p.put(in, "else:")
				writeActs([]deed{no}, p, in+"    ")
			}
		}, func(w *trial) leaving {
			if c.of(w) {
				return yes.run(w)
			} else if both {
				return no.run(w)
			}
			return goesOn
		}})
	}
	return out
}

func (g *claiming) choice() deed {
	c, d := g.truth(), g.truth()
	yes, no := g.few(3), g.few(2)
	var between []deed
	if g.Intn(3) == 0 {
		between = g.few(2)
	}
	leaves := g.leaving()
	if leaves != nil && g.Intn(3) == 0 {
		yes = append(yes, *leaves)
	}
	return deed{func(p *sheet, in string) {
		p.put(in, "if %s:", c.text)
		writeActs(yes, p, in+"    ")
		if between != nil {
			p.put(in, "elif %s:", d.text)
			writeActs(between, p, in+"    ")
		}
		p.put(in, "else:")
		writeActs(no, p, in+"    ")
	}, func(w *trial) leaving {
		switch {
		case c.of(w):
			return runActs(yes, w)
		case between != nil && d.of(w):
			return runActs(between, w)
		}
		return runActs(no, w)
	}}
}

// leaving gives a statement that leaves the loop or the function at hand, or nil in a proof.
func (g *claiming) leaving() *deed {
	if g.ghost {
		return nil
	}
	out := g.returns()
	if how := g.Intn(3); how > 0 && g.loops > 0 {
		word := []string{"break", "continue"}[how-1]
		out = deed{func(p *sheet, in string) { p.put(in, "%s", word) }, func(*trial) leaving { return []leaving{leavesLoop, nextRound}[how-1] }}
	}
	return &out
}

// cases takes a value apart.
func (g *claiming) cases() deed {
	bind := func(w *trial, v varOf, x thing) { w.vars[v.id] = x }
	still := func(v varOf) func() { // it cannot change while a match looks inside
		k := slices.IndexFunc(g.vars, func(x varOf) bool { return x.id == v.id })
		was := g.vars[k].bound
		g.vars[k].bound = true
		return func() { g.vars[k].bound = was }
	}
	if v, ok := g.of("Kind", false); ok && g.Intn(2) == 0 {
		defer still(v)()
		var at, was, more varOf
		full := g.block(func() []deed {
			at, was, more = g.declare(g.newName(), "int", false, g.ghost), varOf{}, varOf{}
			was = g.declare(g.newName(), "int", false, true)
			more = g.declare(g.newName(), "List[int]", false, g.ghost)
			return g.few(3)
		})
		bare := g.few(2)
		return g.matching(v, fmt.Sprintf("Full(%s, %s, %s)", was.name, at.name, more.name), []string{was.name, at.name, more.name}, full, "Bare", bare, func(w *trial) bool {
			k := w.vars[v.id].(kindOf)
			if k.full {
				bind(w, at, k.at)
				bind(w, was, k.was)
				bind(w, more, slices.Clone(k.more))
			}
			return k.full
		})
	}
	v, _ := g.of("Option[int]", false)
	defer still(v)()
	var of varOf
	some := g.block(func() []deed {
		of = g.declare(g.newName(), "int", false, g.ghost)
		return g.few(3)
	})
	c := g.Int63n(7)
	if g.Intn(3) == 0 {
		return g.matching(v, fmt.Sprintf("Some(%s) if %s != %d", of.name, of.name, c), []string{of.name}, some, "_", g.few(2), func(w *trial) bool {
			x := w.vars[v.id].(maybe)
			bind(w, of, x.of)
			return x.is && x.of != c
		})
	}
	return g.matching(v, "Some("+of.name+")", []string{of.name}, some, "None", g.few(2), func(w *trial) bool {
		x := w.vars[v.id].(maybe)
		bind(w, of, x.of)
		return x.is
	})
}

func (g *claiming) matching(v varOf, one string, names []string, yes []deed, other string, no []deed, is func(w *trial) bool) deed {
	ghost := g.ghost
	return deed{func(p *sheet, in string) {
		p.put(in, "match %s:", v.name)
		p.put(in, "    case %s:", one)
		p.reads(in+"        ", ghost, names...)
		writeActs(yes, p, in+"        ")
		p.put(in, "    case %s:", other)
		writeActs(no, p, in+"        ")
	}, func(w *trial) leaving {
		if is(w) {
			return runActs(yes, w)
		}
		return runActs(no, w)
	}}
}

func (g *claiming) rounds(p *sheet, in string, head *spotOfClaim, body []deed, names ...string) {
	for _, f := range head.says {
		p.put(in, "    invariant %s", f)
	}
	p.reads(in+"    ", false, names...)
	writeActs(body, p, in+"    ")
}

// loop goes over a range or a list.
func (g *claiming) loop() deed {
	g.loops++
	defer func() { g.loops-- }()
	had := len(g.vars)
	defer func() { g.vars = g.vars[:had:had] }()
	list, over := g.of("List[int]", false)
	over = over && g.Intn(2) == 0
	if over && list.mut { // it cannot change while the loop goes over it
		k := slices.IndexFunc(g.vars, func(v varOf) bool { return v.id == list.id })
		g.vars[k].mut = false
		defer func() { g.vars[k].mut = true }()
	}
	most := g.number()
	at := g.declare(g.newName(), "int", false, false)
	head := g.spot(&at)
	g.spots = append(g.spots, head)
	var x varOf
	if over {
		x = g.declare(g.newName(), "int", false, false)
	}
	body := g.few(4)
	return deed{func(p *sheet, in string) {
		if over {
			p.put(in, "for %s, %s in %s:", at.name, x.name, list.name)
			g.rounds(p, in, head, body, at.name, x.name)
			return
		}
		p.put(in, "for %s in range(%s):", at.name, most.text)
		g.rounds(p, in, head, body, at.name)
	}, func(w *trial) leaving {
		var xs []int64
		end := most.of(w)
		if over {
			xs = slices.Clone(w.vars[list.id].([]int64))
			end = int64(len(xs))
		}
		for i := int64(0); ; i++ {
			w.vars[at.id] = i
			head.note(w)
			if i >= end {
				return goesOn
			}
			if over {
				w.vars[x.id] = xs[i]
			}
			switch how := runActs(body, w); how {
			case leavesLoop:
				return goesOn
			case gaveBack, tooLong:
				return how
			}
		}
	}}
}

func (g *claiming) while() deed {
	g.loops++
	defer func() { g.loops-- }()
	most := g.Int63n(5)
	count := g.declare(g.newName(), "int", true, false)
	g.vars[len(g.vars)-1].bound = true
	c := g.truth()
	head := g.spot(&count)
	g.spots = append(g.spots, head)
	body := g.few(4)
	return deed{func(p *sheet, in string) {
		p.put(in, "mut %s = 0", count.name)
		p.put(in, "while %s < %d and not (%s):", count.name, most, c.text)
		p.put(in, "    decreases %d - %s", most, count.name)
		for _, f := range head.says {
			p.put(in, "    invariant %s", f)
		}
		p.put(in, "    %s += 1", count.name)
		writeActs(body, p, in+"    ")
	}, func(w *trial) leaving {
		w.vars[count.id] = int64(0)
		for {
			if head.note(w); w.int(count.id) >= most || c.of(w) {
				return goesOn
			}
			w.vars[count.id] = w.int(count.id) + 1
			switch how := runActs(body, w); how {
			case leavesLoop:
				return goesOn
			case gaveBack, tooLong:
				return how
			}
		}
	}}
}

// step is a statement of a proof.
func (g *claiming) step() deed {
	switch g.Intn(8) {
	case 0, 1, 2:
		return g.change()
	case 3:
		return g.choice()
	case 4:
		return g.cases()
	case 5:
		return g.fresh(pickOf(g.Rand, "int", "List[int]"), false)
	case 6:
		x := g.number()
		return oneLine("isWithin(%s, 7)", func(*trial) {}, x.text)
	}
	// What the steps of an assertion change is as it was behind them.
	s := g.spot(nil)
	g.spots = append(g.spots, s)
	body := g.few(3)
	return deed{func(p *sheet, in string) {
		says := "1 == 1"
		if len(s.says) > 0 {
			says = s.says[0]
		}
		p.put(in, "assert %s:", says)
		writeActs(body, p, in+"    ")
	}, func(w *trial) leaving {
		s.note(w)
		before := map[int]thing{}
		for id, x := range w.vars {
			before[id] = copied(x)
		}
		how := runActs(body, w)
		w.vars = before
		return how
	}}
}
