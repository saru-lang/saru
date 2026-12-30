package toolchain

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// A Value holds a type that is stored in another way than its promises say, so a list of them
// stands for a list of others.
const meantSpec = `type Value = Null | Number(size: int) | Text(text: string) | Array(items: Items) implements Clone

type Items = List[Value] implements Clone:
    fn of(items: List[Value]) -> Items:
        ensure result == items

    fn list(self) -> List[Value]:
        ensure result == self

    fn add(mut self, x: Value):
        ensure self == old(self) + [x]

`

const meantItems = `impl Items:
    shared: Shared[List[Value]]

    represents self.shared.value

    impl of(move items: List[Value]) -> Items:
        return Items(Shared.new(items))

    impl list(self) -> view List[Value]:
        return self.shared.value

    impl add(mut self, move x: Value):
        self.shared.value.push(x)

`

const (
	presentSpec = "fn present(xs: List[Value]) -> List[Value]:\n    return [x for x in xs if x is not Null]\n"
	boxedSpec   = "fn boxed(xs: List[Value]) -> List[Value]:\n    return [Array([x]) for x in xs]\n"
	innerSpec   = "fn inner(xs: List[Value]) -> List[Value]:\n    return [Array([y for y in x.items if y is not Null]) for x in xs if x is Array]\n"
	sizedSpec   = `fn orNumber(x: Value, n: int) -> Value:
    return Number(n) if x is Null else x

fn sized(xs: List[Value], n: int) -> List[Value]:
    return [Number(n) if x is Null else x for x in xs]
`
	sizedCode = `impl orNumber(x: Value, n: int) -> Value:
    if x is Null:
        return Number(n)
    return x.clone()

impl sized(xs: List[Value], n: int) -> List[Value]:
    return [%s for x in xs]
`
)

// Code makes such a list with for, or with a loop, and nothing has to be shown in between.
func TestListsOfWhatStandsForOthers(t *testing.T) {
	t.Parallel()
	loop := func(head, says, does string) string {
		return "impl " + head + " -> List[Value]:\n    mut out: List[Value] = []\n    for i in range(len(xs)):\n        invariant out == [" + says + "]\n" + does + "    return out\n"
	}
	const filter, box = "x for x in xs[:i] if x is not Null", "Array([x]) for x in xs[:i]"
	for name, c := range map[string]struct {
		spec, code string
		wrong      bool
	}{
		"a filter":                   {presentSpec, "impl present(xs: List[Value]) -> List[Value]:\n    return [x.clone() for x in xs if x is not Null]\n", false},
		"a filter that takes":        {presentSpec, "impl present(move xs: List[Value]) -> List[Value]:\n    return [x for x in move xs if x is not Null]\n", false},
		"another filter":             {presentSpec, "impl present(xs: List[Value]) -> List[Value]:\n    return [x.clone() for x in xs if x is not Array]\n", true},
		"no filter":                  {presentSpec, "impl present(xs: List[Value]) -> List[Value]:\n    return [x.clone() for x in xs]\n", true},
		"a loop that filters":        {presentSpec, loop("present(xs: List[Value])", filter, "        if xs[i] is not Null:\n            out.push(xs[i].clone())\n"), false},
		"a loop that keeps all":      {presentSpec, loop("present(xs: List[Value])", filter, "        out.push(xs[i].clone())\n"), true},
		"a loop that takes":          {presentSpec, strings.Replace(loop("present(move xs: List[Value])", filter, "        if x is not Null:\n            out.push(x)\n"), "i in range(len(xs))", "i, x in move xs", 1), false},
		"a box for each":             {boxedSpec, "impl boxed(xs: List[Value]) -> List[Value]:\n    return [Array(Items.of([x.clone()])) for x in xs]\n", false},
		"a box that takes":           {boxedSpec, "impl boxed(move xs: List[Value]) -> List[Value]:\n    return [Array(Items.of([x])) for x in move xs]\n", false},
		"each twice in a box":        {boxedSpec, "impl boxed(xs: List[Value]) -> List[Value]:\n    return [Array(Items.of([x.clone(), x.clone()])) for x in xs]\n", true},
		"nothing in a box":           {boxedSpec, "impl boxed(xs: List[Value]) -> List[Value]:\n    return [Array(Items.of([])) for _ in xs]\n", true},
		"a loop with boxes":          {boxedSpec, loop("boxed(xs: List[Value])", box, "        out.push(Array(Items.of([xs[i].clone()])))\n"), false},
		"a loop with a wrong box":    {boxedSpec, loop("boxed(xs: List[Value])", box, "        out.push(Array(Items.of([Null])))\n"), true},
		"a list within each":         {innerSpec, "impl inner(xs: List[Value]) -> List[Value]:\n    return [Array(Items.of([y.clone() for y in x.items.list() if y is not Null])) for x in xs if x is Array]\n", false},
		"all of that list":           {innerSpec, "impl inner(xs: List[Value]) -> List[Value]:\n    return [Array(Items.of([y.clone() for y in x.items.list()])) for x in xs if x is Array]\n", true},
		"what a function says":       {sizedSpec, fmt.Sprintf(sizedCode, "orNumber(x, n)"), false},
		"another argument":           {sizedSpec, fmt.Sprintf(sizedCode, "orNumber(x, 0)"), true},
		"rows":                       {"fn rows(xs: List[Value]) -> List[List[Value]]:\n    return [[x, Null] for x in xs]\n", "impl rows(xs: List[Value]) -> List[List[Value]]:\n    return [[x.clone(), Null] for x in xs]\n", false},
		"rows with another end":      {"fn rows(xs: List[Value]) -> List[List[Value]]:\n    return [[x, Null] for x in xs]\n", "impl rows(xs: List[Value]) -> List[List[Value]]:\n    return [[x.clone(), Number(0)] for x in xs]\n", true},
		"values made from numbers":   {"fn made(ns: List[int]) -> List[Value]:\n    return [Number(n) for n in ns if n > 2]\n", "impl made(ns: List[int]) -> List[Value]:\n    return [Number(n) for n in ns if n > 2]\n", false},
		"numbers from values":        {"fn sizes(xs: List[Value]) -> List[int]:\n    return [x.size for x in xs if x is Number]\n", "impl sizes(xs: List[Value]) -> List[int]:\n    return [x.size for x in xs if x is Number]\n", false},
		"what is in no other list":   {"fn has(items: List[Value], given: Value) -> bool:\n    return any((x is Null) == (given is Null) for x in items)\n\nfn minus(a: Value, b: Value) -> Value:\n    match (a, b):\n        case (Array(xs), Array(ys)): return Array([x for x in xs if not has(ys, x)])\n        case _: return Null\n", "impl minus(a: Value, b: Value) -> Value:\n    match a:\n        case Array(xs):\n            match b:\n                case Array(ys): return Array(Items.of([x.clone() for x in xs.list() if not has(ys.list(), x)]))\n                case _: return Null\n        case _: return Null\n", false},
		"what is in another list":    {"fn has(items: List[Value], given: Value) -> bool:\n    return any((x is Null) == (given is Null) for x in items)\n\nfn minus(a: Value, b: Value) -> Value:\n    match (a, b):\n        case (Array(xs), Array(ys)): return Array([x for x in xs if not has(ys, x)])\n        case _: return Null\n", "impl minus(a: Value, b: Value) -> Value:\n    match a:\n        case Array(xs):\n            match b:\n                case Array(ys): return Array(Items.of([x.clone() for x in xs.list() if has(ys.list(), x)]))\n                case _: return Null\n        case _: return Null\n", true},
		"what is in the same list":   {"fn has(items: List[Value], given: Value) -> bool:\n    return any((x is Null) == (given is Null) for x in items)\n\nfn minus(a: Value, b: Value) -> Value:\n    match (a, b):\n        case (Array(xs), Array(ys)): return Array([x for x in xs if not has(ys, x)])\n        case _: return Null\n", "impl minus(a: Value, b: Value) -> Value:\n    match a:\n        case Array(xs):\n            match b:\n                case Array(_): return Array(Items.of([x.clone() for x in xs.list() if not has(xs.list(), x)]))\n                case _: return Null\n        case _: return Null\n", true},
		"a call for each element":    {"fn most(xs: List[Value], n: int) -> int:\n    ensure result >= 0\n\nfn deepest(x: Value) -> int:\n    ensure result >= 0\n", "impl deepest(x: Value) -> int:\n    decreases size(x), 1\n    match x:\n        case Array(items): return most(items.list(), len(items.list()))\n        case _: return 0\n\nimpl most(xs: List[Value], n: int) -> int:\n    decreases size(xs), 0\n    for i in range(min(n, len(xs))):\n        if deepest(xs[i]) > 3:\n            return 3\n    return 0\n", false},
		"a call for the same list":   {"fn most(xs: List[Value], n: int) -> int:\n    ensure result >= 0\n\nfn deepest(x: Value) -> int:\n    ensure result >= 0\n", "impl deepest(x: Value) -> int:\n    decreases size(x), 1\n    match x:\n        case Array(items): return most(items.list(), len(items.list()))\n        case _: return 0\n\nimpl most(xs: List[Value], n: int) -> int:\n    decreases size(xs), 0\n    for i in range(min(n, len(xs))):\n        if most(xs, i) > 3:\n            return 3\n    return 0\n", true},
		"another element in a proof": {"type Pair(name: string, value: Value) implements Clone\n\nfn first(ps: List[Pair]) -> List[Pair]:\n    require len(ps) > 0\n    return set(ps, 0, Pair(\"a\", Null))\n", "impl first(ps: List[Pair]) -> List[Pair]:\n    mut out = ps.clone()\n    assert set(out, 0, Pair(\"a\", Null)) == set(ps, 0, Pair(\"a\", Null))\n    out[0] = Pair(\"a\", Null)\n    return out\n", false},
		"what is equal":              {"fn flag(isSo: bool) -> Value:\n    return Number(1) if isSo else Null\n\nfn like(xs: List[Value], given: Value) -> List[Value]:\n    ensure len(result) == len(xs)\n", "impl like(xs: List[Value], given: Value) -> List[Value]:\n    return [flag(x == given) for x in xs]\n", false},
		"a list in a recursion":      {"fn plain(x: Value) -> Value:\n    decreases size(x)\n    match x:\n        case Array(items): return Array([plain(y) for y in items])\n        case Number(_): return Null\n        case _: return x\n", "impl plain(x: Value) -> Value:\n    decreases size(x), 1\n    match x:\n        case Array(items): return Array(Items.of(allPlain(items.list())))\n        case Number(_): return Null\n        case _: return x.clone()\n\nfn allPlain(xs: List[Value]) -> List[Value]:\n    ensure result == [plain(x) for x in xs]\n    decreases size(xs), 0\n    mut out: List[Value] = []\n    for i, x in xs:\n        invariant out == [plain(y) for y in xs[:i]]\n        out.push(plain(x))\n    return out\n", false},
		"and none in it":             {"fn plain(x: Value) -> Value:\n    decreases size(x)\n    match x:\n        case Array(items): return Array([plain(y) for y in items])\n        case Number(_): return Null\n        case _: return x\n", "impl plain(x: Value) -> Value:\n    decreases size(x), 1\n    match x:\n        case Array(items): return Array(Items.of(allPlain(items.list())))\n        case Number(_): return Null\n        case _: return x.clone()\n\nfn allPlain(xs: List[Value]) -> List[Value]:\n    ensure result == [plain(x) for x in xs]\n    decreases size(xs), 0\n    mut out: List[Value] = []\n    for i, x in xs:\n        invariant out == [plain(y) for y in xs[:i]]\n        out.push(x.clone())\n    return out\n", true},
		"such a list in a call":      {"fn plain(x: Value) -> Value:\n    decreases size(x)\n    match x:\n        case Array(items): return Array([plain(y) for y in items])\n        case Number(_): return Null\n        case _: return x\n\nfn nulls(xs: List[Value], i: int) -> int:\n    decreases len(xs) - i\n    if i < 0 or i >= len(xs):\n        return 0\n    return (nulls(xs, i + 1) + (1 if xs[i] is Null else 0)) % 9\n\nfn within(x: Value) -> int:\n    match plain(x):\n        case Array(items): return nulls(items, 0)\n        case _: return 0\n", "impl plain(x: Value) -> Value:\n    decreases size(x)\n    match x:\n        case Array(items): return Array(Items.of([plain(y) for y in items.list()]))\n        case Number(_): return Null\n        case _: return x.clone()\n\nimpl within(x: Value) -> int:\n    if x is Array:\n        return ofAll(x.items.list())\n    return 0\n\nfn ofAll(xs: List[Value]) -> int:\n    ensure result == nulls([plain(x) for x in xs], 0)\n    mut n = 0\n    mut i = len(xs)\n    while i > 0:\n        invariant 0 <= i <= len(xs) and n == nulls([plain(x) for x in xs], i)\n        decreases i\n        i -= 1\n        n = (n + (1 if plain(xs[i]) is Null else 0)) % 9\n    return n\n", false},
		"a promise by hand":          {"fn first(xs: List[Value]) -> Value:\n    ensure result is not Null or len([x for x in xs if x is not Null]) == 0\n", "impl first(xs: List[Value]) -> Value:\n    some = [x.clone() for x in xs if x is not Null]\n    if len(some) == 0:\n        return Null\n    return some[0].clone()\n", false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": meantSpec + c.spec, "a.sa": meantItems + c.code})
			for _, d := range r.Diagnostics {
				if !c.wrong || d.Code != "unproved" {
					t.Errorf("%s\n%s", d, d.Goal)
				}
			}
			if c.wrong && len(r.Diagnostics) == 0 {
				t.Error("accepted")
			}
		})
	}
}

const randomMeantSpec = `fn half(x: Value) -> Value:
    return Number(x.size // 2) if x is Number else x

fn twice(x: Value) -> Value:
    return Array([x, x])

fn kind(x: Value) -> int:
    match x:
        case Null: return 1
        case Number(size): return size % 1000
        case Text(_): return 3
        case Array(items): return len(items)

`

const randomMeant = `fn made(n: int, deep: int) -> Value:
    decreases deep if deep > 0 else 0
    if n % 4 == 0:
        return Null
    if n % 4 == 1:
        return Number(n)
    if n % 4 == 2 or deep == 0:
        return Text(f"{n}")
    mut xs: List[Value] = []
    for i in range(n % 5):
        xs.push(made(n + i, deep - 1))
    return Array(Items.of(xs))
fn some(n: int) -> List[Value]:
    mut xs: List[Value] = []
    for i in range(n % 7):
        xs.push(made(n + i, 2))
    return xs
fn worth(x: Value) -> int:
    decreases size(x)
    match x:
        case Null: return 1
        case Number(size): return size % 1000
        case Text(text): return len(text.bytes) + 3
        case Array(items): return sums(items.list()) + 5
fn sums(xs: List[Value]) -> int:
    decreases size(xs)
    mut n = len(xs)
    for x in xs:
        n = (n * 7 + worth(x)) % 1000003
    return n
impl half(x: Value) -> Value:
    if x is Number:
        return Number(x.size // 2)
    return x.clone()
impl twice(move x: Value) -> Value:
    return Array(Items.of([x.clone(), x]))
impl kind(x: Value) -> int:
    match x:
        case Null: return 1
        case Number(size): return size % 1000
        case Text(_): return 3
        case Array(items): return len(items.list())
fn more(move x: Value, n: int) -> Value:
    match move x:
        case Array(items):
            mut mine = items
            mine.add(Number(n))
            return Array(mine)
        case Null: return Null
        case Number(size): return Number(size)
        case Text(text): return Text(text)
`

// meantProgram makes lists from others in every way, so that owners of one Shared are in
// several of them, and some change what they have.
func meantProgram(r *rand.Rand) string {
	var p strings.Builder
	p.WriteString(meantItems + randomMeant + "impl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n    mut a = some(6)\n    mut b = some(11)\n    mut c = some(5)\n    one = made(3, 1)\n    out.push(worth(one))\n")
	one := func(of ...string) string { return of[r.Intn(len(of))] }
	list := func() string { return one("a", "b", "c") }
	pass := func() string {
		return one("", "", " if x is not Null", " if x is Array", " if kind(x) % 3 != 1", " if x is Number and x.size > 2", " if x == one", " if x != one")
	}
	lent := func(loops bool) string {
		if loops && r.Intn(3) == 0 {
			return "more(x.clone(), 7)"
		}
		return one("x.clone()", "half(x)", "twice(x.clone())", "Array(Items.of([x.clone()]))", "Array(Items.of([y.clone() for y in b if y is not Array]))", "Number(kind(x))")
	}
	own := func(loops bool) string {
		if loops && r.Intn(3) == 0 {
			return "more(x, 9)"
		}
		return one("x", "twice(x)", "Array(Items.of([x]))", "Array(Items.of([x, Null]))")
	}
	for i := range 4 + r.Intn(9) {
		to, from := list(), list()
		switch r.Intn(7) {
		case 0, 1:
			fmt.Fprintf(&p, "    %s = [%s for x in %s%s]\n", to, lent(false), from, pass())
		case 2:
			fmt.Fprintf(&p, "    %s = [%s for x in move %s%s]\n    %s = some(%d)\n", to, own(false), from, pass(), one("a", "b", "c", from), r.Intn(20))
			if to != from {
				fmt.Fprintf(&p, "    %s = some(%d)\n", from, r.Intn(20))
			}
		case 3:
			fmt.Fprintf(&p, "    mut d%d: List[Value] = []\n    for x in %s:\n        if len(d%d) < 12 and worth(x) >= 0:\n            d%d.push(%s)\n    %s = d%d\n", i, from, i, i, lent(true), to, i)
		case 4:
			fmt.Fprintf(&p, "    mut d%d: List[Value] = []\n    for at%d, x in move %s:\n        if at%d == %d and worth(x) >= 0:\n            %s\n        d%d.push(%s)\n    %s = some(%d)\n    %s = d%d\n", i, i, from, i, r.Intn(5), one("break", "continue", "d"+fmt.Sprint(i)+".clear()"), i, own(true), from, r.Intn(20), to, i)
		case 5:
			fmt.Fprintf(&p, "    rows%d = [[x.clone(), Null] for x in %s%s]\n    %s = [Array(Items.of(row)) for row in move rows%d]\n", i, from, pass(), to, i)
		case 6:
			fmt.Fprintf(&p, "    out.push(sums([%s for x in %s%s]))\n", lent(false), from, pass())
		}
		fmt.Fprintf(&p, "    if len(%s) > 20:\n        %s = some(3)\n", to, to)
	}
	p.WriteString("    out.push(sums(a))\n    out.push(sums(b))\n    out.push(sums(c))\n    return out\n")
	return p.String()
}

func TestRandomListsOfShares(t *testing.T) {
	t.Parallel()
	target := tested(t)
	count, first := 20, 0
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n / 5 // each is made twice, and runs until no allocation is left to fail
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	long := allowTooLong(t, 2*count)
	for seed := first; seed < first+count; seed++ {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			r := rand.New(rand.NewSource(int64(seed)))
			code := meantProgram(r)
			var without []string
			for _, pass := range ir.Passes {
				if r.Intn(4) == 0 {
					without = append(without, pass)
				}
			}
			exe := filepath.Join(t.TempDir(), "f")
			for _, starves := range []bool{false, true} {
				if wrong, ran := unlikeWith(t, exe, meantSpec+randomMeantSpec+randomSpec, code, nil, starves, native.Options{CheckMemory: true, Target: target, Starve: starves, Without: without, Spills: spilled(int64(seed))}); !long.is(wrong, ran) && (wrong != "" || !ran) {
					t.Errorf("seed %d: %s\n%s", seed, wrong, code)
				}
			}
		})
	}
}
