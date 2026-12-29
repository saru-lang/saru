package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

const (
	deskSpec = `type Item(name: string, tags: List[string]) implements Clone

type Desk(items: List[Item], names: Map[string, int], seen: Set[string]):
    fn new() -> Desk:
        return Desk([], Map.new(), Set.new())

    fn count(self) -> int:
        ensure result == len(self.items)

fn picked(items: List[Item], wanted: int) -> Option[Item]:
    if 0 <= wanted < len(items):
        return Some(items[wanted])
    return None

fn renamed(item: Item, name: string) -> Item:
    return Item(name, item.tags)

fn twice(item: Item) -> List[Item]:
    both = [item, item]
    return both

law startsEmpty():
    ensure Desk.new().count() == 0 and Desk.new().names == Map.new() and Desk.new().seen == Set.new()

type Small(n: int):
    fn some(self) -> int:
        ensure 0 <= result

law givesSome(s: Small):
    require 0 <= s.n < 10
    ensure s.some() == s.some() and s.some() >= 0

law countsAll(desk: Desk):
    ensure desk.count() == len(desk.items)
`
	deskCode = `use std::os

impl Desk:
    impl new() -> Desk:
        return Desk([], Map.new(), Set.new())

    impl count(self) -> int:
        return len(self.items)

impl Small:
    impl some(self) -> int:
        return 7

proof givesSome(s: Small):
    pass

proof startsEmpty():
    pass

proof countsAll(desk: Desk):
    pass

fn main(args: List[bytes]) -> int:
    items = [Item("a", ["x"]), Item("b", [])]
    match picked(items, 1):
        case Some(item):
            named = renamed(item, "c")
            both = twice(items[0])
            text = f"{named.name} {item.name} {items[1].name} {len(both)}\n"
            _ = os.stdout().write(text.bytes)
        case None: return 1
    return Desk.new().count()
`
)

// The body of a function of a spec runs as it is there, and copies what it gives twice. A method
// whose ensure lines say what it gives, new without self, and an empty Map stand in promises.
func TestASpecRunsAndIsSpokenOf(t *testing.T) {
	t.Parallel()
	if out, code := began(t, write(t, map[string]string{"spec.sa": deskSpec, "main.sa": deskCode})); out != "c b b 2\n" || code != 0 {
		t.Errorf("ended with %d and printed %q", code, out)
	}
}

// A method is spoken of as one that has shown what it promises, and as nothing more.
func TestWhatAMethodDoesNotPromise(t *testing.T) {
	t.Parallel()
	const spec = "type Small(n: int):\n    invariant 0 <= self.n < 10\n\n    fn pick(self) -> int:\n        ENSURE\n\nlaw picks(s: Small):\n    require 0 <= s.n < 10\n    ensure CLAIM\n"
	const code = "USEimpl Small:\n    impl pick(self) -> int:\n        BODY\n\nproof picks(s: Small):\n    pass\n"
	for name, c := range map[string]struct{ ensure, claim, use, body, says string }{
		"more than it says":      {"ensure result >= 0", "s.pick() >= 1", "", "return 4", "a check of spec picks"},
		"what cannot be":         {"ensure result > 5 and result < 3", "s.pick() > 5", "", "return 4", "Small.pick"},
		"another one each time":  {"ensure result >= 0", "s.pick() == s.pick()", "use std::time\n\n", "return max(time.now().toUnix(time.second), 0)", "each time"},
		"other than it computes": {"return self.n + 1", "s.pick() == s.n + 1", "", "return self.n", "Small.pick"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			spec := strings.NewReplacer("ENSURE", c.ensure, "CLAIM", c.claim).Replace(spec)
			code := strings.NewReplacer("USE", c.use, "BODY", c.body).Replace(code)
			r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
			if r.OK || !strings.Contains(fmt.Sprint(r.Diagnostics), c.says) {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}

// An impl without self has to give what the body in the spec gives.
func TestImplOfAFunctionOfATypeWithABody(t *testing.T) {
	t.Parallel()
	const spec = "type Two(a: List[int], b: List[int]):\n    fn new(first: List[int]) -> Two:\n        return Two(first, [1])\n"
	const code = "impl Two:\n    both: List[int]\n    at: int\n\n    represents Two(self.both[:self.at], self.both[self.at:])\n    invariant 0 <= self.at <= len(self.both)\n\n    impl new(first: List[int]) -> Two:\n        mut both = first.clone()\n        both.push(1)\n        return Two(both, AT)\n"
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": strings.Replace(code, "AT", "len(first)", 1)}); !r.OK {
		t.Error(r.Diagnostics)
	}
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": strings.Replace(code, "AT", "0", 1)}); r.OK || r.Diagnostics[0].Counterexample == "" {
		t.Error("one that gives something else:", r.Diagnostics)
	}
}

// One look at a package says all that is to be seen, and each message what to write.
func TestTheFirstCheckSaysItAll(t *testing.T) {
	t.Parallel()
	files := map[string]string{
		"spec.sa": `type Item(name: string, tags: List[string])

fn first(names: List[string]) -> Result[Item, int]:
    ensure result is Err or result.value.name in names

fn half(n: int) -> int:
    ensure 0 <= result <= 100
    return n // 2

fn squares(n: int) -> int:
    require n > 1
    ensure result % 4 == 0 or result % 4 == 1
    return n * n

fn withOld(old: int) -> int:
    return old
`,
		"a.sa": `impl first(names: List[string]) -> Result[Item, int]:
    if len(names) == 0:
        return Err(1)
    return Ok(Item(names[0].clone(), []))

fn owned(names: List[string]) -> Item:
    r = first(names)
    if r is Err:
        return Item("", [])
    return r.value

fn tags(move item: Item) -> List[string]:
    some = Some(item)
    if some is Some:
        return some.value.tags
    return []

fn idle(n: int) -> int:
    lost = n + 1
    other = n + 2
    k = missing
    return "a"
`}
	said := ""
	for _, d := range check(t, files).Diagnostics {
		said += fmt.Sprintf("%v\n%s\n%s\n", d, d.Note, d.Counterexample)
	}
	for _, want := range []string{
		"match move r: gives it away in case Ok(value), and r.value.clone() copies it",
		"match move some: gives it away in case Some(value), and some.value.tags.clone() copies it",
		"nothing reads lost", "nothing reads other", "nothing reads k", "missing is not declared", "expected int, found string",
		"it belongs to the language, as these do: all and any",
		"half(-1) is -1, but",
		"law squaresHolds(n: int) for squares:\n        require n > 1\n        ensure squares(n) % 4 == 0 or squares(n) % 4 == 1\n",
		"proof squaresHolds(n: int):",
	} {
		if !strings.Contains(said, want) {
			t.Errorf("nothing says %q:\n%s", want, said)
		}
	}
}

// A goal is written as a program writes it, also where the compiler has a function of its own for it.
func TestGoalsAreWrittenAsPrograms(t *testing.T) {
	t.Parallel()
	const spec = `type Item(name: string, count: int):
    fn isBig(self) -> bool:
        return self.count > 5

`
	for claim, goal := range map[string]string{
		"len([x.name for x in items[:n] if x.count > 3]) == 2":              "len([x.name for x in items[:n if n <= len(items) else len(items)] if 3 < x.count]) == 2",
		"sum(x.count for x in items) == n":                                  "sum(x.count for x in items) == n",
		"sum(x.count - n for x in items if x.isBig()) == 0":                 "sum(x.count - n for x in items if x.isBig()) == 0",
		"[items[i].count + i for i in range(n)] == []":                      "[items[i].count + i for i in range(n)] == []",
		"sum(sum(y.count for y in items) for x in items) == 0":              "sum(sum(x.count for x in items) for i in range(len(items))) == 0",
		"len([i for i in range(n, len(items)) if items[i].count > n]) == 0": "len([i for i in range(n, len(items)) if n < items[i].count]) == 0",
	} {
		t.Run(claim, func(t *testing.T) {
			t.Parallel()
			ds := check(t, map[string]string{"a.sa": spec + "lemma f(items: List[Item], n: int):\n    require 0 <= n <= len(items)\n    ensure " + claim + "\n    pass\n"}).Diagnostics
			if len(ds) != 1 || ds[0].Goal != goal {
				t.Errorf("%v: %q", ds, ds[0].Goal)
			}
		})
	}
}

// To ask the caller for what a function says of its own answer is no repair.
func TestNoRequireSaysTheClaimAgain(t *testing.T) {
	t.Parallel()
	for _, code := range []string{
		"fn squares(n: int) -> int:\n    require 1 < n < 1000\n    ensure result % 4 != 2 and result % 4 != 3\n    return n * n\n",
		"fn total(xs: List[int]) -> int:\n    return sum(x for x in xs)\n\nlemma f(xs: List[int]):\n    ensure total(xs) >= len(xs)\n    pass\n",
		"fn total(xs: List[int]) -> int:\n    return sum(x for x in xs)\n\nfn f(xs: List[int]) -> int:\n    proof:\n        assert total(xs) >= len(xs)\n    return 1\n",
	} {
		r := check(t, map[string]string{"a.sa": code})
		if r.OK {
			t.Fatal("it passes")
		}
		for _, d := range r.Diagnostics {
			for _, e := range d.Edits {
				if strings.Contains(e.Text, "require") {
					t.Errorf("proposes %q", e.Text)
				}
			}
		}
	}
}

// A row of a table with many numbers in it is a function of its own to proofs.
func TestRowsOfWrittenNumbers(t *testing.T) {
	t.Parallel()
	const spec = `type Row(name: string, a: int, b: int, c: int, d: int, e: int, f: int)

fn cells(rows: List[Row]) -> List[List[string]]:
    return [cellsOf(r) for r in rows]

fn cellsOf(r: Row) -> List[string]:
    return [r.name, f"{r.a}", f"{r.b}", f"{r.c} ms", f"{r.d} ms", f"{r.e} ms", f"{r.f} ms"]

fn inOne(rows: List[Row]) -> List[List[string]]:
    return [[r.name, f"{r.a}", f"{r.b}", f"{r.c} ms", f"{r.d} ms", f"{r.e} ms", f"{r.f} ms"] for r in rows]

law same(rows: List[Row]):
    ensure inOne(rows) == cells(rows)
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": "proof same(rows: List[Row]):\n    pass\n"}); !r.OK {
		t.Error(r.Diagnostics)
	}
}

// What only proofs speak of needs no impl, also while another mistake keeps the package from being read.
func TestNothingToWriteForProofs(t *testing.T) {
	t.Parallel()
	const spec = `type Item(n: int)

fn joined(xs: List[Item]) -> List[Item]:
    decreases len(xs)
    return [] if len(xs) == 0 else [xs[0]] + joined(xs[1:])

fn shown(item: Item) -> string:
    return "joined (not) shown" if item.n > 1 else "a"

fn wrong(n: int) -> int:
    return nowhere(n)

law same(xs: List[Item]):
    ensure len(joined(xs)) == len(xs)
`
	const code = "proof same(xs: List[Item]):\n    decreases len(xs)\n    if len(xs) > 0:\n        same(xs[1:])\n        assert joined(xs) == [xs[0]] + joined(xs[1:])\n"
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": code}); r.OK || len(r.ToWrite) > 0 {
		t.Errorf("%v %v", r.ToWrite, r.Diagnostics)
	}
}

// What a ghost parameter gets says which type a function is for, as what code has does.
func TestTypesOfGhostArguments(t *testing.T) {
	t.Parallel()
	const spec = "use std::io\nuse std::io::buffered\n\nfn tell[R: io.Reader](mut from: buffered.Reader[R]) -> int:\n    ensure result == 3\n"
	const code = `use std::io
use std::io::buffered

impl tell[R: io.Reader](mut from: buffered.Reader[R]) -> int:
    _ = noted(old(from))
    _ = noted(from)
    return 3

fn noted[R: io.Reader](ghost start: buffered.Reader[R]) -> int:
    return again(start)

fn again[R: io.Reader](ghost start: buffered.Reader[R]) -> int:
    return 3
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": code}); !r.OK {
		t.Error(r.Diagnostics)
	}
}
