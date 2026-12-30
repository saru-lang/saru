package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// runsAlike runs a function of a package with the number 7, optimized and as it is
// written, and expects the same of both.
func runsAlike(t *testing.T, spec, code, want string) {
	t.Helper()
	r, f, err := proved(write(t, map[string]string{"spec.sa": spec, "a.sa": code}), "run")
	if err != nil {
		t.Fatal(err)
	}
	if !r.OK {
		t.Fatalf("%v", r.Diagnostics)
	}
	// What is proved does not depend on the passes, and TestProgramsFromOneLoad shows that one
	// program leaves nothing behind for the next.
	for _, without := range [][]string{nil, ir.Passes} {
		exe := filepath.Join(t.TempDir(), "run")
		made, err := executable(r.program, f, native.Options{Target: tested(t), Without: without, CheckMemory: true})
		if err != nil {
			t.Fatal(err)
		}
		if err := writeProgram(exe, made); err != nil {
			t.Fatal(err)
		}
		got, err := output(t, exe, "7")
		if err != nil || strings.TrimSpace(got) != strings.TrimSpace(want) {
			t.Errorf("without %v: %v\n%s\nnot\n%s", without, err, got, want)
		}
	}
}

type refusal struct{ says, code string }

func refusals(t *testing.T, list []refusal) {
	for _, c := range list {
		t.Run(c.says, func(t *testing.T) {
			if d := check(t, map[string]string{"a.sa": c.code}).Diagnostics; len(d) == 0 || !strings.Contains(d[0].Error(), c.says) {
				t.Errorf("%v", d)
			}
		})
	}
}

// The counter of a loop whose value nothing reads has no name in the program text, and neither has
// what goes over the elements of a list in it. Each is a variable of its own.
func TestCountersWithoutANameAreApart(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `fn grid(width: int, height: int) -> List[List[int]]:
    require 0 <= width <= 100 and 0 <= height <= 100
    mut rows: List[List[int]] = []
    for _ in range(1):
        rows.push([])
    for _ in range(1):
        rows.push([])
    for _ in range(height):
        rows.push([0 for _ in range(width)])
    return rows

fn passed(xs: List[int], times: int) -> int:
    require 0 <= times <= 100
    _ = len(xs)
    _ = xs
    mut found = 0
    for _ in range(times):
        if all(len(xs) > 1 for _ in range(9)):
            found = min(found + 1, 1000)
    return found

fn neverMade(times: int) -> int:
    require 0 <= times <= 100
    none: List[int] = []
    mut made: List[int] = []
    mut found = 0
    for _ in range(2):
        found = 0
    for _ in range(times):
        for _ in none:
            made = [7 for _ in range(3) if len(none) % 2 == 0]
        found = min(found + 1, 1000)
    return found + len(made)

impl run(n: int) -> bytes:
    return f"{len(grid(8, 5))} {len(grid(2, 6))} {passed([1, 2], 12)} {neverMade(5)}"
`, "7 8 12 5")
}

func TestLoopsOverLists(t *testing.T) {
	t.Parallel()
	const spec = `type Item(name: bytes, n: int)
fn count(xs: List[int], x: int) -> int:
    return sum(1 for y in xs if y == x)
fn run(n: int) -> bytes:
    ensure true
fn label(id: int, name: bytes) -> bytes:
    require -1000 < id < 1000
    return f"order {id} of {name}: {{{id * 2}}}\n"
fn small(xs: List[int]) -> bool:
    return all(x < 10 for x in xs)
fn doubled(xs: List[int]) -> List[int]:
    require all(0 <= x < 1000 for x in xs)
    return [x * 2 for x in xs if x != 3]
law labels():
    ensure label(-12, "ab") == "order -12 of ab: {-24}\n"
`
	const code = `proof labels():
    pass
impl count(xs: List[int], x: int) -> int:
    mut n = 0
    for i, y in xs:
        invariant n == count(xs[:i], x) and 0 <= n <= i
        if y == x:
            n += 1
    return n
impl label(id: int, name: bytes) -> bytes:
    return f"order {id} of {name}: {{{id * 2}}}\n"
fn names(items: List[Item]) -> List[bytes]:
    ensure result == [x.name for x in items if x.n > 1]
    return [x.name.clone() for x in items if x.n > 1]
fn has(xs: List[bytes], s: bytes) -> bool:
    ensure result == (s in xs)
    return s in xs
fn below(xs: List[int], n: int) -> bool:
    require 0 <= n <= len(xs)
    ensure result == all(xs[i] < 0 for i in range(n))
    return all(xs[i] < 0 for i in range(n))
impl run(n: int) -> bytes:
    xs = [3, 1, 4, 1, 5, -9]
    items = [Item("a".clone(), 1), Item("bc".clone(), 2), Item("def".clone(), 3)]
    mut out: bytes = f"{count(xs, 1)} {len(xs)} {xs[5] // 2}\n"
    for x in xs:
        if x == 4:
            continue
        out.append(f"{x},")
    for i, item in items:
        out.append(f" {i}={item.name}:{item.n}")
    for s in names(items):
        if s in ["def", "x"]:
            out.append(s)
        out.push('.')
    ab: List[bytes] = ["a".clone(), "b".clone()]
    if has(ab, "b") and not has(ab, "c") and 4 in xs and not 7 in xs:
        out.append("yes")
    low = [-1, -2, 3]
    if small(xs) and n > 3 and below(low, 2) and not below(low, 3):
        out.append("!\n")
    ends: bytes = "xyz"
    for c in ends:
        out.push(c)
    for y in doubled([1, 2, 3, 4]):
        out.append(f"<{y}>")
    for _ in xs:
        out.push('_')
    return out
`
	runsAlike(t, spec, code, `2 6 -5
3,1,1,5,-9, 0=a:1 1=bc:2 2=def:3.def.yes!
xyz<2><4><8>______
`)
	refusals(t, []refusal{
		{`a.sa:3:14: ended-view: this loop goes over a list that was changed at line 4; go over the indexes with range(len(...)) to change it meanwhile`, `fn f(move xs: List[int]):
    mut ys = xs
    for y in ys:
        ys.push(y)
`},
		{`a.sa:3:9: immutable: x has a value already, and it is not declared mut`, `fn f(xs: List[int]):
    for x in xs:
        x = 3
`},
		{`a.sa:6:13: moved: this is a view, so it cannot be moved; write p.clone() to copy the value`, `type P(name: bytes)
fn eat(move p: P):
    pass
fn f(xs: List[P]):
    for p in xs:
        eat(p)
`},
		{`a.sa:2:14: type: for goes over range(...), a list, a Map, a Set, a Deque, a string or what a Receiver gives, and this is int`, `fn f(n: int):
    for x in n:
        _ = x
`},
		{`a.sa:2:27: syntax: expected "in", found ":"`, `fn f() -> bool:
    return all(x > 0 for x: int)
`},
		{`a.sa:2:18: unproved: cannot prove that the index is in range`, `fn f(xs: List[int], n: int) -> bool:
    return all(xs[i] > 0 for i in range(n))
`},
		{`a.sa:3:5: unproved: cannot prove that a promise of f (a.sa:2:19)`, `fn f(xs: List[int]) -> bool:
    ensure result == all(x > 0 for x in xs)
    return all(x >= 0 for x in xs)
`},
		{`a.sa:3:5: unproved: cannot prove that a promise of f (a.sa:2:19)`, `fn f(xs: List[int]) -> List[int]:
    ensure result == [x for x in xs if x > 1]
    return [x for x in xs if x >= 1]
`},
		{`a.sa:2:5: syntax: this loop ends with the list or the channel, so it takes no decreases line`, `fn f(xs: List[int]):
    for x in xs:
        decreases x
        pass
`},
	})
}

func TestTextsWithValues(t *testing.T) {
	t.Parallel()
	refusals(t, []refusal{
		{`a.sa:2:15: type: an f64 can be written in several ways; choose one, as in {x.formatFixed(2)}`, `fn f(x: f64) -> bytes:
    return f"{x}"
`},
		{`a.sa:2:15: type: a text takes numbers, texts and what implements Written, and this is Option[int]`, `fn f(x: Option[int]) -> bytes:
    return f"{x}"
`},
		{`a.sa:2:15: syntax: there is no value between the brackets; write {{ for a bracket`, `fn f() -> bytes:
    return f"{}"
`},
		{`a.sa:2:12: syntax: the literal is not closed`, `fn f(x: int) -> bytes:
    return f"{x"
`},
		{`a.sa:2:14: syntax: write }} for a bracket that ends no value`, `fn f() -> bytes:
    return f"}"
`},
		{`a.sa:2:15: unknown-name: x is not declared`, `fn f() -> bytes:
    return f"{x}"
`},
		{`a.sa:3:5: unproved: cannot prove that a promise of f (a.sa:2:19)`, `fn f(x: int) -> bytes:
    ensure result == f"a{x}"
    return f"b{x}"
`},
	})
}

// What a type says by strconv.Written stands in a text, in promises as in code.
func TestTextsWithValuesOfOtherTypes(t *testing.T) {
	t.Parallel()
	runsAlike(t, `use std::time

type Money(cents: int) implements Written:
    fn text(self) -> string:
        return f"{self.cents // 100}.{self.cents % 100 // 10}{self.cents % 10}"

fn line(d: time.Duration, t: time.Time, late: bool, m: Money) -> bytes:
    return f"took {d} at {t}, {late}: {m}"

fn run(n: int) -> bytes:
    ensure true

law saysWhatTheTypeSays(d: time.Duration, late: bool):
    ensure f"{d}{late}" == d.text() + ("true" if late else "false")
`, `use std::time

impl Money:
    impl text(self) -> string:
        return f"{self.cents // 100}.{self.cents % 100 // 10}{self.cents % 10}"

impl line(d: time.Duration, t: time.Time, late: bool, m: Money) -> bytes:
    return f"took {d} at {t}, {late}: {m}"

proof saysWhatTheTypeSays(d: time.Duration, late: bool):
    pass

fn marked[T: Written](x: T) -> bytes:
    return f"<{x}>"

impl run(n: int) -> bytes:
    mut out = line(90 * time.second, time.epoch, n > 5, Money(1234))
    prices = [Money(5), Money(n)]
    for p in prices:
        out.append(f" {p}")
    out.append(marked(n > 9))
    out.append(marked(time.millisecond))
    return out
`, "took 1m30s at 1970-01-01T00:00:00Z, true: 12.34 0.05 0.07<false><1ms>")
}

// [spec: proving/texts-in-steps]
func TestTextsPutTogetherInSteps(t *testing.T) {
	t.Parallel()
	const spec = `fn line(d: int, t: int) -> bytes:
    return f"took {d} at {t}, {d}: {t}"
`
	const code = `impl line(d: int, t: int) -> bytes:
    mut out: bytes = f"took {d}"
    out.append(f" at {t}, {d}: ")
    out.append(f"{t}")
    return out
`
	t.Run("the same text", func(t *testing.T) {
		settles(t, map[string]string{"spec.sa": spec, "a.sa": code}, "", "")
	})
	t.Run("numbers in another order", func(t *testing.T) {
		settles(t, map[string]string{"spec.sa": spec, "a.sa": strings.Replace(code, `f"{t}"`, `f"{d}"`, 1)}, "unproved", "the result equals spec line")
	})
}

// [spec: proving/tells-apart-what-reads-alike]
func TestGoalsTellTypesApart(t *testing.T) {
	t.Parallel()
	ds := check(t, map[string]string{"a.sa": `fn kept[T](x: T) -> int:
    ensure true
    return hash(x) & 1

fn f() -> int:
    xs: List[int] = [104, 105]
    hi: bytes = "hi"
    assert kept(xs) == kept(hi)
    return 0
`}).Diagnostics
	if want := "kept[List[int]]([104, 105]) == kept[bytes]([104, 105])"; len(ds) != 1 || ds[0].Goal != want {
		t.Errorf("got %v, want one with the goal %s", ds, want)
	}
}

func TestPatterns(t *testing.T) {
	t.Parallel()
	const spec = `type Shape = Dot | Line(size: int) | Pair(a: Option[int], b: Result[bytes, int])

fn word(n: int) -> bytes:
    return match n:
        case 0: "zero"
        case 1 | 2: "few"
        case k if k < 0: "less"
        case _: "many"

fn weigh(s: Shape) -> int:
    match s:
        case Line(0 | 1): return 1
        case Line(n) if n > 100: return 100
        case Pair(Some(x), _) | Pair(_, Err(x)):
            return 0 if x < 0 else 1 if x > 9 else x
        case _: return 9

law weighs(s: Shape):
    ensure 0 <= weigh(s) <= 100

fn run(n: int) -> bytes:
    ensure true
`
	const code = `impl word(n: int) -> bytes:
    return match n:
        case 0: "zero".clone()
        case 1 | 2: "few".clone()
        case k if k < 0: "less".clone()
        case _: "many".clone()

proof weighs(s: Shape):
    match s:
        case Pair(Some(x), _) | Pair(_, Err(x)) if x > 3:
            assert x > 2
        case other:
            y = match other:
                case Dot: 1
                case _: 2
            assert y > 0

impl run(n: int) -> bytes:
    mut out: bytes = f"{described(Dot)} {described(Line(1))} {described(Line(500))} {described(Line(50))}\n"
    out.append(
        f"{described(Pair(None, Ok("yes".clone())))} {described(Pair(Some(4), Err(4)))} {described(Pair(None, Err(6)))} {described(Pair(None, Ok("no".clone())))}\n"
    )
    out.append(f"{weight(Line(-7))} {weight(Line(n))}\n")
    for i in range(-1, 5):
        out.append(f"{word(i)} ")
    out.append(grab(Pair(Some(3), Ok("three".clone()))))
    out.append(grab(Pair(Some(4), Ok("ab".clone()))))
    out.append(grab(Pair(None, Ok("abc".clone()))))
    out.append(grab(Pair(None, Err(5))))
    out.append(grab(Pair(None, Err(6))))
    out.append(grab(Pair(Some(4), Ok("abc".clone()))))
    for i in [0, 1, 3, 4, 9]:
        match both(i):
            case Ok(41): out.append(" 41!")
            case Ok(k): out.append(f" {k}")
            case Err(e): out.append(f" bad {e}")
    out.append(
        f"\n{flag(true, Some(true))}{flag(false, Some(true))}{flag(true, Some(false))}{flag(true, None)}\n"
    )
    return out

fn grab(move p: Shape) -> bytes:
    match move p:
        case Pair(Some(3), Ok(text)): return text
        case Pair(_, Ok(text)) if len(text) == 2: return text
        case Pair(None, other): return show(other)
        case _: return "none".clone()

fn show(move r: Result[bytes, int]) -> bytes:
    match move r:
        case Err(5): return "five".clone()
        case other: return back(other)

fn back(move r: Result[bytes, int]) -> bytes:
    match move r:
        case Ok(t): return t
        case Err(_): return "err".clone()

fn both(n: int) -> Result[int, int]:
    text: bytes = match n:
        case 9: "nine".clone()
        case _: try pick(n)
    size = match text:
        case "zero": 40
        case "few" | "less": 41
        case t: len(t)
    return Ok(size)

fn pick(n: int) -> Result[bytes, int]:
    if n > 3:
        return Err(n)
    return Ok(word(n))

fn weight(s: Shape) -> int:
    ensure result == weigh(s)
    match s:
        case Line(0 | 1): return 1
        case Line(n) if n > 100: return 100
        case Pair(Some(x), _) | Pair(_, Err(x)):
            return 0 if x < 0 else 1 if x > 9 else x
        case _: return 9

fn described(s: Shape) -> int:
    match s:
        case Dot: return 0
        case Line(0 | 1): return 1
        case Line(n) if n > 100: return 100
        case Line(n): return n
        case Pair(None, Ok("yes")): return 7
        case Pair(Some(x), Err(y)) if x == y:
            return 8
        case Pair(Some(x), _) | Pair(_, Err(x)): return x
        case _: return 9

fn flag(a: bool, b: Option[bool]) -> int:
    match b:
        case Some(true) if a: return 1
        case Some(false): return 2
        case Some(true): return 3
        case None: return 4
`
	runsAlike(t, spec, code, `0 1 100 50
7 8 6 9
9 9
less zero few few many many threeababcfiveerrnone 40 41! 4 bad 4 4
1324

`)
	refusals(t, []refusal{
		{`a.sa:4:21: unproved: cannot prove that a promise of f (a.sa:2:19)`, `fn f(n: int) -> int:
    ensure result == (1 if n == 0 else 2)
    match n:
        case 0 | 1: return 1
        case _: return 2
`},
		{`a.sa:7:21: moved: the parts of o have moved here, so this condition cannot look at it; match without move`, `type P = A(t: bytes) | B
fn eat(move p: P):
    pass
fn f(move p: P):
    match move p:
        case A("x"): pass
        case o if o is B: eat(o)
        case _: pass
`},
		{`a.sa:3:25: try: try returns from the function at hand, so it stands in the steps of one, where it runs once. It has no meaning in require, ensure, invariant, assert, a proof or a nameless function, and not where it may be skipped or repeated: on the right of and or or, in one side of an if within a statement, or in the condition of a loop. Give the value a name on a line of its own`, `fn f(n: Option[int]) -> Option[int]:
    match n:
        case Some(x) if try n: return None
        case _: return None
`},
		{`a.sa:3:17: syntax: if has a block of its own, so it starts on a line of its own`, `fn f(n: int):
    match n:
        case 1: if n > 0:
            pass
        case _: pass
`},
		{`a.sa:6:27: moved: t is borrowed, so it cannot be moved; write t.clone()`, `fn eat(move p: bytes):
    pass
fn f(p: Option[bytes]):
    match p:
        case Some("a"): pass
        case Some(t): eat(t)
        case None: pass
`},
		{`a.sa:5:13: syntax: each case of this match gives one value`, `fn f(n: int) -> int:
    x = match n:
        case 1:
            2
            3
        case _: 4
    return x
`},
		{`a.sa:2:5: missing-case: the cases do not cover every value; end with case _ for the rest`, `fn f(n: int) -> int:
    match n:
        case 0: return 1
`},
		{`a.sa:4:14: duplicate: limit is a constant, and a name in a pattern is a new one; write case x if x == limit`, `const limit = 4
fn f(n: int) -> int:
    match n:
        case limit: return 1
`},
		{`a.sa:4:14: duplicate: nothing is left for this case`, `fn f(n: int) -> int:
    match n:
        case k: return k
        case 0: return 1
`},
		{`a.sa:2:5: missing-case: the match does not cover Some(_)`, `fn f(n: int) -> int:
    match Some(n):
        case Some(0): return 1
        case None: return 2
`},
		{`a.sa:2:5: missing-case: the match does not cover Some(Some(_))`, `fn f(n: int) -> int:
    match Some(Some(n)):
        case Some(None): return 1
        case None: return 2
`},
		{`a.sa:3:22: syntax: each side of | gives the same names, and here they are (x) and ()`, `fn f(n: int) -> int:
    match Some(n):
        case Some(x) | None: return 1
`},
		{`a.sa:3:19: type: "a" is no value of int`, `fn f(n: int) -> int:
    match Some(n):
        case Some("a"): return 1
        case _: return 2
`},
		{`a.sa:3:25: type: expected bool, found int`, `fn f(n: int) -> int:
    match Some(n):
        case Some(x) if x: return 1
        case _: return 2
`},
		{`a.sa:4:17: type: expected int, found string`, `fn f(n: int) -> int:
    x = match n:
        case 0: 1
        case _: "a"
    return x
`},
		{`a.sa:3:14: syntax: a pattern holds names, whole numbers and texts; compare other values behind an if`, `fn f(n: int) -> int:
    match n:
        case 1.5: return 1
        case _: return 2
`},
		{`a.sa:3:14: duplicate: nothing is left for this case`, `fn f(n: int) -> int:
    match n:
        case 1 | 1: return 1
        case _: return 2
`},
		{`a.sa:2:15: syntax: what follows a colon starts on a line of its own`, `fn f(n: int) -> int:
    if n > 1: return 2
    return 1
`},
	})
}
