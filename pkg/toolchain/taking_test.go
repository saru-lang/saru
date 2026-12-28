package toolchain

import (
	"strings"
	"testing"
)

const takingSpec = `type V = Null | Array(items: List[V]) | Text(text: string) implements Clone

type Box(amounts: Map[int, V])

fn step(values: List[V], n: int, change: fn(V) -> List[V]) -> List[V]:
    decreases n
    return [] if n <= 0 or n > len(values) else step(values, n - 1, change) + change(values[n - 1])

fn boxed(box: Box, change: fn(Box) -> Box) -> Box:
    return change(box)

fn grown(box: Box) -> Box:
    return Box(box.amounts.put(1, Null))

fn itemsOf(given: V) -> List[V]:
    match given:
        case Array(items): return items
        case _: return []

fn one(given: V) -> List[V]:
    return [given]

fn below(values: List[V]) -> List[V]:
    return step(values, len(values), itemsOf)

fn copied(values: List[V]) -> List[V]:
    return step(values, len(values), one)

fn passed(values: List[V], change: fn(V) -> List[V]) -> List[V]:
    return step(values, len(values), change)

fn through(values: List[V]) -> List[V]:
    return passed(passed(values, itemsOf), one)

fn mapped[T, U](values: List[T], n: int, change: fn(T) -> U) -> List[U]:
    decreases n
    return [] if n <= 0 or n > len(values) else mapped(values, n - 1, change) + [change(values[n - 1])]

fn parts(values: List[V]) -> List[List[V]]:
    return mapped(values, len(values), fn(value) = itemsOf(value))

fn larger(boxes: List[Box]) -> List[Box]:
    return mapped(boxes, len(boxes), fn(box) = grown(grown(box)))

fn counted(numbers: List[int], by: int) -> List[bool]:
    return mapped(numbers, len(numbers), fn(number) = number > by)

fn joined(left: V, right: V, by: fn(V, V) -> List[V]) -> List[V]:
    return by(left, right)

fn second(left: V, right: V) -> List[V]:
    return joined(left, right, fn(_, last) = itemsOf(last))

law nothingFromNothing[T](change: fn(T) -> T):
    ensure mapped([], 0, change) == []
`

const takingCode = `impl step(move values: List[V], n: int, change: fn(move V) -> List[V]) -> List[V]:
    decreases n
    if n <= 0 or n > len(values):
        return []
    mut rest = values
    rest.truncate(n)
    last = rest.pop()
    proof:
        prefix(values, n - 1, n - 1, change)
    mut out = step(rest, n - 1, change)
    out.append(change(last))
    return out
lemma prefix(values: List[V], m: int, n: int, change: fn(V) -> List[V]):
    require n <= m <= len(values)
    ensure step(values[:m], n, change) == step(values, n, change)
    decreases n
    if n > 0:
        prefix(values, m, n - 1, change)
impl boxed(move box: Box, change: fn(move Box) -> Box) -> Box:
    return change(box)
impl grown(move box: Box) -> Box:
    mut own = box.amounts
    own.put(1, Null)
    return Box(own)
impl itemsOf(move given: V) -> List[V]:
    match move given:
        case Array(items): return items
        case _: return []
impl one(given: V) -> List[V]:
    return [given.clone()]

impl below(move values: List[V]) -> List[V]:
    n = len(values)
    return step(values, n, itemsOf)
impl copied(move values: List[V]) -> List[V]:
    n = len(values)
    return step(values, n, one)
impl passed(move values: List[V], change: fn(move V) -> List[V]) -> List[V]:
    n = len(values)
    return step(values, n, change)
impl through(move values: List[V]) -> List[V]:
    inner = passed(values, itemsOf)
    return passed(inner, one)
impl mapped[T, U](move values: List[T], n: int, change: fn(move T) -> U) -> List[U]:
    decreases n
    if n <= 0 or n > len(values):
        return []
    mut rest = values
    rest.truncate(n)
    last = rest.pop()
    proof:
        same(values, n - 1, n - 1, change)
    mut out = mapped(rest, n - 1, change)
    out.push(change(last))
    return out
lemma same[T, U](values: List[T], m: int, n: int, change: fn(T) -> U):
    require n <= m <= len(values)
    ensure mapped(values[:m], n, change) == mapped(values, n, change)
    decreases n
    if n > 0:
        same(values, m, n - 1, change)
impl parts(move values: List[V]) -> List[List[V]]:
    n = len(values)
    return mapped(values, n, fn(value) = itemsOf(value))
impl larger(move boxes: List[Box]) -> List[Box]:
    n = len(boxes)
    return mapped(boxes, n, fn(box) = grown(grown(box)))
impl counted(move numbers: List[int], by: int) -> List[bool]:
    n = len(numbers)
    return mapped(numbers, n, fn(number) = number > by)
impl joined(move left: V, move right: V, by: fn(move V, move V) -> List[V]) -> List[V]:
    return by(left, right)
impl second(move left: V, move right: V) -> List[V]:
    return joined(left, right, fn(_, last) = itemsOf(last))
proof nothingFromNothing[T](change: fn(T) -> T):
    pass
`

// A parameter that is a function can own what it is given. The promise says nothing of that,
// so it is the same function to a proof.
func TestFunctionsThatTake(t *testing.T) {
	t.Parallel()
	for name, c := range map[string][2]string{
		"right":                    {"", ""},
		"the wrong element":        {"    last = rest.pop()\n    proof:\n        prefix", "    last = rest[0].clone()\n    _ = rest.pop()\n    proof:\n        prefix"},
		"not called":               {"    return change(box)\n", "    return box\n"},
		"called with another":      {"    return by(left, right)\n", "    return by(right, left)\n"},
		"another function by name": {"    return step(values, n, itemsOf)\n", "    return step(values, n, one)\n"},
		"another nameless one":     {"fn(number) = number > by", "fn(number) = number >= by"},
		"once instead of twice":    {"fn(box) = grown(grown(box))", "fn(box) = grown(box)"},
		"twice instead of once":    {"    return passed(inner, one)\n", "    again = passed(inner, one)\n    return passed(again, one)\n"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			code := strings.Replace(takingCode, c[0], c[1], 1)
			if c[0] != "" && code == takingCode {
				t.Fatal("nothing is changed")
			}
			r := check(t, map[string]string{"spec.sa": takingSpec, "a.sa": code})
			for _, d := range r.Diagnostics {
				if name == "right" || d.Code != "unproved" {
					t.Errorf("%s\n%s", d, d.Goal)
				}
			}
			if name != "right" && len(r.Diagnostics) == 0 {
				t.Error("accepted")
			}
		})
	}
}

// What a function gets to own is gone for whoever gave it, and none gets to own what is lent.
func TestFunctionsThatCannotTake(t *testing.T) {
	t.Parallel()
	const types = `type V(items: List[int]) implements Clone

fn eat(move v: V) -> int:
    return len(v.items)

fn seen(v: V) -> int:
    return len(v.items)

fn give(move v: V, by: fn(move V) -> int) -> int:
    return by(v)

fn lend(v: V, by: fn(V) -> int) -> int:
    return by(v)

fn giveTwo(move v: V, move w: V, by: fn(move V, move V) -> int) -> int:
    return by(v, w)

fn taken(move v: V) -> List[V]:
    return [v]

fn giveBack(move v: V, by: fn(move V) -> List[V]) -> List[V]:
    return by(v)

`
	refusals(t, []refusal{
		{"moved: v was moved", types + "fn f(move v: V, by: fn(move V) -> int) -> int:\n    ensure true\n    mut n = by(v)\n    n = by(v)\n    return n\n"},
		{"moved: v was moved", types + "fn f(move v: V, by: fn(move V) -> int) -> int:\n    ensure true\n    mut n = by(v)\n    n = min(len(v.items), 5)\n    return n\n"},
		{"moved: v was moved", types + "fn f(move v: V) -> int:\n    ensure true\n    mut n = give(v, eat)\n    n = seen(v)\n    return n\n"},
		{"moved: v is borrowed, so it cannot be moved", types + "fn f(v: V, by: fn(move V) -> int) -> int:\n    ensure true\n    mut n = 0\n    n = by(v)\n    return n\n"},
		{"moved: a part cannot be moved out of vs", types + "fn f(move vs: List[V], by: fn(move V) -> int) -> int:\n    ensure true\n    mut n = 0\n    if len(vs) > 0:\n        n = by(vs[0])\n    return n\n"},
		{"moved: v is moved inside the loop", types + "fn f(move v: V, by: fn(move V) -> int) -> int:\n    ensure true\n    mut n = 0\n    for _ in range(2):\n        n = by(v)\n    return n\n"},
		{"moved: eat takes the V that it is given to own it, and here it is only lent one", types + "fn f(v: V) -> int:\n    ensure true\n    mut n = 0\n    n = lend(v, eat)\n    return n\n"},
		{"moved: by takes the V that it is given to own it, and here it is only lent one", types + "fn f(v: V, by: fn(move V) -> int) -> int:\n    ensure true\n    mut n = 0\n    n = lend(v, by)\n    return n\n"},
		{"moved: v is borrowed, so it cannot be moved", types + "fn f(v: V) -> int:\n    ensure true\n    mut n = 0\n    n = lend(v, fn(v) = eat(v))\n    return n\n"},
		{"moved: x was moved", types + "fn f(move v: V) -> int:\n    ensure true\n    mut n = 0\n    n = give(v, fn(x) = min(eat(x), 5) + min(eat(x), 5))\n    return n\n"},
		{"moved: x was moved", types + "fn f(move v: V) -> int:\n    ensure true\n    mut n = 0\n    n = give(v, fn(x) = min(eat(x), 5) + min(seen(x), 5))\n    return n\n"},
		{"moved: x was moved", types + "fn f(move v: V) -> List[V]:\n    ensure true\n    mut out: List[V] = []\n    out = giveBack(v, fn(x) = [x, x])\n    return out\n"},
		{"syntax: a function that is kept only looks at what it is given", "type H(by: fn(move bytes) -> int)\n"},
		{"syntax: a function that is kept only looks at what it is given", "fn f(move by: fn(move bytes) -> int) -> int:\n    ensure true\n    return 1\n"},
		{"syntax: a function that is kept only looks at what it is given", "fn f() -> fn(move bytes) -> int:\n    ensure true\n    return fn(x) = 1\n"},
	})
	refusedFor(t, map[string]string{"spec.sa": "fn f(x: bytes, by: fn(move bytes) -> int) -> int:\n    return by(x)\n"}, "syntax", "move is about memory, so it belongs in the impl")
}

// What such a function gets is freed once: by itself, or after a call of one that only looks.
func TestFunctionsThatTakeRun(t *testing.T) {
	t.Parallel()
	const run = `
impl run(n: int) -> bytes:
    values = [Array([Text("one"), Null]), Text("two"), Array([Array([]), Text("three")])]
    mut out: bytes = []
    out.append(f"{len(below(values.clone()))} {len(copied(values.clone()))} {len(through(values.clone()))}")
    for part in parts(values.clone()):
        out.append(f" {len(part)}")
    boxes = larger([Box(Map.new()), Box(Map.new())])
    for box in boxes:
        out.append(f" {len(box.amounts)}")
    last = second(Text("four"), Array(values))
    out.append(f" {len(last)} {len(counted([n, n, 1], 3))}")
    return out
`
	const both = `
fn give(move value: bytes, by: fn(move bytes) -> int) -> int:
    return by(value)
fn lend(value: bytes, by: fn(bytes) -> int) -> int:
    return by(value)
impl run(n: int) -> bytes:
    word: bytes = f"{n}{n}"
    mut sum = lend(word, fn(x) = len(x))
    sum = min(sum, 9) + min(give(word.clone(), fn(x) = len(x)), 9) + min(lend(word, fn(x) = len(x)), 9)
    return f"{sum} {word}"
`
	runsAlike(t, "fn run(n: int) -> bytes:\n    ensure true\n", both, "6 77")
	first := strings.Replace(both, "mut sum = lend(word, ", "mut sum = give(word.clone(), ", 1)
	runsAlike(t, "fn run(n: int) -> bytes:\n    ensure true\n", first, "6 77")
	runsAlike(t, takingSpec+"\nfn run(n: int) -> bytes:\n    ensure true\n", takingCode+run, "4 3 4 2 0 2 1 1 3 3")
}

// Two nameless functions with the same text differ if they take another number of values.
func TestNamelessFunctionsOfOneText(t *testing.T) {
	t.Parallel()
	accepted(t, map[string]string{"a.sa": `fn one(x: int, by: fn(int) -> int) -> int:
    return by(x)

fn two(x: int, y: int, by: fn(int, int) -> int) -> int:
    return by(x, y)

fn half(x: int) -> int:
    return x // 2

fn f(x: int) -> int:
    ensure result == x // 2
    mut n = one(x, fn(v) = half(v))
    n = two(x, 5, fn(v, w) = half(v))
    return n
`})
}
