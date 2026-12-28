package toolchain

import (
	"strings"
	"testing"
)

const takenTypes = `type V = Null | Text(text: string) | Many(items: List[V]) implements Clone
type Pair(xs: List[V], n: int)
fn eat(move v: V) -> int:
    ensure 0 <= result <= 9
    match move v:
        case Text(text): return min(text.countBytes(), 9)
        case _: return 1
fn add(a: int, b: int) -> int:
    return (a % 1000 + b % 1000) % 1000
fn seen(a: List[V], b: List[V]) -> int:
    ensure 0 <= result <= 9
    return min(len(a) + len(b), 9)
fn own(move a: List[V], move b: List[V]) -> int:
    ensure 0 <= result <= 9
    return min(len(a) + len(b), 9)
fn made(n: int) -> List[V]:
    ensure true
    return [Null, Text("a"), Many([Text(f"{n}"), Null]), Text("ccc")]
`

func TestLoopsThatTakeRun(t *testing.T) {
	t.Parallel()
	const code = takenTypes + `
fn upTo(move values: List[V], n: int) -> List[V]:
    mut out: List[V] = []
    for i, value in move values:
        if i == n:
            return out
        out.push(value)
    return out
fn nested(move rows: List[List[V]]) -> int:
    mut n = 0
    for row in move rows:
        for value in move row:
            if value is Null:
                continue
            n = add(n, eat(value))
            if n > 20:
                break
    return n
fn tried(move values: List[V]) -> Result[int, string]:
    mut n = 0
    for value in move values:
        n = add(n, try sizeOf(value))
    return Ok(n)
fn sizeOf(move value: V) -> Result[int, string]:
    match move value:
        case Text(text): return Ok(text.countBytes()) if text.countBytes() < 3 else Err(text)
        case _: return Ok(1)
fn ofPair(move p: Pair) -> int:
    mut n = p.n
    for value in move p.xs:
        n = add(n, eat(value))
    return n
fn waited(n: int) -> int:
    mut ts: List[Coroutine[List[V]]] = []
    for i in range(n):
        ts.push(spawn made(i))
    mut sum = 0
    for i, t in move ts:
        if i == 3:
            break
        sum = add(sum, len(t.wait()))
    return sum
fn others(n: int) -> bytes:
    mut out: bytes = []
    mut sum = 0
    for x in move [n, 2, 3]:
        sum = add(add(sum, sum), x)
    for i, _ in move [[n], [2]]:
        sum = add(sum, i)
    for _ in move made(1):
        sum = add(sum, 1)
    mut words: List[bytes] = []
    for i in range(9):
        words.push(f"{i}{i}")
    mut last: bytes = []
    for i, word in move words:
        mut mine = word
        mine.push('!')
        if i % 4 == 3:
            last = mine
            break
    kept = [v for v in move made(n) if not v is Null]
    sizes = [eat(v) for v in move kept]
    grown = [[word, "x"] for word in move ["a", "b"]]
    small = [min(x, 5) for x in move [n, 1, 2] if x > 1]
    out.append(f" {sum} {last} {len(sizes)} {len(grown[1])} {len(small)} {len([x for x in move [[1], [2]]])}")
    return out
fn inStep(move values: List[V], bad: int) -> Result[bytes, string]:
    mut out: bytes = []
    for i, value in move values:
        if i % 5 == 1:
            continue
        match move value:
            case Null:
                if i > 5:
                    continue
                out.append(f"{i}-")
            case Text(text):
                if i % 5 == 2:
                    out.append(f"{i}={text},")
                    continue
                if i == bad:
                    out.append(f"{try sizeOf(Text("bad"))}")
                size = try sizeOf(Text(text.clone()))
                out.append(f"{i}:{text}/{size},")
            case Many(items):
                for k, item in move items:
                    if k == 0:
                        continue
                    n = try sizeOf(item)
                    out.append(f"{i}.{k}.{n},")
    return Ok(out)
fn numbered() -> List[V]:
    mut out: List[V] = []
    for i in range(10):
        if i == 4 or i == 9:
            out.push(Null)
        elif i == 5:
            out.push(Many([Text("no"), Text("x"), Null]))
        else:
            out.push(Text(f"{i}"))
    return out
fn stepped(bad: int) -> bytes:
    match inStep(numbered(), bad):
        case Ok(out): return out
        case Err(why): return why
impl run(n: int) -> bytes:
    mut out: bytes = []
    out.append(f"{len(upTo(made(n), 0))}{len(upTo(made(n), 2))}{len(upTo(made(n), 9))}")
    out.append(f" {nested([made(1), [], made(22), made(3), made(4)])}")
    match tried(made(n)):
        case Ok(sum): out.append(f" {sum}")
        case Err(why): out.append(f" {why}")
    out.append(f" {ofPair(Pair(made(5), 100))} {waited(n)}")
    out.append(others(n))
    out.append(f" {stepped(10)} {stepped(8)}")
    return out
`
	runsAlike(t, "fn run(n: int) -> bytes:\n    ensure true\n", code, "024 20 ccc 106 12 40 33! 3 2 2 2 0:0/1,2=2,3:3/1,4-5.1.1,5.2.1,7=7,8:8/1, bad")
}

const takenSpec = `type V = Null | Text(text: string) implements Clone

fn kept(values: List[V]) -> List[V]:
    return [value for value in values if not value is Null]

fn placed(values: List[V]) -> List[V]:
    return values

fn firstText(values: List[V]) -> Option[V]:
    ensure result is Some implies result.value in values
    ensure result is None implies all(value is Null for value in values)

fn wrapped(values: List[V]) -> List[List[V]]:
    return [[value] for value in values]

fn texts(values: List[V]) -> List[string]:
    return [textOf(value) for value in values if not value is Null]

fn textOf(value: V) -> string:
    match value:
        case Text(text): return text
        case Null: return ""

fn sized(values: List[V]) -> Result[List[string], int]:
    ensure result is Ok implies result.value == [textOf(value) for value in values if not value is Null]
    ensure result is Ok implies all(textOf(value).countBytes() < 9 for value in values)

fn short(text: string) -> Result[string, int]:
    ensure result is Ok implies result.value == text and text.countBytes() < 9

fn numbers(values: List[int]) -> int:
    ensure result == len([value for value in values if value > 3])
`

const takenCode = `impl kept(move values: List[V]) -> List[V]:
    mut out: List[V] = []
    for i, value in move values:
        invariant out == kept(values[:i])
        if not value is Null:
            out.push(value)
    return out

impl placed(move values: List[V]) -> List[V]:
    mut out: List[V] = []
    for i, value in move values:
        invariant out == values[:i]
        out.push(value)
    return out

impl firstText(move values: List[V]) -> Option[V]:
    for i, value in move values:
        invariant all(before is Null for before in values[:i])
        if not value is Null:
            return Some(value)
    return None

impl wrapped(move values: List[V]) -> List[List[V]]:
    return [[value] for value in move values]

impl texts(move values: List[V]) -> List[string]:
    return [textOf(value) for value in move values if not value is Null]

impl textOf(move value: V) -> string:
    match move value:
        case Text(text): return text
        case Null: return ""

impl sized(move values: List[V]) -> Result[List[string], int]:
    mut out: List[string] = []
    for i, value in move values:
        invariant out == [textOf(before) for before in values[:i] if not before is Null]
        invariant all(textOf(before).countBytes() < 9 for before in values[:i])
        match move value:
            case Null:
                continue
            case Text(text):
                out.push(try short(text))
    return Ok(out)

impl short(move text: string) -> Result[string, int]:
    return Ok(text) if text.countBytes() < 9 else Err(text.countBytes())

impl numbers(move values: List[int]) -> int:
    mut n = 0
    for i, value in move values:
        invariant n == len([value for value in values[:i] if value > 3]) and 0 <= n <= i
        if value > 3:
            n += 1
    return n
`

// The invariants speak of the list as it was, so such a loop is proved like one that only looks.
func TestLoopsThatTake(t *testing.T) {
	t.Parallel()
	for name, c := range map[string][2]string{
		"right":              {"", ""},
		"all are kept":       {"        if not value is Null:\n            out.push(value)", "        out.push(value)"},
		"one is left out":    {"        out.push(value)\n    return out\n\nimpl firstText", "        if i != 1:\n            out.push(value)\n    return out\n\nimpl firstText"},
		"it ends too early":  {"        out.push(value)\n    return out\n\nimpl firstText", "        out.push(value)\n        if i == 3:\n            break\n    return out\n\nimpl firstText"},
		"the wrong one":      {"            return Some(value)", "            return Some(Text(\"a\"))"},
		"none though one is": {"            return Some(value)", "            return None"},
		"a list without if":  {"[textOf(value) for value in move values if not value is Null]", "[textOf(value) for value in move values]"},
		"twice in a list":    {"[[value] for value in move values]", "[[value.clone(), value] for value in move values]"},
		"a text is skipped":  {"out.push(try short(text))", "\n                if i == 2:\n                    continue\n                out.push(try short(text))"},
		"another limit":      {"        if value > 3:\n", "        if value > 2:\n"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			code := strings.Replace(takenCode, c[0], c[1], 1)
			if c[0] != "" && code == takenCode {
				t.Fatal("nothing is changed")
			}
			r := check(t, map[string]string{"spec.sa": takenSpec, "a.sa": code})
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

// The list is gone with the loop, and only what is one's own can be taken.
func TestLoopsThatCannotTake(t *testing.T) {
	t.Parallel()
	in := func(params, body string) string {
		return takenTypes + "fn f(" + params + ") -> int:\n    ensure true\n    mut n = 0\n" + body + "    return n\n"
	}
	refusals(t, []refusal{
		{"moved: xs was moved", in("move xs: List[V]", "    for x in move xs:\n        n = eat(x)\n    n = min(len(xs), 5)\n")},
		{"moved: xs was moved", in("move xs: List[V]", "    for x in move xs:\n        n = eat(x)\n        n = min(len(xs), 5)\n")},
		{"moved: xs was moved", in("move xs: List[V]", "    for x in move xs:\n        n = eat(x)\n    for x in move xs:\n        n = eat(x)\n")},
		{"moved: xs was moved", in("move xs: List[V], b: bool", "    if b:\n        for x in move xs:\n            n = eat(x)\n    n = min(len(xs), 5)\n")},
		{"moved: xs is moved inside the loop", in("move xs: List[V]", "    for _ in range(2):\n        for x in move xs:\n            n = eat(x)\n")},
		{"moved: x was moved", in("move xs: List[V]", "    for x in move xs:\n        n = eat(x)\n        n = eat(x)\n")},
		{"moved: this list is only lent here", in("xs: List[V]", "    for x in move xs:\n        n = eat(x)\n")},
		{"moved: this list is only lent here", in("move xs: List[V]", "    ys: view List[V] = xs\n    for y in move ys:\n        n = eat(y)\n")},
		{"moved: this list is only lent here", "fn part(xs: List[V]) -> view List[V]:\n    return xs[1:] if len(xs) > 1 else xs\n" + in("xs: List[V]", "    for x in move part(xs):\n        n = eat(x)\n")},
		{"moved: a part cannot be moved out of p, which is only lent here", in("p: Pair", "    for x in move p.xs:\n        n = eat(x)\n")},
		{"moved: p.xs was moved", in("move p: Pair", "    for x in move p.xs:\n        n = eat(x)\n    n = min(len(p.xs), 5)\n")},
		{"type: for … in move takes the elements out of a List", in("move m: Map[int, V]", "    for e in move m:\n        n = 1\n")},
		{"type: for … in move takes the elements out of a List", in("move m: string", "    for e in move m:\n        n = 1\n")},
		{"moved: xs was moved", in("move xs: List[V]", "    ys = [x for x in move xs]\n    n = min(len(xs), 5) + min(len(ys), 5)\n")},
		{"moved: xs is moved by the same statement", in("move xs: List[V]", "    n = seen(xs, [x for x in move xs])\n")},
		{"moved: xs was moved away", in("move xs: List[V]", "    n = own(xs.clone(), [x for x in move xs])\n")},
		{"moved: x was moved", in("move xs: List[V]", "    ys = [[x, x] for x in move xs]\n    n = min(len(ys), 5)\n")},
		{"moved: x was moved", in("move xs: List[V]", "    ys = [x for x in move xs if eat(x) > 1]\n    n = min(len(ys), 5)\n")},
		{"moved: this runs for each element, so it cannot move a value", in("move xs: List[V], move y: V", "    ys = [eat(y) for _ in move xs]\n    n = min(len(ys), 5)\n")},
		{"moved: this list is only lent here", in("xs: List[V]", "    ys = [x for x in move xs]\n    n = min(len(ys), 5)\n")},
		{"syntax: this only looks at the elements", in("move xs: List[V]", "    if any(x is Null for x in move xs):\n        n = 1\n")},
		{"syntax: move is about memory", in("move xs: List[V]", "    proof:\n        ys = [x for x in move xs]\n")},
		{"nested-call: a value that is made here is only lent", in("move xs: List[V], b: bool", "    if b and seen([x for x in move xs], []) > 2:\n        n = 1\n")},
		{"syntax", in("n2: int", "    for e in move range(n2):\n        n = 1\n")},
		{"immutable: i says where the for loop is", in("move xs: List[V]", "    for i, x in move xs:\n        i += 1\n        n = min(eat(x), i)\n")},
		{"immutable: i says where the for loop is", "fn bump(mut i: int):\n    require 0 <= i < 9\n    ensure i == old(i) + 1\n    i += 1\n" + in("move xs: List[V]", "    for i, x in move xs:\n        n = eat(x)\n        if i == 0:\n            bump(mut i)\n")},
		{"immutable: i says where the for loop is", "fn bump(mut i: int):\n    require 0 <= i < 9\n    ensure i == old(i) + 1\n    i += 1\n" + in("xs: List[V]", "    for i, x in xs:\n        if i == 0 and x is Null:\n            bump(mut i)\n")},
		{"immutable: i says where the for loop is", "fn bump(mut i: int):\n    require 0 <= i < 9\n    ensure i == old(i) + 1\n    i += 1\n" + in("text: string", "    for i, x in text:\n        if i == 0 and x == 'a':\n            bump(mut i)\n")},
		{"immutable: i says where the for loop is", "fn bump(mut i: int):\n    require 0 <= i < 9\n    ensure i == old(i) + 1\n    i += 1\n" + in("n2: int", "    for i in range(n2):\n        if i == 0:\n            bump(mut i)\n")},
		{"immutable: i says where the for loop is", in("m: Map[int, int]", "    for i, k, v in m:\n        i += 1\n        n = min(min(i, k), v)\n")},
		{"immutable: i has a value already", in("move xs: List[V]", "    for i, x in move xs:\n        n = eat(x)\n        i = 0\n")},
		{"duplicate: i is already in scope", in("move xs: List[V]", "    for i, x in move xs:\n        n = eat(x)\n        for i in range(2):\n            n = i\n")},
		{"immutable: x is not declared mut", in("move xs: List[List[V]]", "    for x in move xs:\n        x.push(Null)\n")},
	})
}
