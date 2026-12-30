package toolchain

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// Each of these programs has a promise that says each number that it gives. So it is proved to give
// them, and has to do so in the interpreter, optimized, and as it is written.
var asProved = map[string]struct{ code, gives string }{
	"a part of a case behind the test for it": {`type Tree = Leaf(n: int) | Node(left: Tree, right: Tree)

type Link(n: int, next: Option[Link])

type Shown = Plain(n: int) | Kept(of: Shared[List[int]])

fn isDeep(t: Tree) -> bool:
    return t is Node and t.left is Leaf

fn isFlat(t: Tree) -> bool:
    return t is not Node or t.left is Leaf and t.left.n == 3

fn isLast(at: Link) -> bool:
    return at.next is Some and at.next.value.next is None

fn isLong(t: Shown) -> bool:
    return t is Kept and len(t.of.value) > 1

impl run(n: int) -> List[int]:
    leaf = Leaf(n)
    node = Node(Leaf(3), Leaf(n))
    deep = Node(Node(Leaf(n), Leaf(n)), Leaf(n))
    end = Link(n, None)
    link = Link(n, Some(Link(n, None)))
    plain = Plain(n)
    kept = Kept(Shared.new([n, n]))
    return [
        told(isDeep(leaf)), told(isDeep(node)), told(isDeep(deep)),
        told(isFlat(leaf)), told(isFlat(node)), told(isFlat(deep)),
        told(isLast(end)), told(isLast(link)),
        told(isLong(plain)), told(isLong(kept)),
    ]
`, "0 1 0 1 1 0 0 1 0 1"},
	"the least int, written out": {`const least = -0x7fffffffffffffff - 1

const both = [least, -9223372036854775808]

fn isLeast(n: int) -> bool:
    return n <= -9223372036854775808

fn kind(n: int) -> int:
    match n:
        case -9223372036854775808: return 1
        case -3: return 2
        case _: return 3

impl run(n: int) -> List[int]:
    a = -9223372036854775808
    return [a, min(least, n), both[1], told(isLeast(a)), told(isLeast(a + n)), kind(least), kind(4 - n), kind(n)]
`, "-9223372036854775808 -9223372036854775808 -9223372036854775808 1 0 1 2 3"},
	"what changes while it is read": {`type Point(x: int, y: int) implements Clone

fn both(a: int, mut n: int, b: int) -> int:
    require 0 <= n < 100 and 0 <= a < 100 and 0 <= b < 100
    ensure n == old(n) + 1 and result == 10000 * a + 100 * b + n
    n += 1
    return 10000 * a + 100 * b + n

fn crossed(mut a: int, mut b: int):
    require 0 <= a < 100 and 0 <= b < 100
    ensure a == old(b) and b == old(a) + 1
    was = a
    a = b
    b = was + 1

impl run(n: int) -> List[int]:
    mut k = n - 6
    first = both(k, mut k, k)
    k = both(k, mut k, k + 3)
    mut p = Point(1, 2)
    crossed(mut p.x, mut p.y)
    mut i = 0
    mut xs = [5, 6, 7]
    xs[i] = both(xs[i], mut i, i)
    k, i = (i, k)
    return [first, i, k, p.x, p.y, xs[0], xs[1], xs[2]]
`, "10102 20503 1 2 2 5 50001 7"},
	"floats that are compared": {`fn same(a: f64, b: f64) -> int:
    ensure result == (1 if a == b else 0)
    return 1 if a == b else 0

impl run(n: int) -> List[int]:
    zero = 0.0
    minus = -0.0
    return [
        same(-zero, minus), same(minus, zero), told(minus <= zero), told(zero < minus),
        told(f64(n) == 7.0), told(f64(n) > 6.9), told(max(minus, zero) == zero), told(max(zero, minus) == minus),
        told(min(zero, minus) == minus),
    ]
`, "1 0 1 0 1 1 1 0 1"},
	"floats that become numbers": {`impl run(n: int) -> List[int]:
    return [
        f64.trunc(1e300), f64.trunc(-1e300), f64.trunc(-0.9), f64.trunc(-2.5), f64.trunc(9223372036854775807.0),
        f64.trunc(f64(9007199254740993)), f64.trunc(f64(9007199254740988 + n)), f64.trunc(1e-300),
    ]
`, "9223372036854775807 -9223372036854775808 0 -2 9223372036854775807 9007199254740992 9007199254740996 0"},
	"texts and their bytes": {`impl run(n: int) -> List[int]:
    s = "hé中"
    b = s.bytes.clone()
    empty: string = ""
    two: bytes = "\xc3\xa9"
    return [
        s.countChars(), len(b), told(s == "hé中"), told(s.startsWith("hé")), told(s.startsWith("é")),
        len(empty.bytes), b[1], told(b[1:3] == two), told("Z" == "z"),
    ]
`, "3 6 1 1 0 0 195 1 0"},
	"maps and their order": {`impl run(n: int) -> List[int]:
    mut m: Map[int, int] = Map.new()
    m.put(n, 1)
    m.put(2, 20)
    m.put(n, 8)
    m.put(3, 30)
    _ = m.remove(n)
    m.put(n, 9)
    keys = m.keys()
    other = {2: 20, 3: 30, 7: 9}
    turned = {7: 9, 2: 20, 3: 30}
    return [m.len(), keys[0], keys[1], keys[2], m.getOr(2, 0), m.getOr(n, 0), m.getOr(5, 0), told(m == other), told(m == turned)]
`, "3 3 2 7 20 9 0 0 0"},
	"the least and the largest int": {`impl run(n: int) -> List[int]:
    a = n - 7 - 0x7fffffffffffffff - 1
    b = n - 8
    return [a // 2, a % 10, a // 9223372036854775807, a % 9223372036854775807, a >> 62, a >> 3, (a + 5) // 16, (a + 5) % 16, a & 0xff, a ^ -1, b // 4, b % 4, (b - 12) >> 2, b & 0]
`, "-4611686018427387904 2 -2 9223372036854775806 -2 -1152921504606846976 -576460752303423488 5 0 9223372036854775807 -1 3 -4 0"},
	"shifts": {`impl run(n: int) -> List[int]:
    a: u64 = 0xf000000000000001
    return [a >> (56 + n), 1 << (55 + n), -1 << (55 + n), -1 << (n - 4), 1 << (n - 5), 1 << (n - 7)]
`, "1 4611686018427387904 -4611686018427387904 -8 4 1"},
	"numbers without a sign": {`impl run(n: int) -> List[int]:
    a: u64 = 0xffffffffffffffff - (n - 7)
    b: u64 = n - 4
    c: u8 = 248 + n
    return [a // b, a % b, a // 0x8000000000000000, (a * a >> 64) - 0xfffffffffffffffd, a * a % 0x10000000000000000, (b - a) % 0x10000000000000000, 1 if a > b else 0, 1 if max(a, b) == a else 0, c * c, 1 if a == 0xffffffffffffffff else 0, 1 if a == b else 0]
`, "6148914691236517205 0 1 1 1 4 1 1 65025 1 0"},
	"the ends of a list": {`impl run(n: int) -> List[int]:
    xs = [1, 2, 3, 4, 5, 6, n]
    a = xs[n:n]
    b = xs[0:0]
    c = xs[:n]
    d = xs[1:]
    return [len(a), len(b), len(c), len(d), told(a == b), told(c == xs), told(xs[n:] == [])]
`, "0 0 7 6 1 1 1"},
	"bounds that a promise cuts and code cannot have": {`fn cut(xs: List[int], a: int, b: int) -> int:
    ensure result == len(xs[a:b])
    if a >= b:
        return 0
    if a < 0:
        return min(max(b, 0), len(xs))
    if a >= len(xs):
        return 0
    return min(b, len(xs)) - a
impl run(n: int) -> List[int]:
    xs = [1, 2, 3, 4, 5, 6, n]
    return [cut(xs, 6, 9), cut(xs, 5, 2), cut(xs, -3, 2), cut(xs, -5, -1), cut(xs, -5, 100), cut(xs, 2, 5), cut(xs, 7, 9)]
`, "1 0 2 0 7 3 0"},
	"fields that move": {`type Q(a: List[int], b: List[int])
impl run(n: int) -> List[int]:
    q = Q([1], [n])
    r = Q([n, 5], [2, 3])
    mut out = q.a
    out.append(r.b)
    out.push(r.a[1])
    return out
`, "1 2 3 5"},
	"values that a call leaves out": {`fn f(a: int, b: int = 2, c: int = 10) -> int:
    require 0 <= a <= 100 and 0 <= b <= 100 and 0 <= c <= 100
    return a + b * c if c > 1 else a + b + 100 * c
impl run(n: int) -> List[int]:
    return [f(2, 1), f(5, c = 5), f(c = 6, a = n - 6, b = 5), f(n, 5, 1), f(n, 0)]
`, "12 15 31 112 7"},
	"patterns": {`type S = A(x: int, y: Option[int]) | B(t: S, k: int) | C
fn of(s: S) -> int:
    match s:
        case A(0 | 1, Some(_)): return 1
        case A(x, Some(y)) if x == y: return 2
        case A(_, None): return 3
        case B(A(x, _), k) if k > x: return 4
        case B(B(C, 2), _): return 5
        case C: return 6
        case _: return 7
impl run(n: int) -> List[int]:
    return [of(A(n - 6, Some(1))), of(A(n, Some(n))), of(A(0, None)), of(B(A(1, None), n)), of(B(B(C, 2), 3)), of(C), of(B(A(n, None), n))]
`, "1 2 3 4 5 6 7"},
	"coroutines": {`fn double(x: int) -> int:
    require 0 <= x < 100
    return 2 * x
fn many(xs: List[int]) -> int:
    return len(xs)
impl run(n: int) -> List[int]:
    a = spawn double(n)
    xs = [1, 2, 3]
    b = spawn many(xs)
    c = spawn double(6)
    d = c.wait()
    r = b.result()
    return [a.wait(), len(xs), d, 1 if r is Err or r.value == 3 else 0]
`, "14 3 12 1"},
	"a Shared that changes": {`type T(xs: List[int]) implements Clone
impl run(n: int) -> List[int]:
    mut a = Shared.new(T([n]))
    b = a.clone()
    mut c = a.clone()
    a.value.xs.push(1)
    c.value.xs[0] = 7
    return [len(b.value.xs), len(a.value.xs), a.value.xs[0], a.value.xs[1], told(b == c), told(a == b), c.value.xs[0]]
`, "1 2 7 1 1 0 7"},
	"rounds ahead of the size": {`type Trace = Ended | Asked(n: int, then: List[Trace])

fn cut(k: int, of: Trace) -> Trace:
    decreases max(k, 0), size(of)
    match of:
        case Ended: return cut(k - 1, Asked(k, [])) if k > 0 else Ended
        case Asked(n, then): return Asked(n, [cut(k, t) for t in then])

impl run(n: int) -> List[int]:
    match cut(2, Asked(n, [Ended, Asked(5, [Ended, Ended]), Ended])):
        case Ended: return [0, 0, 0, 0]
        case Asked(m, then):
            return [m, len(then), told(then[0] == Asked(2, [])), told(then[1] == Asked(5, [Asked(2, []), Asked(2, [])]))]
`, "7 3 1 1"},
	"small numbers": {`type W(a: u8, b: u16, c: u32, d: u64)
impl run(n: int) -> List[int]:
    m = 255 - (n - 7)
    w = W(m, m * 257, m * 0x01010101, m)
    mut xs: List[u8] = [m, 0]
    xs[1] = (xs[0] + 1) % 256
    xs[1] = xs[0] - 1 if xs[1] == 0 else 9
    return [w.a, xs[1] - 254, w.b, w.c, xs[1], told(w.a > xs[1]), w.a + w.a, w.a * w.a, len(xs), told(xs == [255, 254])]
`, "255 0 65535 4294967295 254 1 510 65025 2 1"},
}

func TestProgramsDoWhatIsProved(t *testing.T) {
	t.Parallel()
	for name, c := range asProved {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			var spec strings.Builder
			spec.WriteString("fn run(n: int) -> List[int]:\n    require n == 7\n")
			gives := strings.Fields(c.gives)
			fmt.Fprintf(&spec, "    ensure len(result) == %d\n", len(gives))
			for i, n := range gives {
				fmt.Fprintf(&spec, "    ensure result[%d] == %s\n", i, n)
			}
			code := c.code
			if strings.Contains(code, "told(") {
				code += "\nfn told(isSo: bool) -> int:\n    return 1 if isSo else 0\n"
			}
			prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": spec.String(), "a.sa": code}, Shown: true}, std.Module)
			if d != nil {
				t.Fatal(d)
			}
			got, err := interp.Run(prog, prog.Fn("run"), []*interp.Value{interp.IntValue(7)})
			if err != nil {
				t.Fatal(err)
			}
			var numbers []string
			for _, v := range got.Parts {
				numbers = append(numbers, v.String())
			}
			if strings.Join(numbers, " ") != c.gives {
				t.Errorf("the interpreter gives %v, not %s", numbers, c.gives)
			}
			runsAlike(t, spec.String(), code, c.gives)
		})
	}
}

// The middle of a < b < c, the list of xs[i:] and the place of xs[i] += 1 are written once and read
// twice. What does something outside of the program would do it twice there.
func TestWhatActsRunsOnce(t *testing.T) {
	t.Parallel()
	const start = `use std::os

fn next() -> int:
    ensure 0 <= result <= 1
    _ = os.stdout().write("next\n")
    return 1

fn names() -> List[int]:
    _ = os.stdout().write("names\n")
    return [1, 2]

fn quiet() -> int:
    return 1

fn f(mut xs: List[int]) -> int:
    require len(xs) == 2 and all(0 <= x < 9 for x in xs)
`
	for code, twice := range map[string]bool{
		"return 1 if 0 <= next() < 5 else 0":                                      false,
		"if 0 <= next() < 5:\n        return 1\n    return 0":                     false,
		"return 1 if 5 > next() >= 0 else 0":                                      false,
		"return 1 if 0 <= next() * 2 < next() + 4 else 0":                         false,
		"return 1 if false and 0 <= next() < 5 else 0":                            true,
		"while 0 <= next() < 0:\n        decreases 0\n        pass\n    return 0": true,
		"return len(names()[1:]) if false else 0":                                 true,
		"xs[next()] += 1\n    return 0":                                           true,
		"at = next()\n    xs[at] += 1\n    return 0":                              false,
		"return 1 if 0 <= quiet() < 5 else 0":                                     false,
		"xs[quiet()] += 1\n    return 0":                                          false,
		"return next() + next()":                                                  false,
		"return 1 if next() == 0 or next() == 1 else next()":                      false,
	} {
		t.Run(code, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": start + "    " + code + "\n"})
			if says := len(r.Diagnostics) > 0 && strings.Contains(r.Diagnostics[0].Message, "would do it twice"); says != twice {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}

// The middle of a chain runs once and in its place, whatever it gives.
func TestMiddleOfAChain(t *testing.T) {
	t.Parallel()
	runsEverywhere(t, `fn run(n: int) -> bytes:
    require n == 7
    ensure true
`, `fn name(n: int) -> bytes:
    ensure len(result) == n % 3
    return "".clone() if n % 3 == 0 else "b".clone() if n % 3 == 1 else "cc".clone()

fn within(n: int) -> bool:
    ensure result == (2 <= n % 5 < 4)
    return 2 <= rest(n) < 4

fn rest(n: int) -> int:
    ensure result == n % 5
    return n % 5

impl run(n: int) -> bytes:
    mut out: bytes = []
    for i in range(n):
        out.push('y' if within(i) else 'n')
        out.push('t' if 1 <= len(name(i)) < 2 else 'f')
        if 0 < rest(i) <= rest(n) < 5:
            out.push('+')
        elif 3 > rest(i) >= rest(i + 1) - 1:
            out.push('-')
    return out
`, "nf-nt+yf+yfntnf-nf+")
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "main.sa"), []byte(`use std::os

fn next(n: int) -> int:
    _ = os.stdout().write(f"{n} ")
    return n

fn main(args: List[bytes]) -> int:
    if 1 <= next(1) <= next(2) < next(3) < 9:
        return 0 if 4 >= next(4) > 3 else 2
    return 1
`), 0o644); err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(dir, "chain")
	if r, err := Build(dir, "main", exe, native.Options{Target: tested(t)}); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	if out, err := output(t, exe); err != nil || out != "1 2 3 4 " {
		t.Errorf("%q, %v", out, err)
	}
}

// What a statement only looks at is made ahead of it, and what it tries as well. Nobody expects
// that of two calls that do something outside of the program, so they stand in lines of their own.
func TestWhatActsRunsAsItStands(t *testing.T) {
	t.Parallel()
	const start = `use std::os

fn next(n: int) -> int:
    _ = os.stdout().write("next\n")
    return n

fn names(n: int) -> List[int]:
    _ = os.stdout().write("names\n")
    return [n, 2]

fn risky(n: int) -> Option[int]:
    _ = os.stdout().write("risky\n")
    return Some(n) if n > 0 else None

fn quiet(n: int) -> List[int]:
    return [n, 2]

fn both(a: int, xs: view List[int]) -> int:
    return a if len(xs) > 0 else 0

fn shown(a: int, xs: view List[int]) -> int:
    _ = os.stdout().write("shown\n")
    return a if len(xs) > 0 else 0

fn ordered(xs: view List[int], a: int) -> int:
    return a if len(xs) > 0 else 0

fn f(n: int, mut xs: List[int]) -> Option[int]:
    require len(xs) == 2
    ensure result is None or true
`
	for code, turned := range map[string]bool{
		"return Some(next(1) & 1 | len(names(1)))":                                                          true,
		"return Some(both(next(1), names(1)))":                                                              true,
		"return Some(next(1) & 1 | try risky(1) & 1)":                                                       true,
		"xs[next(0) & 1] = next(3)\n    return None":                                                        true,
		"if next(1) == len(names(1)):\n        return Some(1)\n    return None":                             true,
		"return Some(len(names(1)) + (next(1) & 1))":                                                        false,
		"return Some(ordered(names(1), next(1)))":                                                           false,
		"return Some(shown(1, names(1)))":                                                                   false,
		"return Some(shown(next(1), names(1)))":                                                             true,
		"return Some(shown(1, names(next(1))) & 1)":                                                         false,
		"return Some(next(next(1)) & 1)":                                                                    false,
		"return Some(len(names(next(1))))":                                                                  false,
		"return Some(next(1) if next(2) == 2 else next(3))":                                                 false,
		"return Some(next(1) & 1 | len(quiet(1)))":                                                          false,
		"return Some(try risky(1) & 1 | next(1) & 1)":                                                       false,
		"return Some(next(try risky(1)))":                                                                   false,
		"a = next(1) & 1\n    return Some(a + len(names(1)))":                                               false,
		"at = next(0) & 1\n    xs[at] = next(3)\n    return None":                                           false,
		"ys = [next(1), next(2)]\n    return Some(len(ys))":                                                 false,
		"for x in names(1):\n        _ = next(x)\n    return Some(len(names(1)))":                           false,
		"match risky(next(1)):\n        case None: return None\n        case Some(x): return Some(next(x))": false,
	} {
		t.Run(code, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": start + "    " + code + "\n"})
			if says := len(r.Diagnostics) > 0 && strings.Contains(r.Diagnostics[0].Message, "though it stands behind it"); says != turned || !turned && len(r.Diagnostics) > 0 {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}

// A list whose elements need a value ahead of them, as a text with numbers does, is made round by
// round and proved to be what the promise says.
func TestListsOfTexts(t *testing.T) {
	t.Parallel()
	runsEverywhere(t, `fn names(n: int) -> List[string]:
    require 0 <= n <= 100
    return [f"k{i}" for i in range(n)]

fn run(n: int) -> bytes:
    require n == 7
    ensure true
`, `impl run(n: int) -> bytes:
    mut out = names(n - 4)
    out.append(marked([1, 2, 3]))
    out.append(even(3, n - 1))
    rows = [[f"{i}.{j}" for j in range(i + 1)] for i in range(2)]
    out.push(string.join([string.join(row, ",") for row in rows], ","))
    out.push(string.join([f"{x}" for x in [5, 60, 7] if f"{x}".countBytes() == 1], ""))
    return string.join(out, " ").bytes.clone()

fn marked(xs: List[int]) -> List[string]:
    return [f"<{x}>" for x in xs if x > 1]

fn even(low: int, high: int) -> List[string]:
    return [f"{i}" for i in range(low, high) if i % 2 == 0]
`, "k0 k1 k2 <2> <3> 4 0.0,1.0,1.1 57")
}

// What is said of all or some of something can be an element of a list.
func TestListsOfClaims(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"a.sa": `fn found(xs: List[int], ys: List[int]) -> List[bool]:
    ensure all(result[i] == any(y == xs[i] for y in ys) for i in range(len(xs)))
    return [any(y == x for y in ys) for x in xs]

lemma ofRows(rows: List[List[int]]):
    require len(rows) == 2
    ensure [any(x == 0 for x in row) for row in rows]
        == [any(x == 0 for x in rows[0]), any(x == 0 for x in rows[1])]
    pass

lemma oneMore(xs: List[int], ys: List[int], x: int):
    ensure [all(y < x for y in ys) for x in xs + [x]] == [all(y < x for y in ys) for x in xs] + [all(y < x for y in ys)]
    pass

lemma computed():
    ensure [any(y == x for y in [1, 2, 3]) for x in [1, 5]] == [true, false]
    pass
`})
	if !r.OK {
		t.Errorf("%v", r.Diagnostics)
	}
}

// A check of a package proves all that is in its directory, and names what it leaves out.
func TestCheckOfAWholePackage(t *testing.T) {
	t.Parallel()
	const right, wrong = "fn one() -> int:\n    ensure result == 1\n    return 1\n", "fn one() -> int:\n    ensure result == 2\n    return 1\n"
	const calls = "use inner\n\nfn two() -> int:\n    return inner.two()\n"
	const spec, impl = "fn two() -> int:\n    ensure result == 2\n", "pub impl two() -> int:\n    return 2\n\n"
	const main = "fn main(args: List[bytes]):\n    pass\n"
	for name, c := range map[string]struct {
		files map[string]string
		fails string
		apart string
	}{
		"a module that nothing uses":            {map[string]string{"a.sa": right, "inner/a.sa": wrong}, "inner/a.sa", ""},
		"one deeper down":                       {map[string]string{"a.sa": right, "far/inner/a.sa": wrong}, "far/inner/a.sa", ""},
		"one that is right":                     {map[string]string{"a.sa": right, "inner/a.sa": right}, "", ""},
		"what nothing uses of one that is used": {map[string]string{"a.sa": calls, "inner/spec.sa": spec, "inner/a.sa": impl + wrong}, "inner/a.sa", ""},
		"two that use each other":               {map[string]string{"a.sa": right, "inner/spec.sa": spec, "inner/a.sa": impl, "outer/a.sa": calls + "\n" + wrong}, "outer/a.sa", ""},
		"a mistake in one":                      {map[string]string{"a.sa": right, "inner/a.sa": "fn one() -> int:\n    return true\n"}, "inner/a.sa", ""},
		"one that cannot be read":               {map[string]string{"a.sa": right, "inner/a.sa": "fn one( -> int:\n    return 1\n"}, "inner/a.sa", ""},
		"a program of its own":                  {map[string]string{"main.sa": main, "tool/main.sa": main, "tool/a.sa": wrong}, "", "tool"},
		"a package of its own":                  {map[string]string{"a.sa": right, "own/saru.toml": "saru = \"0.8.0\"\n", "own/deep/a.sa": wrong}, "", "own"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, c.files)
			if r.OK != (c.fails == "") || !r.OK && (len(r.Diagnostics) != 1 || r.Diagnostics[0].Pos.File != c.fails) {
				t.Errorf("%v", r.Diagnostics)
			}
			if apart := strings.Join(r.Apart, " "); apart != c.apart {
				t.Errorf("left out: %q, not %q", apart, c.apart)
			}
		})
	}
}

// Code for any type is made for each type that it is used with. Where it needs itself for a type
// that contains its own, that has no end, and the message is at the call that makes the type grow.
func TestTypesThatGrow(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		code string
		line int
		says string
	}{
		"a function of promises":     {"fn depth[T: Clone](x: T, n: int) -> int:\n    decreases n\n    return 0 if n <= 0 else depth([x.clone()], n - 1)\n", 3, "List[T] for its T"},
		"one with a promise":         {"fn depth[T: Clone](x: T, n: int) -> int:\n    ensure result == 0\n    decreases n\n    if n <= 0:\n        return 0\n    return depth(Some(x.clone()), n - 1)\n", 6, "Option[T] for its T"},
		"a lemma":                    {"lemma depth[T](x: T, n: int):\n    ensure n == n\n    decreases n\n    if n > 0:\n        depth([x], n - 1)\n", 5, "List[T] for its T"},
		"two that call each other":   {"fn a[T: Clone](x: T, n: int) -> int:\n    decreases n\n    return 0 if n <= 0 else b([x.clone()], n - 1)\n\nfn b[U: Clone](x: U, n: int) -> int:\n    decreases n\n    return 0 if n <= 0 else a(x, n - 1)\n", 3, "List[T] for its U"},
		"a type that stays the same": {"fn depth[T: Clone](x: T, n: int) -> int:\n    decreases n\n    return 0 if n <= 0 else depth(x, n - 1)\n\nfn f() -> int:\n    return depth([[1]], 3)\n", 0, ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": c.code})
			switch {
			case c.says == "":
				if !r.OK {
					t.Errorf("%v", r.Diagnostics)
				}
			case len(r.Diagnostics) == 0 || r.Diagnostics[0].Pos.Line != c.line || !strings.Contains(r.Diagnostics[0].Message, "needs itself for ever larger types: this call has "+c.says):
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}

// A function that goes through a list of its own kind may be measured by something else ahead of the size.
func TestRecursionThroughLists(t *testing.T) {
	t.Parallel()
	const spec = "type Trace = Ended | Asked(then: List[Trace])\n\n"
	for name, c := range map[string]struct {
		code string
		ends bool
	}{
		"a list":              {"fn cut(k: int, of: Trace) -> Trace:\n    decreases max(k, 0), size(of)\n    match of:\n        case Ended: return cut(k - 1, Asked([])) if k > 0 else Ended\n        case Asked(then): return Asked([cut(k, t) for t in then])\n", true},
		"a sum":               {"fn count(k: int, of: Trace) -> int:\n    decreases max(k, 0), size(of)\n    match of:\n        case Ended: return 1\n        case Asked(then): return sum(count(k, t) for t in then)\n", true},
		"the rounds to go":    {"fn count(k: int, of: Trace) -> int:\n    decreases max(k, 0)\n    match of:\n        case Ended: return 1\n        case Asked(then): return sum(count(k - 1, t) for t in then) if k > 0 else 0\n", true},
		"the size first":      {"fn count(k: int, of: Trace) -> int:\n    decreases size(of), max(k, 0)\n    match of:\n        case Ended: return 1\n        case Asked(then): return sum(count(k, t) for t in then) + (count(k - 1, of) if k > 0 else 0)\n", true},
		"two of a length":     {"fn some(k: int, of: Trace) -> int:\n    decreases max(k, 0)\n    match of:\n        case Ended: return 1\n        case Asked(then): return sum(other(k - 1, t) for t in then) if k > 0 else 0\n\nfn other(k: int, of: Trace) -> int:\n    decreases max(k, 0), size(of)\n    match of:\n        case Ended: return some(k - 1, of) if k > 0 else 0\n        case Asked(then): return sum(other(k, t) for t in then)\n", true},
		"more rounds each":    {"fn count(k: int, of: Trace) -> int:\n    decreases max(k, 0), size(of)\n    match of:\n        case Ended: return 1\n        case Asked(then): return sum(count(k + 1, t) for t in then)\n", false},
		"the whole each time": {"fn count(k: int, of: Trace) -> int:\n    decreases max(k, 0), size(of)\n    match of:\n        case Ended: return 1\n        case Asked(then): return sum(count(k, of) for t in then)\n", false},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": spec + c.code})
			for _, d := range r.Diagnostics {
				if c.ends || !strings.Contains(d.Message, "ends") {
					t.Errorf("%v", d)
				}
			}
			if r.OK != c.ends {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}

// What is said of a loop does not help with a claim about something that it never changes.
func TestNotesAwayFromLoops(t *testing.T) {
	t.Parallel()
	const spec = `fn upTo(n: int) -> int:
    decreases n
    return 0 if n <= 0 else upTo(n - 1) + n

fn total(names: List[int], n: int) -> int:
    require 5 < n < 100
    ensure result == (upTo(n) if n in names else 0)
`
	const code = `impl total(names: List[int], n: int) -> int:
    mut seen = false
    for i, name in names:
        invariant seen == (n in names[:i])
        if name == n:
            seen = true
    if seen:
        return n * (n + 1) // 2
    return 0
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	if r.OK {
		return // so much the better
	}
	if note := fmt.Sprint(r.Diagnostics[0].Note); strings.Contains(note, "loop") || !strings.Contains(note, "nothing shows it where") {
		t.Error(note)
	}
}
