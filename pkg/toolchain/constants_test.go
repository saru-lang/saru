package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

type refusedPackage struct {
	says  string
	files map[string]string
}

func refusedPackages(t *testing.T, list []refusedPackage) {
	for _, c := range list {
		t.Run(c.says, func(t *testing.T) {
			if d := check(t, c.files).Diagnostics; len(d) == 0 || !strings.HasPrefix(d[0].Error(), c.says) {
				t.Errorf("%v", d)
			}
		})
	}
}

// A constant can be a list, a record or a case, with others in it. It lies in the
// program, and code reads it there.
//
// [spec: constants/of-any-type]
func TestConstantsOfAnyType(t *testing.T) {
	t.Parallel()
	runsAlike(t, `
const weekdays = ["mon", "tue", "wed"]
const primes = [2, 3, 5, 7, 11]
const origin = Point(0, -3)
const shapes = [Dot, Line(origin, Point(1, 2)), Named("a shape", [4, 5]), Tree(Named("tue", []), 9)]
const shape = Named("one", [1])
const most = 1000
const limits = [most, most * 2]
const nothing: List[int] = []
const maybe: Option[bytes] = None
const second = Length(1000)
const minute = second * 60
const squares = [x * x for x in range(20)]
const count = len(weekdays) + len(limits)
const both = [weekdays, ["x"]]
const mean = 1.5
const halves = [mean, 0.5]

type Point(x: int, y: int) implements Clone
type Shape = Dot | Line(a: Point, b: Point) | Named(name: bytes, sizes: List[int]) | Tree(left: Shape, n: int)
type Length(n: int) implements Clone, Times:
    fn times(self, k: int) -> Length:
        require 0 <= self.n * k <= 1000000
        return Length(self.n * k)

    invariant 0 <= self.n
type Route(path: bytes, run: fn(int) -> int)

fn day(n: int) -> bytes:
    require 0 <= n < 3
    return weekdays[n]

law known(n: int):
    ensure len(weekdays) == 3 and minute.n == 60000 and primes[2] == 5 and count == 5 and squares[7] == 49

fn run(n: int) -> bytes:
    ensure true
`, `const table: List[u32] = [1, 2, 0xffffffff]
const routes = [Route("/", bump), Route("/x", fn(n) = n // 2)]
const same = weekdays

impl day(n: int) -> view bytes:
    return weekdays[n]

proof known(n: int):
    pass

fn bump(n: int) -> int:
    return n % 100 + 1

impl run(n: int) -> bytes:
    mut out: bytes = []
    for d in weekdays:
        out.append(d)
    for i, p in primes:
        out.append(f" {i}{p}")
    out.append(day(1))
    out.append(f" {origin.x}{origin.y} {minute.n} {count} {len(nothing)} {len(squares)} {squares[19]} {table[2]} {limits[1]}")
    for s in shapes:
        out.append(show(s))
    out.append(show(shape))
    for r in routes:
        out.append(f" {r.path}{r.run(n)}")
    if maybe is None and same == weekdays and "tue" in weekdays and origin == Point(0, -3):
        out.append(" yes")
    mut own = weekdays.clone()
    own.push("new")
    out.append(f" {len(own)} {len(both)} {both[1][0]}")
    if halves[0] == mean:
        out.append(" f64")
    return out

fn show(s: Shape) -> bytes:
    decreases size(s)
    match s:
        case Dot: return " ."
        case Line(a, b): return f" {a.y}-{b.y}"
        case Named(name, sizes): return f" {name}{len(sizes)}"
        case Tree(l, k): return f" ({show(l)}{k})"
`, `montuewed 02 13 25 37 411tue 0-3 60000 5 0 20 361 4294967295 2000 . -3-2 a shape2 ( tue09) one1 /8 /x3 yes 4 2 x f64`)
}

// Programs for each system find the texts and lists within a constant.
func TestConstantsOnEverySystem(t *testing.T) {
	t.Parallel()
	const spec = `const words = [Word("one", ["a", "bc"]), Word("two", [])]
const tables = [[1, 2], [3], [40, 50, 60]]

type Word(text: bytes, parts: List[bytes])

fn go(n: int) -> int:
    require 0 <= n < 2
    ensure result == len(words[n].text) * 100 + len(words[n].parts) * 10 + tables[n + 1][0]
`
	const code = `impl go(n: int) -> int:
    return len(words[n].text) * 100 + len(words[n].parts) * 10 + tables[n + 1][0]
`
	sameInBoth(t, code, spec, "go", []int64{0}, []int64{1})
}

// [spec: constants/refused-with-the-reason]
func TestConstantsThatAreRefused(t *testing.T) {
	t.Parallel()
	refusedPackages(t, []refusedPackage{
		{`a.sa:1:11: constant: the constant a is made from itself`, map[string]string{"a.sa": `const a = [b[0]]
const b = [a[0]]
`}},
		{`a.sa:1:11: constant: the constant a is made from itself, by way of f`, map[string]string{"a.sa": `const a = [f()]
fn f() -> int:
    return a[0]
`}},
		{`a.sa:1:11: constant: the constant a is made from itself, by way of f`, map[string]string{"a.sa": `const a = [f(3)]
fn f(n: int) -> int:
    decreases n
    return a[0] if n <= 0 else f(n - 1)
`}},
		{`a.sa:1:11: constant: the constant a is made from itself`, map[string]string{"a.sa": `const a = a
`}},
		{`a.sa:2:16: unproved: cannot prove that the result fits in int`, map[string]string{"a.sa": `const a = [9223372036854775807, 1]
const b = a[0] + 1
`}},
		{`a.sa:1:23: unproved: cannot prove that the value fits in u32`, map[string]string{"a.sa": `const a: List[u32] = [4294967296]
`}},
		{`a.sa:1:23: unproved: cannot prove that the value fits in u32`, map[string]string{"a.sa": `const a: List[u32] = [-1]
`}},
		{`a.sa:3:11: unproved: cannot prove that what always holds of P does`, map[string]string{"a.sa": `type P(n: int):
    invariant self.n > 0
const a = P(0)
`}},
		{`a.sa:1:11: type: expected a variable, a field or an element; give the value a name first`, map[string]string{"a.sa": `const a = [1, 2][5]
`}},
		{`a.sa:1:15: type: expected int, found bool`, map[string]string{"a.sa": `const a = [1, true]
`}},
		{`a.sa:1:11: constant: the constant a cannot be a Shared[List[int]], which has a Shared, which counts its owners`, map[string]string{"a.sa": `const a = Shared.new([1])
`}},
		{`a.sa:3:6: type: push changes a variable, a field or an element`, map[string]string{"a.sa": `const a = [1, 2]
fn f():
    a.push(3)
`}},
		{`a.sa:3:5: immutable: only what a variable has can change, and this is a constant or what a call gives; clone it into a variable first`, map[string]string{"a.sa": `const a = [1, 2]
fn f():
    a[0] = 3
`}},
		{`a.sa:5:9: type: expected List[bytes], found view List[string]`, map[string]string{"a.sa": `const a = ["x"]
fn eat(move x: List[bytes]):
    pass
fn f():
    eat(a)
`}},
		{`spec.sa:2:12: weakened-spec: a promise cannot use b, which another file than spec.sa declares`, map[string]string{"spec.sa": `fn f() -> int:
    return b[0]
`, "a.sa": `const b = [1]
`}},
		{`spec.sa:1:12: weakened-spec: a promise cannot use b, which another file than spec.sa declares`, map[string]string{"spec.sa": `const c = [b[0]]
fn f() -> int:
    return c[0]
`, "a.sa": `const b = [1]
`}},
		{`a.sa:1:11: unproved: cannot prove that a promise of a (a.sa:1:11)`, map[string]string{"a.sa": `const a = hash([1, 2])
fn f() -> int:
    return a
`}},
		{`a.sa:1:16: type: expected int, found string`, map[string]string{"a.sa": `const a: int = "x"
`}},
		{`a.sa:1:11: duplicate: a is declared twice, as a constant and as a function`, map[string]string{"a.sa": `const a = [1]
fn a() -> int:
    return 1
`}},
		{`a.sa:1:11: unknown-name: foo is not declared`, map[string]string{"a.sa": `const a = foo
`}},
		{`a.sa:1:14: unproved: cannot prove that the divisor is positive`, map[string]string{"a.sa": `const a = [1 // 0]
`}},
		{`spec.sa:3:13: private: only the module m can use b; it has no pub`, map[string]string{"spec.sa": `use m
fn f() -> int:
    return m.b[0]
`, "m/spec.sa": `pub const a = [1, 2]
const b = [1]
`}},
		{`a.sa:1:1: unproved: cannot prove that a check of spec x (spec.sa:2:14)`, map[string]string{"spec.sa": `law x():
    ensure a == [1, 3]
const a = [1, 2]
`, "a.sa": `proof x():
    pass
`}},
		{`a.sa:1:11: constant: the constant a cannot be worked out when the program is built: that takes too many steps`, map[string]string{"a.sa": `const a = slow(3000)
fn slow(n: int) -> int:
    decreases n
    return 0 if n <= 0 else slow(n - 1)
`}},
		{`a.sa:1:11: constant: the constant a cannot be worked out when the program is built: Seen has a field that only proofs know at a.sa:7:9`, map[string]string{"a.sa": `const a = [f(3)]

type Seen(ghost taken: bytes, n: int)

fn f(n: int) -> int:
    ensure result == n
    s = Seen("", n)
    return s.n
`}},
		{`a.sa:3:15: constant: the constant a cannot be worked out when the program is built: a Map or Set finds its keys by a hash, which is another number in each run; write a list, or make it in a function at std/builtin/map/map.sa:`, map[string]string{"a.sa": `use std::encoding::json

const a = json.encode({"a": 1})
`}},
		{`a.sa:1:32: constant: the constant a cannot be worked out when the program is built: a Map or Set finds its keys by a hash, which is another number in each run; write a list, or make it in a function at std/builtin/map/map.sa:`, map[string]string{"a.sa": `const a: Map[int, List[int]] = {1: [2]}
`}},
		{`a.sa:1:21: constant: the constant a cannot be worked out when the program is built: a Map or Set finds its keys by a hash, which is another number in each run; write a list, or make it in a function at std/builtin/map/map.sa:`, map[string]string{"a.sa": `const a: Set[int] = {1, 2}
`}},
		{`a.sa:1:14: type: the element type of [] is not known here`, map[string]string{"a.sa": `const none = []
`}},
		{`a.sa:2:16: type: expected f64, found int`, map[string]string{"a.sa": `const a = 1 if true else 2
const b: f64 = 1
fn f(n: int) -> int:
    return a
`}},
	})
}

// A number that no code can store is a constant for promises and proofs.
func TestConstantForProofs(t *testing.T) {
	settles(t, map[string]string{"spec.sa": `const powers = [1, 0x10000000000000000, 0x100000000000000000000000000000000]

law grows():
    ensure powers[1] * powers[1] == powers[2]
`, "a.sa": "proof grows():\n    pass\n"}, "", "")
}

// Proofs take a clone() of a constant for the constant, and whoever calls a function
// of another module need not be able to name a number that its promise names.
func TestConstantsInPromises(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `const most = 10

fn first(n: int) -> int:
    require 0 <= n < most
    return n

fn copied() -> int:
    return 3
`, "a.sa": `const table = [1, 2, 3]

fn copy() -> List[int]:
    return table.clone()

pub impl first(n: int) -> int

pub impl copied() -> int:
    assert table.clone() == table and copy() == [1, 2, 3]
    return len(copy())
`})
	if !r.OK {
		t.Error(r.Diagnostics)
	}
}

// A call can leave out a parameter whose promise says what it is then.
//
// [spec: calls/values-that-are-left-out]
func TestDefaultValues(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"spec.sa": `use net

fn run(n: int) -> bytes:
    ensure true

law sums(n: int):
    ensure net.total(1) == 117 and net.total(1, c = 0) == 120 and net.total(a = 1, b = 5) == 147
    ensure net.Fixed(3).put("ab") == 3602
    ensure net.first([n]) == Some(n)
`, "a.sa": `use net

impl run(n: int) -> bytes:
    s: net.Store = net.Fixed(1)
    mut out: bytes = []
    out.append(net.connect("a"))
    out.append(net.connect("b", user = Some("me")))
    out.append(net.connect("c", 1, net.Limits(1, []), None))
    out.append(net.connect(host = "d", limits = net.Limits(2, [])))
    w = spawn own(1)
    out.append(
        f" {net.total(1)} {net.total(1, 4)} {s.put("abc")} {net.Fixed(2).put("a")} {own()} {w.wait()} {by(net.Fixed(1))} {add(3)}"
    )
    return out

fn own(n: int = 7, words: List[bytes] = ["a", "b"]) -> int:
    return len(words) + (n if 0 <= n < 100 else 0) if len(words) < 10 else 0

proof sums(n: int):
    pass

fn by[S: net.Store](s: S) -> int:
    return s.put("12")

fn add(n: int, k: int = own()) -> int:
    require 0 <= n < 100 and 0 <= k < 100
    return n + k
`, "net/spec.sa": `pub const usual = 5432
pub const plain: List[bytes] = ["x", "y"]

pub type Limits(most: int, names: List[bytes])

pub interface Store:
    fn put(self, key: bytes, seconds: int = 60 * 60) -> int

pub type Fixed(n: int) implements Store:
    fn put(self, key: bytes, seconds: int) -> int:
        return len(key) + (seconds if 0 <= seconds < 10000 else 0)

fn connect(
    host: bytes, port: int = usual, limits: Limits = Limits(3, plain), user: Option[bytes] = None
) -> bytes:
    require 0 < port < 65536 and 0 <= limits.most < 100
    ensure host == "" implies result == ""

fn total(a: int, b: int = 2, c: int = -3) -> int:
    require 0 <= a < 100 and 0 <= b < 100 and -10 < c < 10
    return a * 100 + b * 10 + c

pub fn first[T](xs: List[T], otherwise: Option[T] = None) -> Option[T]:
    return Some(xs[0]) if len(xs) > 0 else otherwise
`, "net/a.sa": `pub impl connect(host: bytes, port: int, limits: Limits, user: Option[bytes]) -> bytes:
    if host == "":
        return "".clone()
    who = match user:
        case Some(u): u.clone()
        case None: "nobody".clone()
    return f"{host}:{port} {limits.most}{len(limits.names)} {who}"

pub impl total(a: int, b: int, c: int) -> int
`})
	for _, without := range [][]string{nil, ir.Passes} {
		exe := filepath.Join(t.TempDir(), "run")
		r, err := Build(dir, "run", exe, native.Options{Target: tested(t), Without: without, CheckMemory: true})
		if err != nil || !r.OK {
			t.Fatal(err, r)
		}
		if got, err := output(t, exe, "7"); err != nil || strings.TrimSpace(got) != `a:5432 32 nobodyb:5432 32 mec:1 10 nobodyd:5432 20 nobody 117 137 3603 3601 9 3 3602 12` {
			t.Error(got, err)
		}
	}
	r, err := Doc(dir, "net")
	if err != nil || len(r.Diagnostics) > 0 {
		t.Fatal(err, r)
	}
	all := ""
	for _, e := range r.Exports {
		all += e.Text + "\n"
	}
	for _, want := range []string{"port: int = usual, limits: Limits = Limits(3, plain), user: Option[bytes] = None", "c: int = -3", "seconds: int = 60 * 60"} {
		if !strings.Contains(all, want) {
			t.Errorf("%s is missing in\n%s", want, all)
		}
	}
}

// A method can say its answer in the promise and still be left without an argument, by code
// as by promises.
func TestMethodsWithAnswersHaveParametersWithValues(t *testing.T) {
	t.Parallel()
	const spec = "pub type Step(size: int):\n    fn far(self, times: int = 3) -> int:\n        require 0 <= self.size < 100 and 0 <= times < 100\n        return self.size * times\n\nfn run(n: int) -> bytes:\n    require n == 7\n    ensure result == Step(2).far().decimal() + \" \" + Step(2).far(5).decimal()\n"
	const code = "impl Step:\n    pub impl far(self, times: int) -> int:\n        return self.size * times\n\nimpl run(n: int) -> bytes:\n    step = Step(2)\n    return f\"{step.far()} {step.far(5)}\"\n"
	runsEverywhere(t, spec, code, "6 10")
}

// [spec: calls/refused-with-the-reason]
func TestDefaultValuesThatAreRefused(t *testing.T) {
	t.Parallel()
	refusedPackages(t, []refusedPackage{
		{`a.sa:1:1: syntax: a call can leave out a, so it stands behind b, which has to be given`, map[string]string{"a.sa": `fn f(a: int = 1, b: int) -> int:
    return a
`}},
		{`a.sa:1:17: syntax: a call changes a, so each call has to give one`, map[string]string{"a.sa": `fn f(mut a: int = 1):
    a = 2
`}},
		{`a.sa:1:15: type: expected int, found string`, map[string]string{"a.sa": `fn f(a: int = "x") -> int:
    return a
`}},
		{`a.sa:1:14: unproved: cannot prove that the value fits in u8`, map[string]string{"a.sa": `fn f(a: u8 = 256) -> int:
    return a
`}},
		{`a.sa:1:11: constant: the constant k is made from itself, by way of the value that f has for a`, map[string]string{"a.sa": `const k = f()
fn f(a: int = k) -> int:
    return a
`}},
		{`a.sa:1:15: constant: the value that f has for a is made from itself`, map[string]string{"a.sa": `fn f(a: int = f()) -> int:
    return a
`}},
		{`a.sa:1:35: unproved: cannot prove that the result fits in int`, map[string]string{"a.sa": `fn f(a: int = 9223372036854775807 + 1) -> int:
    return a
`}},
		{`a.sa:1:17: syntax: callers read in the promise what a is if they do not give it, so its value stands there`, map[string]string{"spec.sa": `fn f(a: int = 1) -> int:
    ensure result == a
`, "a.sa": `impl f(a: int = 2) -> int:
    return a
`}},
		{`spec.sa:1:15: weakened-spec: a promise cannot use b, which another file than spec.sa declares`, map[string]string{"spec.sa": `fn f(a: int = b) -> int:
    return a
`, "a.sa": `const b = 1
`}},
		{`spec.sa:1:21: weakened-spec: a promise cannot use b, which another file than spec.sa declares`, map[string]string{"spec.sa": `fn f(a: List[int] = b) -> int:
    return a[0]
`, "a.sa": `const b = [1]
`}},
		{`a.sa:4:27: signature: I asks for put, so it says what n is if a call does not give it`, map[string]string{"a.sa": `interface I:
    fn put(self, n: int = 3) -> int
type P(a: int) implements I:
    fn put(self, n: int = 4) -> int:
        return n
fn g() -> int:
    return P(1).put()
`}},
		{`a.sa:2:25: syntax: the type of a is known only when it is called, so its value can be a number, a text or a case such as None`, map[string]string{"a.sa": `type B[T](x: T)
fn f[T](a: Option[B[T]] = Some(b)) -> int:
    return 1
const b = B(1)
`}},
		{`a.sa:1:18: syntax: a proof is given all that it speaks of, so a has no value of its own`, map[string]string{"a.sa": `lemma f(a: int = 1):
    pass
`}},
		{`spec.sa:1:16: syntax: a proof is given all that it speaks of, so a has no value of its own`, map[string]string{"spec.sa": `law f(a: int = 1):
    ensure a == a
`}},
		{`a.sa:4:12: type: a is not given`, map[string]string{"a.sa": `fn f(a: int, b: int = 2) -> int:
    return a
fn g() -> int:
    return f()
`}},
		{`a.sa:4:12: type: a is not given`, map[string]string{"a.sa": `fn f(a: int, b: int = 2) -> int:
    return a
fn g() -> int:
    return f(b = 1)
`}},
		{`a.sa:5:12: unproved: cannot prove that the precondition of f (a.sa:2:15)`, map[string]string{"a.sa": `fn f(a: int = 0) -> int:
    require a > 0
    return a
fn g() -> int:
    return f()
`}},
		{`a.sa:1:24: syntax: a is a function, which each call has to give`, map[string]string{"a.sa": `fn f(a: fn(int) -> int = g) -> int:
    return a(1)
fn g(n: int) -> int:
    return n
`}},
		{`a.sa:1:15: unknown-name: n is not declared`, map[string]string{"a.sa": `fn f(a: int = n, n: int = 1) -> int:
    return a + n
`}},
		{`a.sa:3:13: unproved: cannot prove that what always holds of P does`, map[string]string{"a.sa": `type P(n: int):
    invariant self.n > 0
fn f(a: P = P(0)) -> int:
    return a.n
`}},
		{`a.sa:1:19: syntax: a is for proofs, so each call has to give one`, map[string]string{"a.sa": `fn f(ghost a: int = 0) -> int:
    return 1
`}},
		{`a.sa:4:12: type: expected 3 arguments, found 4`, map[string]string{"a.sa": `fn f(a: int = 1, a2: int = 2, a3: int = 3) -> int:
    return a
fn g() -> int:
    return f(1, 2, 3, 4)
`}},
		{`spec.sa:2:21: private: whoever uses f has to know usual, so that needs pub as well`, map[string]string{"spec.sa": `const usual = [1]
fn f(a: List[int] = usual) -> int:
    ensure result == len(a)
`, "a.sa": `pub impl f(a: List[int]) -> int:
    return len(a)
`}},
	})
}
