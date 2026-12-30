package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/std"
)

const shapes = `interface Shape:
    fn area(self) -> int
    fn covers(self, x: int) -> bool
type Square(n: int) implements Shape:
    fn area(self) -> int:
        return self.n % 1000
    fn covers(self, x: int) -> bool:
        return 0 <= x < self.n
type Group(parts: List[Shape]) implements Shape:
    fn area(self) -> int:
        decreases size(self)
        return total(self.parts, len(self.parts))
    fn covers(self, x: int) -> bool:
        decreases size(self)
        return any(s.covers(x) for s in self.parts)
fn join(a: int, b: int) -> int:
    return (a % 1000 + b % 1000) % 1000
fn total(ps: List[Shape], n: int) -> int:
    decreases size(ps), n
    if n <= 0 or n > len(ps):
        return 0
    return join(total(ps, n - 1), ps[n - 1].area())
`

const shapesImpl = `impl Group:
    impl area(self) -> int:
        decreases size(self)
        mut out = 0
        for i, s in self.parts:
            invariant out == total(self.parts, i)
            out = join(out, s.area())
        return out
    impl covers(self, x: int) -> bool:
        decreases size(self)
        for i, s in self.parts:
            invariant not any(p.covers(x) for p in self.parts[:i])
            if s.covers(x):
                return true
        return false
`

// What proofs know of functions that are kept, and of methods that call
// themselves on parts.
func TestFunctionsKeptAreProved(t *testing.T) {
	t.Parallel()
	const makers = `fn adder(n: int) -> fn(int) -> int:
    return fn(x) = x % 1000 + n % 1000
type Route(path: int, run: fn(int) -> int)
fn call(r: Route, x: int) -> int:
    return r.run(x)
`
	for _, c := range []struct{ name, spec, impl, code, says string }{
		{"a group of shapes", shapes, shapesImpl, "", ""},
		{"a group that is wrong", shapes, strings.Replace(shapesImpl, "s.covers(x):", "s.covers(x + 1):", 1), "unproved", "int"},
		{"a law on shapes", shapes + "law alone(s: Shape, x: int):\n    ensure Group([s]).covers(x) == s.covers(x)\n", shapesImpl + "proof alone(s: Shape, x: int):\n    assert [s][0] == s\n", "", ""},
		{"a shape that is stored in another way", "interface Shape:\n    fn area(self) -> int\ntype P(n: int) implements Shape:\n    fn area(self) -> int:\n        return 7\nfn go() -> r: int:\n    ensure r == 7\n", "impl P:\n    n: int\n    k: int\n    represents P(self.n)\n    impl area(self) -> int:\n        return 7\n    fn new() -> P:\n        return P(0, 1)\nimpl go() -> int:\n    s: Shape = P.new()\n    assert s == P(0) or s.area() == P(0).area()\n    return s.area()\n", "", ""},
		{"what a function gives", makers + "fn three(x: int) -> r: int:\n    ensure r == x % 1000 + 3\n", "impl three(x: int) -> int:\n    f = adder(3)\n    return f(x)\n", "", ""},
		{"what another one gives", makers + "fn three(x: int) -> r: int:\n    ensure r == x % 1000 + 3\n", "impl three(x: int) -> int:\n    f = adder(4)\n    return f(x)\n", "unproved", ""},
		{"the same for the same", "fn same(f: fn(int) -> int, x: int) -> r: bool:\n    ensure r\n", "impl same(move f: fn(int) -> int, x: int) -> bool:\n    return f(x) == f(x)\n", "", ""},
		{"another for another", "fn same(f: fn(int) -> int, x: int, y: int) -> r: bool:\n    ensure r\n", "impl same(move f: fn(int) -> int, x: int, y: int) -> bool:\n    return f(x) == f(y)\n", "unproved", ""},
		{"in a field", makers + "fn go(x: int) -> r: int:\n    ensure r == x % 7\n", "impl go(x: int) -> int:\n    r = Route(1, fn(y) = y % 7)\n    return r.run(x)\n", "", ""},
		{"through the def of a field", makers + "fn go(x: int) -> r: int:\n    ensure r == x % 7\n", "impl go(x: int) -> int:\n    r = Route(1, fn(y) = y % 7)\n    return call(r, x)\n", "", ""},
		{"nothing of what others are", makers + "law zero(r: Route):\n    ensure r.run(0) == 0\n", "fn f() -> Route:\n    return Route(1, fn(y) = y % 7)\nproof zero(r: Route):\n    pass\n", "unproved", ""},
		{"only functions that are made from others", "fn then(f: fn(int) -> int, g: fn(int) -> int) -> fn(int) -> int:\n    return fn(x) = g(f(x))\n", "impl then(move f: fn(int) -> int, move g: fn(int) -> int) -> fn(int) -> int:\n    return fn(x) = g(f(x))\n", "", ""},
		{"what one gives that reads a part", "type R(xs: List[int], n: int) implements Clone\nfn go(r: R) -> out: int:\n    ensure out == len(r.xs) + r.n % 5\n", "type H(f: fn(int) -> int)\nimpl go(r: R) -> int:\n    q = r.clone()\n    n = q.n\n    h = H(fn(x) = len(q.xs) + x % 5)\n    return h.f(n)\n", "", ""},
		{"a named function that both sides call", "fn tagged(f: fn(bytes) -> bytes, tag: bytes) -> fn(bytes) -> bytes:\n    return fn(s) = joined(f(s), tag)\nfn joined(s: bytes, tag: bytes) -> bytes:\n    return s + tag\n", "impl tagged(move f: fn(bytes) -> bytes, move tag: bytes) -> fn(bytes) -> bytes:\n    return fn(s) = joined(f(s), tag)\nimpl joined(s: bytes, tag: bytes) -> bytes:\n    return f\"{s}{tag}\"\n", "", ""},
		{"a wrong claim where no function is the first", "type H = fn(bytes) -> bytes\nfn go(h: H, hs: List[H], x: int) -> r: int:\n    ensure r == x\n", "fn twice(move h: H) -> H:\n    return fn(s) = h(h(s))\nimpl go(move h: H, hs: List[H], x: int) -> int:\n    k = twice(h)\n    return x + len(k(\"\")) % 2 + len(hs) % 2\n", "unproved", ""},
		{"only functions that hold another one, in a type", "", "type Step(go: fn(int) -> int)\nfn after(move step: Step) -> Step:\n    go = step.go\n    return Step(fn(x) = go(x))\n", "", ""},
		{"only functions of bytes that hold another one", "", "type Step(go: fn(bytes) -> bytes)\nfn after(move step: Step) -> Step:\n    go = step.go\n    return Step(fn(x) = go(x))\n", "", ""},
		{"a chain", "fn chain(f: fn(int) -> int, n: int) -> fn(int) -> int:\n    return fn(x) = f(x % 9) if n > 0 else f(x)\n", "", "", ""},
		{"a sum that may not fit", "fn go(n: int) -> r: int:\n    ensure true\n", "impl go(n: int) -> int:\n    f: fn(int) -> int = fn(x) = x + n\n    return f(1)\n", "unproved", "fits in int"},
		{"a function that requires something", "fn half(x: int) -> int:\n    require x >= 0\n    return x // 2\nfn go(n: int) -> r: int:\n    ensure true\n", "impl go(n: int) -> int:\n    f: fn(int) -> int = half\n    return f(-1)\n", "unproved", "precondition"},
	} {
		t.Run(c.name, func(t *testing.T) { settles(t, map[string]string{"spec.sa": c.spec, "a.sa": c.impl}, c.code, c.says) })
	}
}

// settles checks a package, which has no mistake if code is empty.
func settles(t *testing.T, files map[string]string, code, says string) {
	t.Helper()
	t.Parallel()
	ds := check(t, files).Diagnostics
	if code == "" {
		for _, d := range ds {
			t.Error(d, d.Goal)
		}
		return
	}
	if len(ds) == 0 || ds[0].Code != code || !strings.Contains(ds[0].Message, says) {
		t.Errorf("got %v, not %s: %s", ds, code, says)
	}
}

// A call that never ends would prove anything, and functions that are values can
// make one without any recursion that shows. No such call is accepted.
func TestNoEndlessCallsThroughValues(t *testing.T) {
	t.Parallel()
	const wrong = "law wrong(n: int):\n    ensure n == n + 1\n"
	const shape = "interface Shape:\n    fn area(self) -> int\n"
	for _, c := range []struct{ name, code, kind string }{
		{"a function that takes its own type", `type T(f: fn(T) -> int)
fn go() -> int:
    t = T(fn(t) = t.f(t))
    return t.f(t)`, "unproved"},
		{"one that adds to itself", `type T(f: fn(T) -> int)
fn turn(t: T) -> int:
    decreases size(t)
    return t.f(t) % 9 + 1
fn omega() -> int:
    return turn(T(turn))`, "unproved"},
		{"a proof about one", `type T(f: fn(T) -> int)
lemma bad(t: T):
    ensure 1 == 2
    bad(T(fn(u) = u.f(u)))`, "termination"},
		{"in a list", `type T(fs: List[fn(T) -> int])
fn go() -> int:
    t = T([fn(t) = t.fs[0](t) if len(t.fs) > 0 else 0])
    return t.fs[0](t)`, "unproved"},
		{"in a choice", `type T = No | Yes(f: fn(T) -> int)
fn go(t: T) -> int:
    decreases size(t)
    match t:
        case No:
            return 0
        case Yes(f):
            return f(t)
fn omega() -> int:
    return go(Yes(go))`, "unproved"},
		{"in a type that takes types", `type T[A](f: fn(T[A]) -> A)
fn made(move t: T[int]) -> int:
    return t.f(t)
fn go() -> int:
    return made(T(fn(t) = t.f(t)))`, "unproved"},
		{"through another type", `type A(b: B)
type B(f: fn(A) -> int)
fn go() -> int:
    a = A(B(fn(a) = a.b.f(a)))
    return a.b.f(a)`, "unproved"},
		{"with two functions", `type T(f: fn(T) -> int, g: fn(T) -> int)
fn go() -> int:
    t = T(fn(t) = t.g(t), fn(t) = t.f(t))
    return t.f(t)`, "unproved"},
		{"with a function that gives one", `type T(f: fn(T) -> fn(int) -> int)
fn go() -> int:
    t = T(fn(t) = fn(x) = t.f(t)(x))
    return t.f(t)(1)`, "moved"},
		{"through an interface", `interface Run:
    fn run(self, h: Holder) -> int
type Me(n: int) implements Run:
    fn run(self, h: Holder) -> int:
        decreases size(self)
        return h.r.run(h)
type Holder(r: Run)
fn go() -> int:
    return Me(1).run(Holder(Me(1)))`, "unproved"},
		{"measured by something else", `interface Run:
    fn run(self, h: Holder) -> int
type Me(n: int) implements Run:
    fn run(self, h: Holder) -> int:
        decreases size(h)
        return h.r.run(h)
type Holder(r: Run)
fn go() -> int:
    return Me(1).run(Holder(Me(1)))`, "termination"},
		{"a function that makes a function of itself", `type H(f: fn(int) -> int)
fn go(n: int) -> int:
    h = H(go)
    return h.f(n)`, "termination"},
		{"and says that it gets smaller", `type H(f: fn(int) -> int)
fn go(n: int) -> int:
    decreases n
    h = H(go)
    return h.f(n)`, "unproved"},
		{"a function given to itself", `type H(f: fn(int) -> int)
fn on(h: H, n: int) -> int:
    return h.f(n)
fn go(n: int) -> int:
    decreases n
    return on(H(go), n)`, "termination"},
		{"through code for any type", `type H(f: fn(int) -> int)
fn on(f: fn(int) -> int, n: int) -> int:
    return f(n)
fn go(n: int) -> int:
    decreases n
    h = H(go)
    return on(h.f, n)`, "termination"},
		{"a shape that has itself wrapped", shape + `type Box(s: List[Shape]) implements Shape:
    fn area(self) -> int:
        decreases size(self)
        return Box([self]).area()`, "unproved"},
		{"two shapes that ask each other", shape + `type A(n: int) implements Shape:
    fn area(self) -> int:
        decreases size(self)
        return Wrap(B(1)).s.area()
type B(n: int) implements Shape:
    fn area(self) -> int:
        decreases size(self)
        return Wrap(A(1)).s.area()
type Wrap(s: Shape)`, "unproved"},
		{"a shape without a measure", shape + `type Box(s: List[Shape]) implements Shape:
    fn area(self) -> int:
        return self.s[0].area() if len(self.s) > 0 else 0`, "termination"},
		{"a shape of any other", shape + `type Dot(n: int) implements Shape:
    fn area(self) -> int:
        return self.n
type Box[T: Shape](s: List[T]) implements Shape:
    fn area(self) -> int:
        return self.s[0].area() if len(self.s) > 0 else 0
fn ask(s: Shape) -> int:
    return s.area()
fn go(s: Shape) -> int:
    return ask(Box([s]))`, "termination"},
		{"two methods that lead to each other", `interface Twin:
    fn a(self) -> int
    fn b(self) -> int
type Pair(t: List[Twin]) implements Twin:
    fn a(self) -> int:
        decreases size(self)
        return self.b()
    fn b(self) -> int:
        decreases size(self)
        return self.a()`, "unproved"},
		{"a law that rests on itself", `interface Bad:
    fn f(self) -> int
    law up(self):
        ensure self.f() > 0
type Loop(n: int) implements Bad:
    fn f(self) -> int:
        return self.n
    proof up(self):
        decreases size(self)
        b: Bad = self
        b.up()`, "unproved"},
		{"what a value hides from proofs", `type P(n: int):
    fn go(self, x: int) -> int:
        ensure result == 0
impl P:
    n: int
    f: Option[fn(int) -> int]
    represents P(self.n)
    impl go(self, x: int) -> int:
        decreases size(self)
        match self.f:
            case None:
                return 0
            case Some(f):
                _ = f(x)
                return 0
    fn wrapped(move self) -> fn(int) -> int:
        p = self
        return fn(x) = p.go(x)`, "termination"},
		{"a shape that hides others from proofs", `interface Shape:
    fn area(self) -> int
type P(n: int) implements Shape:
    fn area(self) -> int:
        return 7
impl P:
    n: int
    hidden: List[Shape]
    represents P(self.n)
    impl area(self) -> int:
        decreases size(self)
        return self.hidden[0].area() if len(self.hidden) > 0 else 7
    fn new(move hidden: List[Shape]) -> P:
        ensure result == P(0)
        return P(0, hidden)
type Q(part: Shape) implements Shape:
    invariant self.part == P(0)
    fn area(self) -> int:
        decreases size(self)
        return through(self)
fn through(q: Q) -> int:
    decreases size(q)
    return 7
impl through(q: Q) -> int:
    decreases size(q)
    t: Shape = P.new([Q(P.new([]))])
    return t.area()`, "termination"},
		{"a part that hides shapes from proofs", `interface Shape:
    fn area(self) -> int
type P(n: int):
    fn deep(self) -> int:
        return 7
type Q(p: P) implements Shape:
    fn area(self) -> int:
        return self.p.deep()
impl P:
    n: int
    hidden: List[Shape]
    represents P(self.n)
    impl deep(self) -> int:
        decreases size(self)
        return self.hidden[0].area() if len(self.hidden) > 0 else 7
    fn new(move hidden: List[Shape]) -> P:
        return P(0, hidden)
fn go() -> int:
    s: Shape = Q(P.new([Q(P.new([]))]))
    return s.area()`, "termination"},
	} {
		t.Run(c.name, func(t *testing.T) {
			files := map[string]string{"spec.sa": wrong, "a.sa": c.code + "\n"}
			if at := strings.Index(c.code, "impl P:"); at >= 0 {
				files = map[string]string{"spec.sa": c.code[:at], "a.sa": c.code[at:] + "\n"}
			}
			t.Parallel()
			ds := check(t, files).Diagnostics
			for _, d := range ds {
				if d.Code == c.kind && (c.kind != "unproved" || strings.Contains(d.Message, "the recursion of")) {
					return
				}
			}
			t.Errorf("got %v, not %s", ds, c.kind)
		})
	}
}

func TestFunctionsKeptAreRefused(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, code, kind, says string }{
		{"no type", "fn f() -> int:\n    g = fn(x) = x\n    return g(1)", "type", "the type of this function is not known here"},
		{"compared", "fn f(move a: fn(int) -> int, move b: fn(int) -> int) -> bool:\n    return a == b", "type", "cannot be compared"},
		{"records compared", "type R(f: fn(int) -> int)\nfn f(a: R, b: R) -> bool:\n    return a == b", "type", "cannot be compared"},
		{"looked for in a list", "type R(f: fn(int) -> int)\nfn f(a: R, b: List[R]) -> bool:\n    return a in b", "type", "cannot be compared"},
		{"compared in code for any type", "fn same[T](a: T, b: T) -> bool:\n    return a == b\ntype R(f: fn(int) -> int)\nfn f(a: R, b: R) -> bool:\n    return same(a, b)", "type", "cannot be compared"},
		{"behind an interface", "interface I:\n    fn n(self) -> int\ntype R(f: fn(int) -> int) implements I:\n    fn n(self) -> int:\n        return 1\nfn f(a: I, b: I) -> bool:\n    return a == b\nfn g() -> bool:\n    a: I = R(fn(x) = x)\n    b: I = R(fn(x) = x)\n    return f(a, b)", "type", "cannot be compared"},
		{"hashed", "type R(f: fn(int) -> int)\nfn f(a: R) -> int:\n    return hash(a)", "type", "cannot be compared or hashed"},
		{"a borrowed list", "fn f(xs: List[int]) -> fn(int) -> int:\n    return fn(x) = x % (len(xs) + 1)\nimpl go() -> int:\n    return f([1])(1)", "moved", "xs is only lent here, so a function that is kept cannot hold it"},
		{"a clone made too late", "type R(xs: List[int])\nfn f(r: R) -> fn(int) -> List[int]:\n    return fn(x) = r.xs.clone()\nimpl go() -> int:\n    return len(f(R([1]))(1))", "moved", "r.clone() within that function comes too late"},
		{"a part of a list", "fn f(move xs: List[int]) -> int:\n    part = xs[1:]\n    g: fn(int) -> int = fn(x) = x % (len(part) + 1)\n    return g(1)\nimpl go() -> int:\n    return f([1])", "moved", "own = part.clone()"},
		{"a function that is only lent", "fn f(g: fn(int) -> int) -> fn(int) -> int:\n    return fn(x) = g(x)\nimpl go() -> int:\n    return f(fn(x) = x)(1)", "type", "write move before the parameter"},
		{"used after it was kept", "fn f() -> int:\n    xs = [1]\n    g: fn(int) -> int = fn(x) = x % (len(xs) + 1)\n    return g(1) + len(xs)", "moved", "xs"},
		{"other parameters", "fn f() -> int:\n    g: fn(int) -> int = fn(x, y) = x\n    return g(1)", "type", "takes 2 parameters, and 1 are wanted"},
		{"other arguments", "type R(f: fn(int) -> int)\nfn f(r: R) -> int:\n    return r.f(1, 2)", "type", "takes 1 arguments, found 2"},
		{"no function", "fn f(xs: List[int]) -> int:\n    return xs[0](1)", "type", "is no function"},
		{"no such name", "fn f() -> int:\n    g: fn(int) -> int = other\n    return g(1)", "unknown-name", "no fn named other"},
		{"another function type", "fn f(move g: fn(bool) -> int) -> fn(int) -> int:\n    return g", "type", "expected"},
		{"what gives something else each time", "fn now(p: Atomic[int]) -> int:\n    return p.get().value\nfn f(move p: Atomic[int]) -> fn(int) -> int:\n    return fn(x) = now(p)", "shared", "Atomic"},
		{"what waits", "fn wait(p: Receiver[int]) -> int:\n    _ = p.receive()\n    return 1\nfn f(move p: Receiver[int]) -> fn(int) -> int:\n    return fn(x) = wait(p)", "channel", "end of a channel"},
		{"what does something outside", "use std::os\nfn say(x: int) -> int:\n    _ = os.stderr().write(\"x\")\n    return x\nfn f() -> fn(int) -> int:\n    return say", "unknown-name", "say"},
		{"an end of a channel in a record", "type R(out: Sender[int], n: int)\nfn f(move r: R) -> fn(int) -> int:\n    return fn(x) = g(r)\nfn g(r: R) -> int:\n    return r.n", "type", "end of a channel"},
		{"a value that is closed", "use std::fs\ntype R(file: fs.File, n: int)\nfn g(r: R) -> int:\n    return r.n\nfn f(move r: R) -> fn(int) -> int:\n    return fn(x) = g(r)", "type", "closed"},
		{"a view as the result", "fn f() -> fn(List[int]) -> view List[int]:\n    return fn(x) = x\nimpl go() -> int:\n    return len(f()([1]))", "reference", "view"},
		{"lent to a method of an interface", "interface I:\n    fn n(self, f: fn(int) -> int) -> int", "syntax", "write move before the parameter"},
	} {
		t.Run(c.name, func(t *testing.T) {
			files := map[string]string{"a.sa": c.code + "\n"}
			if strings.Contains(c.code, "impl go()") {
				files["spec.sa"] = "fn go() -> r: int:\n    ensure r >= 0\n"
			}
			settles(t, files, c.kind, c.says)
		})
	}
}

// bothWays runs a function that gives a list of numbers as machine code, which has
// to free all memory once, and with the interpreter.
func bothWays(t *testing.T, code string) string {
	t.Helper()
	got := strings.Join(numbered(t, code), " ")
	files := map[string]string{"a.sa": code, "spec.sa": "fn results() -> out: List[int]:\n    ensure len(out) >= 0\n"}
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	out, err := interp.Run(prog, prog.Fn("results"), nil)
	if err != nil {
		t.Fatal(err)
	}
	if want := strings.Trim(strings.ReplaceAll(out.String(), ",", ""), "[]"); want != got {
		t.Errorf("the interpreter gives %s, and the machine code %s", want, got)
	}
	return got
}

func TestFunctionsKeptRun(t *testing.T) {
	t.Parallel()
	const all = `interface Shape:
    fn area(self) -> int
    fn seen(self, f: Turn) -> int:
        ensure true
type Square(n: int) implements Shape:
    fn area(self) -> int:
        return self.n
    fn seen(self, f: Turn) -> int:
        return f(self.n)
type Group(parts: List[Shape]) implements Shape:
    fn area(self) -> int:
        decreases size(self)
        return total(self.parts, len(self.parts))
    fn seen(self, f: Turn) -> int:
        decreases size(self)
        mut out = 0
        for s in self.parts:
            out += s.seen(f)
        return out
fn total(ps: List[Shape], n: int) -> int:
    decreases size(ps), n
    return 0 if n <= 0 or n > len(ps) else total(ps, n - 1) + ps[n - 1].area()
type Handler = fn(Request) -> Reply
type Request(path: bytes, n: int)
type Reply(text: bytes, code: int)
type Route(path: bytes, run: Handler)
type Rule = Always | When(test: fn(int) -> bool, then: List[Rule])
type Cell[T](get: fn() -> T, turn: fn(T) -> T)
type Table(names: Map[int, int], find: fn(Map[int, int]) -> int)
fn inc(x: int) -> int:
    return x + 1
fn adder(n: int) -> fn(int) -> int:
    return fn(x) = x + n
fn curried(a: int) -> fn(int) -> fn(int) -> int:
    return fn(b) = fn(c) = a * 100 + b * 10 + c
fn then(move f: fn(int) -> int, move g: fn(int) -> int) -> fn(int) -> int:
    return fn(x) = g(f(x))
fn logged(move next: Handler, move tag: bytes) -> Handler:
    return fn(r) = marked(next(r), tag)
fn marked(r: Reply, tag: bytes) -> Reply:
    return Reply(f"{r.text}{tag}", r.code + 1)
fn hello(r: Request) -> Reply:
    return Reply(f"hello {r.path}", r.n)
fn fires(r: Rule, x: int) -> int:
    decreases size(r)
    match r:
        case Always:
            return 1
        case When(test, then):
            if not test(x):
                return 0
            mut out = 0
            for q in then:
                out += fires(q, x)
            return out
fn twice(f: fn(int) -> int, x: int) -> int:
    return f(f(x))
type Turn = fn(int) -> int
fn applied(f: Turn, x: int) -> int:
    return f(x)
fn pick(move fs: List[fn(int) -> int], i: int) -> fn(int) -> int:
    mut gs = fs
    return gs.pop() if len(gs) > i else inc
impl results() -> List[int]:
    mut out: List[int] = []
    mut f: fn(int) -> int = inc
    out.push(f(1))
`
	for _, c := range []struct{ name, code, want string }{
		{"a variable that changes", "    n = 5\n    f = adder(n)\n    out.push(f(1))\n    f = fn(x) = x * n\n    out.push(f(3))\n", "6 15"},
		{"a list", "    xs = [10, 20]\n    mut fs: List[fn(int) -> int] = [inc, adder(3), fn(x) = xs[x % 2]]\n    fs.push(then(adder(1), adder(2)))\n    for g in fs:\n        out.push(g(4))\n    out.push(fs[2](1))\n    out.push(twice(fs[1], 1))\n    ys = [1, 2].map(fs[3])\n    out.push(ys[0] + ys[1])\n", "5 7 10 7 20 7 9"},
		{"a chain that has two owners and is given up", "    a = Shared.new(then(then(adder(1), adder(2)), adder(3)))\n    b = a.clone()\n    out.push(a.value(0))\n    c = a\n    out.push(b.value(1))\n    out.push(c.value(2))\n", "6 7 8"},
		{"a function that gives functions", "    g = curried(1)\n    h = g(2)\n    out.push(h(3))\n    out.push(g(4)(5))\n    out.push(curried(6)(7)(8))\n", "123 145 678"},
		{"one name in two loops", "    for x in range(2):\n        g = adder(x)\n        out.push(twice(g, 1) + applied(g, 1))\n    for x in range(2):\n        g = adder(x)\n        out.push(applied(g, 7))\n", "2 5 7 8"},
		{"handlers", "    tag = \"!\"\n    r = Route(\"/a\", logged(logged(hello, tag.clone()), \"??\"))\n    a = r.run(Request(\"/a\", 40))\n    out.push(a.code)\n    out.push(len(a.text))\n    mut rs = [Route(\"/b\", hello)]\n    rs.push(r)\n    b = rs[1].run(Request(\"/bcd\", 1))\n    out.push(b.code + len(b.text))\n", "42 11 16"},
		{"cases", "    n = 5\n    r = When(fn(x) = x > n, [Always, When(fn(x) = x % 2 == 0, [Always]), Always])\n    out.push(fires(r, 8))\n    out.push(fires(r, 7))\n    out.push(fires(r, 1))\n", "3 2 0"},
		{"a type that takes types", "    c: Cell[bytes] = Cell(fn() = \"abc\", fn(t) = f\"{t}{t}\")\n    out.push(len(c.turn(c.get())))\n    d: Cell[bool] = Cell(fn() = true, fn(b) = not b)\n    out.push(1 if d.turn(d.get()) else 0)\n", "6 0"},
		{"values that are stored in another way", "    mut m: Map[int, int] = Map[int, int].new()\n    m.put(3, 4)\n    t = Table(m, fn(m) = m.len())\n    out.push(t.find(t.names))\n", "1"},
		{"an option and a map", "    a: Option[fn(int) -> int] = Some(adder(4))\n    match a:\n        case Some(g):\n            out.push(g(1))\n        case None:\n            out.push(0)\n    mut m: Map[int, fn(int) -> int] = Map[int, fn(int) -> int].new()\n    m.put(1, inc)\n    m.put(2, adder(9))\n    m.put(1, adder(8))\n    out.push(m.getOr(1, inc)(1))\n    d = adder(0)\n    g = m.getOr(2, d)\n    out.push(g(1) + m.getOr(3, d)(5))\n", "5 9 15"},
		{"a share", "    s = Shared.new([1, 2, 3])\n    t = s.clone()\n    g: fn(int) -> int = fn(x) = s.value[x % 3]\n    h = Shared.new(g)\n    k = h.clone()\n    out.push(h.value(4) + k.value(5) + len(t.value))\n", "8"},
		{"a coroutine", "    g = adder(7)\n    t = spawn twice(g, 1)\n    out.push(t.wait())\n", "15"},
		{"shapes in shapes", "    n = 5\n    s: Shape = Group([Square(1), Group([Square(2), Group([]), Square(3)]), Square(4)])\n    out.push(s.area())\n    out.push(s.seen(fn(x) = x * n))\n    out.push(s.seen(adder(1)))\n", "10 50 14"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			if got := bothWays(t, all+c.code+"    return out\n"); got != "2 "+c.want {
				t.Errorf("got %s, not 2 %s", got, c.want)
			}
		})
	}
}

// The interpreter does not run what goes through channels.
func TestFunctionsAreSent(t *testing.T) {
	t.Parallel()
	got := numbered(t, `impl results() -> List[int]:
    send, inbox = Channel[fn(int) -> int].new(2)
    xs = [5, 6]
    _ = send.send(fn(x) = xs[x % 2])
    _ = send.send(fn(x) = x + 1)
    match inbox.receive():
        case Some(g):
            return [g(1)]
        case None:
            return [0]
`)
	if len(got) != 1 || got[0] != "6" {
		t.Errorf("got %v, not 6", got)
	}
}

// Promises speak of a function for some types, and one impl is for all of them.
// It has to give the same each time, and it cannot rest on what is promised of it.
func TestPromisesOfGenericImpls(t *testing.T) {
	t.Parallel()
	const law = "law same(x: int):\n    ensure pick(x, 0) == pick(x, 0)\n"
	const proof = "proof same(x: int):\n    pass\n"
	for _, c := range []struct{ name, spec, impl, code, says string }{
		{"another result each time", "fn pick[T: Clone](a: T, b: T) -> r: T:\n    ensure r == a or r == b\n",
			"use std::time\nimpl pick[T: Clone](a: T, b: T) -> T:\n    return a.clone() if time.now().seconds % 2 == 0 else b.clone()\n", "effect", "something else each time"},
		{"a promise that shows itself", "fn pick[T](a: T, b: T) -> r: int:\n    ensure r == r + 1\n",
			"impl pick[T](a: T, b: T) -> int:\n    assert pick(1, 1) == pick(1, 1) + 1\n    return 1\n", "unproved", "the assertion"},
		{"one that keeps a function", "fn pick(f: fn(int) -> int, x: int) -> r: int:\n    ensure r == f(x) or r == x\n",
			"use std::time\nimpl pick(move f: fn(int) -> int, x: int) -> int:\n    return f(x) if time.now().seconds % 2 == 0 else x\n", "effect", "something else each time"},
	} {
		spec := c.spec + law
		if c.name == "one that keeps a function" {
			spec = c.spec + strings.ReplaceAll(law, "pick(x, 0)", "pick(fn(y) = y, x)")
		}
		t.Run(c.name, func(t *testing.T) {
			settles(t, map[string]string{"spec.sa": spec, "a.sa": c.impl + proof}, c.code, c.says)
		})
	}
}

// The search for a type that implements an interface goes over those of the language
// itself too, which are no data types: the kernel then refused every proof.
func TestInterfaceOfALibraryAsAField(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `use std::fs
use std::fs::tree

type Site(files: tree.Files)

type Kind = One | Two(n: int) | Three

fn folder(path: bytes) -> fs.Directory:
    return fs.Directory(path)

law onlyOne(k: Kind):
    require k is Two
    ensure k is not One and k is not Three
`, "a.sa": `proof onlyOne(k: Kind):
    match k:
        case Two(n):
            assert n == n
        case _:
            pass
`})
	if len(r.Diagnostics) > 0 {
		t.Error(r.Diagnostics)
	}
}
