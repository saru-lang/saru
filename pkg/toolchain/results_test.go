package toolchain

import (
	"strings"
	"testing"
)

// A function gives several values, and a statement names each of them.
//
// [spec: results/several]
func TestSeveralResults(t *testing.T) {
	t.Parallel()
	runsAlike(t, `type Problem = Empty

fn smallest(xs: List[int], n: int) -> int:
    decreases n
    if n <= 1 or n > len(xs):
        return xs[0]
    rest = smallest(xs, n - 1)
    return xs[n - 1] if xs[n - 1] < rest else rest

fn bounds(xs: List[int]) -> (low: int, high: int):
    require len(xs) > 0
    ensure low in xs and high in xs
    ensure all(low <= x <= high for x in xs)

fn cut(s: Bytes, at: int) -> (Bytes, Bytes):
    require 0 <= at <= len(s)
    return (s[:at], s[at:])

fn halves(n: int) -> (int, rest: int):
    ensure 0 <= rest < 2
    half = n // 2
    return (half, n - 2 * half)

fn safe(xs: List[int]) -> Result[(int, int), Problem]:
    ensure xs != [] implies result is Ok and result.value == bounds(xs)
    ensure result is Err or result.value.first <= result.value.second

law whole(n: int):
    a, b = halves(n)
    ensure 2 * a + b == n and halves(n).first == a

fn run(n: int) -> Bytes:
    ensure true
`, `impl bounds(xs: List[int]) -> (int, int):
    mut low = xs[0]
    mut high = xs[0]
    for i, x in xs:
        invariant low in xs and high in xs
        invariant all(low <= x <= high for x in xs[:i])
        low, high = (x if x < low else low, x if x > high else high)
    return (low, high)

impl cut(s: Bytes, at: int) -> (view Bytes, view Bytes):
    return (s[:at], s[at:])

impl safe(xs: List[int]) -> Result[(int, int), Problem]:
    if len(xs) == 0:
        return Err(Empty)
    return Ok(bounds(xs))

proof whole(n: int):
    a, b = halves(n)
    assert 2 * a + b == n

impl run(n: int) -> Bytes:
    mut out: Bytes = []
    out.append(tell([3, 9, -4]))
    out.append(tell([]))
    a, b = cut("hello world", 5)
    out.append(a)
    out.append("|")
    out.append(b)
    first, mut second, _ = three("x")
    second.append(first)
    out.append(second)
    mut p = 1
    mut q = 2
    p, q = (q, p)
    out.append(f" {p}{q}")
    h, _ = halves(n // 2)
    out.append(f" {h}")
    k, l = match n:
        case 7: (1, "seven")
        case _: return "none"
    out.append(f" {k}{l}")
    both = halves(9)
    out.append(f" {both.first}{both.second}")
    match Some((4, "y")):
        case Some((4, y)): out.append(y)
        case Some((_, _)): pass
        case None: pass
    mut counter = Counter(3)
    c, d = counter.next()
    out.append(f" {c}{d}{counter.n}")
    out.append(apply(fn(x) = (x, x // 2), 4))
    return out

type Counter(n: int)

impl Counter:
    fn next(mut self) -> (int, int):
        ensure -1000 < result.first < 1000
        if not -1000 < self.n < 999:
            self.n = 0
        self.n += 1
        return (self.n - 1, self.n)

fn apply(f: fn(int) -> (int, int), n: int) -> Bytes:
    a, b = f(n)
    return f"{a} {b}"

fn three(take a: Bytes) -> (Bytes, Bytes, List[int]):
    b = a.clone()
    return (a, b, [1, 2])

fn tell(xs: List[int]) -> Bytes:
    match said(xs):
        case Ok(t): return t.clone()
        case Err(_): return "empty "

fn said(xs: List[int]) -> Result[Bytes, Problem]:
    low, high = try safe(xs)
    return Ok(f"{low}..{high} ")
`, `-4..9 empty hello| worldxx 21 1 1seven 41y 3444 2`)
	runsAlike(t, `pub interface Source:
    fn next(mut self) -> (item: int, left: int):
        ensure left >= 0

pub type Count(n: int) implements Source:
    invariant 0 <= self.n

fn exchanged[A, B](a: A, b: B) -> (B, A):
    return (b, a)

fn split(
    name: Bytes, separator: int, more: List[int], limit: int
) -> (before: List[Bytes], behind: List[Bytes], count: int):
    ensure count == len(before) + len(behind)

fn run(n: int) -> Bytes:
    ensure true
`, `impl Count:
    impl next(mut self) -> (int, int):
        if self.n == 0:
            return (0, 0)
        self.n -= 1
        return (self.n + 1, self.n)

pub impl exchanged[A, B](take a: A, take b: B) -> (B, A):
    return (b, a)

pub impl split(
    name: Bytes, separator: int, more: List[int], limit: int
) -> (List[Bytes], List[Bytes], int):
    one = [name.clone()]
    return (one, [], 1)

impl run(n: int) -> Bytes:
    a, b = exchanged(n, "b")
    w = spawn both(n)
    t, m = w.wait()
    s: Source = Count(4)
    mut q = s
    i, j = q.next()
    x, y, z = split(
        "very long name of something",
        3,
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
        len("another long text here")
    )
    return f"{a}{b}{t}{m}{drain(Count(9))}{i}{j}{len(x)}{len(y)}{z}"

fn both(n: int) -> (Bytes, int):
    return (f"{n}", n)

fn drain[T: Source](take s: T) -> int:
    mut t = s
    mut last = 0
    for _ in range(3):
        item, left = t.next()
        last = item if left > 0 else left
    return last
`, `b777743101`)
}

// Several values go out of a function as those of one record do, and the
// interpreter agrees with the machine code.
func TestSeveralResultsAreInterpretedAlike(t *testing.T) {
	t.Parallel()
	const spec = `fn split(n: int) -> (tens: int, ones: int):
    ensure tens * 10 + ones == n and 0 <= ones < 10

fn digits(n: int) -> List[int]:
    ensure result == [split(n).first, split(n).second]
`
	const code = `impl split(n: int) -> (int, int):
    mut a = n // 10
    mut b = n % 10
    a, b = (b, a)
    b, a = (a, b)
    return (a, b)

impl digits(n: int) -> List[int]:
    tens, ones = split(n)
    return [tens, ones]
`
	sameInBoth(t, code, spec, "digits", []int64{0}, []int64{47}, []int64{-3})
}

// [spec: results/refused-with-the-reason]
func TestSeveralResultsThatAreRefused(t *testing.T) {
	t.Parallel()
	refusals(t, []refusal{
		{`a.sa:4:15: type: this gives 2 values, and there are 3 names for them`, `fn f() -> (int, int):
    return (1, 2)
fn g() -> int:
    a, b, c = f()
    return a + b + c
`},
		{`a.sa:2:12: type: this gives one value, of the type int, and there are 2 names for it`, `fn g(n: int) -> int:
    a, b = n
    return a + b
`},
		{`a.sa:2:8: duplicate: a is given twice`, `fn g(n: int) -> int:
    a, a = (n, n)
    return a
`},
		{`a.sa:3:8: immutable: b has a value already, and it is not declared mut`, `fn g(n: int) -> int:
    b = 3
    a, b = (n, n)
    return a + b
`},
		{`a.sa:3:12: duplicate: b is already in scope`, `fn g(n: int) -> int:
    mut b = 3
    a, mut b = (n, n)
    return a + b
`},
		{`a.sa:2:8: unread: nothing reads b; if its value is not wanted, write _ in the place of the name`, `fn g(n: int) -> int:
    a, b = (n, n)
    return a
`},
		{`a.sa:2:13: syntax: several values stand in brackets, as in return (low, high)`, `fn g(n: int) -> (int, int):
    return n, n
`},
		{`a.sa:1:11: syntax: several types in brackets are for what a function gives; what is kept together gets a type with named fields`, `type P(a: (int, int))
fn g(p: P) -> int:
    return 1
`},
		{`a.sa:1:9: syntax: several types in brackets are for what a function gives; what is kept together gets a type with named fields`, `fn g(p: (int, int)) -> int:
    return 1
`},
		{`a.sa:1:17: syntax: at most 4 values stand together; give a type with a named field for each`, `fn g(n: int) -> (int, int, int, int, int):
    return (n, n, n, n, n)
`},
		{`a.sa:1:17: syntax: brackets around types are for several of them, as in -> (int, int)`, `fn g(n: int) -> (int):
    return n
`},
		{`a.sa:2:12: syntax: expected an expression, found ")"`, `fn g(n: int) -> int:
    return ()
`},
		{`a.sa:1:18: duplicate: n is a parameter, so what g gives needs another name`, `fn g(n: int) -> (n: int, m: int):
    ensure n == m
    return (n, n)
`},
		{`a.sa:1:26: duplicate: k is given twice`, `fn g(n: int) -> (k: int, k: int):
    return (n, n)
`},
		{`a.sa:2:16: type: expected int, found bool`, `fn g(n: int) -> (int, int):
    return (n, true)
`},
		{`a.sa:2:12: type: expected (int, int), found (int, int, int)`, `fn g(n: int) -> (int, int):
    return (n, n, n)
`},
		{`a.sa:3:16: type: this gives 3 values, and there are 2 names for them`, `fn g(n: int) -> int:
    proof:
        a, b = (n, n, n)
        assert a == b
    return n
`},
		{`a.sa:1:22: syntax: several types in brackets are for what a function gives; what is kept together gets a type with named fields`, `fn g(n: int) -> List[(int, int)]:
    return []
`},
		{`a.sa:3:5: ended-view: this returns a view of a, whose memory is freed here; return a copy made with clone()`, `fn g(x: Bytes) -> (view Bytes, int):
    a = x.clone()
    return (a[:1], 1)
`},
		{`a.sa:2:16: moved: x was moved`, `fn g(take x: Bytes) -> (Bytes, Bytes):
    return (x, x)
`},
		{`a.sa:6:16: moved: a was moved`, `fn h(take x: Bytes) -> (Bytes, int):
    return (x, 1)
fn g(n: int) -> int:
    a, _ = h("a")
    b = a
    return len(a) + len(b)
`},
		{`a.sa:3:14: type: this pattern is for 3 values at once, and it meets a value of the type (int, int)`, `fn g(n: int) -> int:
    match (n, n):
        case (1, 2, 3): return 1
        case _: return 2
`},
		{`a.sa:2:5: missing-case: the match does not cover (_, Some(_))`, `fn g(n: int) -> int:
    match (n, Some(n)):
        case (1, Some(_)): return 1
        case (_, None): return 2
`},
		{`a.sa:2:5: syntax: two names are for the ends of a channel, as in out, inbox = channel[int](16)`, `fn g(n: int) -> int:
    out, inbox, z = channel[int](3)
    return 1
`},
		{`a.sa:5:17: try: try hands a failure to the caller, so this function has to return an Option, but it returns (int, int); use match to deal with the failure here`, `fn g(n: int) -> int:
    x = (n, n) == (n, n)
    return 1 if x else 2
fn h(n: int) -> (int, int):
    low, high = try Some((n, n))
    return (low, high)
`},
		{`a.sa:3:5: unproved: cannot prove that a promise of halves (a.sa:2:18)`, `fn halves(n: int) -> (a: int, b: int):
    ensure a + b == n + 1
    return (n // 2, n - n // 2)
`},
	})
}

// Those who read what a module offers see the names of what a function gives
// beside the types of its impl.
func TestDocNamesResults(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"spec.sa": `fn cut(s: Bytes, at: int) -> (before: Bytes, behind: Bytes):
    require 0 <= at <= len(s)
    ensure before + behind == s and len(before) == at

fn first(s: Bytes) -> start: Bytes:
    ensure len(start) <= 1
`, "a.sa": `pub impl cut(s: Bytes, at: int) -> (view Bytes, view Bytes):
    return (s[:at], s[at:])

pub impl first(s: Bytes) -> view Bytes:
    return s[:1 if len(s) > 0 else 0]
`})
	r, err := Doc(dir, "")
	if err != nil || len(r.Diagnostics) > 0 {
		t.Fatal(err, r)
	}
	out := r.Exports[0].Text + r.Exports[1].Text
	for _, want := range []string{"-> (before: view Bytes, behind: view Bytes):", "-> start: view Bytes:"} {
		if !strings.Contains(out, want) {
			t.Errorf("%s is missing in\n%s", want, out)
		}
	}
}

// A case of a match behind a name leaves the function.
//
// [spec: results/leaves-from-a-case]
func TestReturnInACase(t *testing.T) {
	t.Parallel()
	runsAlike(t, `type Shape = Dot | Line(n: int) | Pair(a: Option[int], b: Bytes)

fn weight(s: Shape, k: int) -> int:
    n = match s:
        case Dot: return 0
        case Line(m) if m > 100: return 100
        case Line(m): m
        case Pair(Some(x), "a" | "b"): x // 2
        case Pair(None, _):
            return k
        case _: 7
    return n + 1

fn run(n: int) -> Bytes:
    ensure true

law weights(m: int, k: int):
    ensure weight(Dot, k) == 0 and weight(Line(m), k) == (100 if m > 100 else m + 1)
    ensure weight(Pair(Some(m), "b"), k) == m // 2 + 1 and weight(Pair(None, "b"), k) == k and weight(Pair(Some(m), ""), k) == 8
`, `impl run(n: int) -> Bytes:
    mut out: Bytes = []
    for s in [Dot, Line(n), Line(500), Pair(Some(3), "a"), Pair(Some(3), "c"), Pair(None, "a")]:
        out.append(f"{small(s)} ")
    out.append(first(Some("some"), "x"))
    out.append(first(None, "other"))
    out.append(show(tried(Some(6), Some(9))))
    out.append(show(tried(Some(4), Some(9))))
    out.append(show(tried(Some(4), None)))
    out.append(f"{loop([Some(1), Some(2), None, Some(4)])}")
    act(mut out, Some(8))
    act(mut out, None)
    return out

fn first(take o: Option[Bytes], take other: Bytes) -> Bytes:
    text = match take o:
        case Some(t): t
        case None: return other
    mut out = text.clone()
    out.append("!")
    return out

fn show(o: Option[int]) -> Bytes:
    return match o:
        case Some(n): f"{n}"
        case None: "none"

fn tried(o: Option[int], p: Option[int]) -> Option[int]:
    n = match o:
        case Some(x) if x > 5: return Some(try p)
        case Some(_): try p
        case None: return None
    return Some(n // 2)

fn act(mut out: Bytes, o: Option[int]):
    n = match o:
        case Some(m): m
        case None: return
    out.append(f"[{n}]")

fn loop(xs: List[Option[int]]) -> int:
    mut last = 0
    for x in xs:
        last = match x:
            case Some(y): y
            case None: return last
    return last

fn small(s: Shape) -> int:
    ensure result == weight(s, 12) or s is Line or s is Pair
    if s is Line and s.n > 1000:
        return 0
    if s is Pair and s.a is Some and not -100 < s.a.value < 100:
        return 0
    return weight(s, 12)

proof weights(m: int, k: int):
    pass
`, `0 8 100 2 8 12 some!other94none2[8]`)
	refusals(t, []refusal{
		{`a.sa:2:9: syntax: each case leaves the function, so nothing gives a value here; write the match without a name for its value`, `fn f(o: Option[int]) -> int:
    x = match o:
        case Some(_): return 1
        case None: return 2
    return x
`},
		{`a.sa:3:23: syntax: return stands ahead of the match already, so each case has the value alone`, `fn f(o: Option[int]) -> int:
    return match o:
        case Some(_): return 1
        case None: 2
`},
		{`a.sa:4:27: ghost: each case gives a value here, because a proof returns nothing to leave with`, `fn f(o: Option[int]):
    proof:
        x = match o:
            case Some(_): return
            case None: 2
        assert x == 2
`},
		{`a.sa:3:23: type: this function returns int`, `fn f(o: Option[int]) -> int:
    x = match o:
        case Some(_): return
        case None: 2
    return x
`},
		{`a.sa:4:27: type: expected int, found List[int]`, `fn f(o: Option[int]) -> int:
    x = match o:
        case Some(n): n
        case None: return "a"
    return x
`},
		{`a.sa:6:21: moved: a was moved`, `fn f(o: Option[int], take a: Bytes) -> Bytes:
    x = match o:
        case Some(n): n
        case None: return a
    b = a
    return f"{x}{b}{a}"
`},
	})
	t.Run("a name that means two things", func(t *testing.T) {
		settles(t, map[string]string{"spec.sa": `fn f(n: int, o: Option[int]) -> int:
    x = match o:
        case Some(n): n
        case None: return 0
    return x + n
`}, "duplicate", "n is already in scope")
	})
}

// What takes a function in its promise can keep it.
func TestImplKeepsAFunction(t *testing.T) {
	t.Parallel()
	const spec = `pub type Request(path: Bytes)

pub interface Handler:
    fn call(self, r: Request) -> Bytes

pub type Page(run: fn(Request) -> Bytes) implements Handler:
    fn call(self, r: Request) -> Bytes:
        return self.run(r)

fn page(f: fn(Request) -> Bytes) -> Handler:
    return Page(f)

fn plain(f: fn(Request) -> Bytes) -> Page:
    return Page(f)

fn both(f: fn(Request) -> Bytes, n: int) -> Page:
    ensure n > 3 implies result.run == f

law same(f: fn(Request) -> Bytes, r: Request):
    ensure plain(f).run(r) == f(r)

fn run(n: int) -> Bytes:
    ensure true
`
	const code = `pub impl plain(take f: fn(Request) -> Bytes) -> Page:
    return Page(f)

proof same(f: fn(Request) -> Bytes, r: Request):
    pass

pub impl both(take f: fn(Request) -> Bytes, n: int) -> Page:
    return Page(f)

pub impl page(take f: fn(Request) -> Bytes) -> Handler:
    return Page(f)

fn about(r: Request) -> Bytes:
    return f"about {r.path}"

impl run(n: int) -> Bytes:
    h = page(about)
    return h.call(Request("x"))
`
	runsAlike(t, spec, code, "about x")
	t.Run("only lent", func(t *testing.T) {
		settles(t, map[string]string{"spec.sa": spec, "a.sa": strings.Replace(code, "impl plain(take f", "impl plain(f", 1)}, "type", "f is a function that is only lent here, so nothing can keep it; write take before the parameter")
	})
}

func TestParametersWithoutAName(t *testing.T) {
	t.Parallel()
	runsAlike(t, "fn run(n: int) -> int:\n    ensure result == n\n", `use std.time

impl run(n: int) -> int:
    return third(1, 2, n)

fn third(_: int, _: int, n: int) -> int:
    ensure result == n
    _, inbox = channel[int](3)
    _ = second(1, n)
    for _ in range(2):
        _ = inbox.receive(time.millisecond)
    return n

fn second(_: int, n: int) -> int:
    return n
`, "7")
	refusals(t, []refusal{
		{"_ stands for a value that nothing reads; give the value a name", "fn f(_: int) -> int:\n    return _ + 1\n"},
	})
}

// An impl of a type for any type names what it is for.
func TestImplWithoutTypeParameters(t *testing.T) {
	t.Parallel()
	refusals(t, []refusal{
		{"a.sa:5:1: type: an impl has the type parameters of its type: write impl Bag[T]", `type Bag[T](xs: List[T]):
    fn count(self) -> int:
        return len(self.xs)

impl Bag:
    impl count(self) -> int:
        return len(self.xs)

fn f(b: Bag[int]) -> int:
    return b.count()
`},
		{"a.sa:5:1: type: an impl has the type parameters of its type: write impl Bag", `type Bag(xs: List[int]):
    fn count(self) -> int:
        return len(self.xs)

impl Bag[T]:
    impl count(self) -> int:
        return len(self.xs)
`},
	})
}
