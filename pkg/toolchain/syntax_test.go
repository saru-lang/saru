package toolchain

import (
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// refusedFor expects a message about files, with a code and a part of its text.
func refusedFor(t *testing.T, files map[string]string, code, says string) {
	t.Helper()
	r := check(t, files)
	if len(r.Diagnostics) == 0 {
		t.Fatal("accepted")
	}
	if !slices.ContainsFunc(r.Diagnostics, func(d *core.Diagnostic) bool { return d.Code == code && strings.Contains(d.Message, says) }) {
		t.Fatalf("got %v, not %s: %s", r.Diagnostics, code, says)
	}
}

// accepted expects that all is proved.
func accepted(t *testing.T, files map[string]string) {
	t.Helper()
	for _, d := range check(t, files).Diagnostics {
		t.Errorf("%s\n%s", d, d.Goal)
	}
}

func TestNamesThatNothingReads(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct{ code, says string }{
		"a misspelled name": {`fn f() -> int:
    mut total = 0
    for i in range(3):
        totl = total + i
    return total`, "a.sa:4:9: unread: nothing reads totl"},
		"only written":        {"fn f():\n    mut n = 0\n    n = 5", "a.sa:2:9: unread: nothing reads n"},
		"only added to":       {"fn f():\n    mut n = 0\n    n += 5", "nothing reads n"},
		"a name of a pattern": {"fn f(x: Option[int]) -> int:\n    match x:\n        case Some(n):\n            return 1\n        case None:\n            return 0", "nothing reads n"},
		"a name of a loop":    {"fn f():\n    for i in range(3):\n        pass", "nothing reads i"},
		"within a proof":      {"fn f():\n    proof:\n        x = 3", "nothing reads x"},
	} {
		t.Run(name, func(t *testing.T) {
			if d := check(t, map[string]string{"a.sa": c.code + "\n"}).Diagnostics; len(d) != 1 || !strings.Contains(d[0].Error(), c.says) {
				t.Errorf("%v, not %q", d, c.says)
			}
		})
	}
	if d := check(t, map[string]string{"a.sa": "fn f():\n    a = 1\n    b = 2\n"}).Diagnostics; len(d) != 2 || !strings.Contains(d[0].Error(), "nothing reads a") || !strings.Contains(d[1].Error(), "nothing reads b") {
		t.Errorf("two names: %v", d)
	}
	refusedFor(t, map[string]string{"spec.sa": "fn f(x: int) -> int:\n    y = x\n    return x\n", "a.sa": "impl f(x: int) -> int:\n    return x\n"}, "unread", "nothing reads y")
	refusedFor(t, map[string]string{"spec.sa": "law f(x: int):\n    y = x\n    ensure x == x\n", "a.sa": "proof f(x: int):\n    pass\n"}, "unread", "nothing reads y")
	accepted(t, map[string]string{"a.sa": `fn made(n: int) -> List[int]:
    ensure len(result) == 3
    mut out: List[int] = []
    for i in range(3):
        invariant len(out) == i
        before = len(out)
        proof:
            assert before == i
        for _ in range(2):
            for _ in range(2):
                pass
        out.push(n)
    return out
fn f(x: Option[int]) -> int:
    _ = made(1)
    _: List[int] = []
    match x:
        case Some(_):
            return 1
        case None:
            return 0
`})
}

func TestNamesEndWithTheirBlock(t *testing.T) {
	t.Parallel()
	const body = ":\n    if n > 0:\n        x = 1\n    else:\n        x = 2\n    return x\n"
	refusedFor(t, map[string]string{"spec.sa": "fn f(n: int) -> int" + body}, "unknown-name", "ends with it")
	const other = ":\n    if n > 0:\n        x = 1\n        if x > n:\n            return x\n    return x\n"
	refusedFor(t, map[string]string{"spec.sa": "fn f(n: int) -> int" + other}, "unknown-name", "ends with it")
	refusedFor(t, map[string]string{"a.sa": "fn f(n: int) -> int" + other}, "unknown-name", "ends with it")
	const chosen = ":\n    x = 1 if n > 0 else 2\n    if n > 3:\n        y = x + 1\n        if y > n:\n            return y\n    y = 7\n    return x + y\n"
	accepted(t, map[string]string{"spec.sa": "fn f(n: int) -> int" + chosen, "a.sa": "fn g(n: int) -> int" + chosen})
}

func TestTryWithAnotherFailure(t *testing.T) {
	t.Parallel()
	const spec = problems + `
type Wrong = Nowhere | Because(why: Problem)

fn both(xs: List[int]) -> Result[int, Wrong]:
    x = try head(xs) else Err(Nowhere)
    y = try small(x) else why: Err(Because(why))
    return Ok(y)

fn asked(x: int) -> Option[int]:
    return Some(try small(x) else None)

fn plain(xs: List[int]) -> int:
    ensure result == (xs[0] if len(xs) > 0 else -1)

fn chosen(x: int) -> Result[int, Problem]:
    return Ok(x) if x > 0 else small(try small(x) else Err(Missing))

law tells(xs: List[int]):
    require len(xs) > 0 and xs[0] == 12
    ensure both(xs) == Err(Because(TooBig(3))) and both([]) == Err(Nowhere) and asked(12) == None and asked(3) == Some(3)
`
	const code = `
impl both(xs: List[int]) -> Result[int, Wrong]:
    x = try head(xs) else Err(Nowhere)
    return Ok(
        try small(x)
            else why: Err(Because(why))
    )

impl plain(xs: List[int]) -> int:
    return try head(xs) else -1

proof tells(xs: List[int]):
    pass

fn over(xs: List[int]) -> int:
    ensure result == (0 if len(xs) == 0 else 1 if xs[0] > 9 or xs[0] < -99 else xs[0])
    x = try head(xs) else 0
    if x > 9:
        return 1
    return (try small(try head(xs) else 0) else _: 1) if len(xs) > 0 else 0
`
	accepted(t, map[string]string{"spec.sa": spec, "a.sa": code})
	for says, body := range map[string]string{
		"which does not say why it fails": "x = try head([1]) else why: Err(Because(why))\n    return Ok(x)",
		"expected":                        "x = try head([1]) else Some(1)\n    return Ok(x)",
		"nothing reads why":               "x = try small(1) else why: Err(Nowhere)\n    return Ok(x)",
	} {
		r := check(t, map[string]string{"spec.sa": spec, "a.sa": code + "fn f() -> Result[int, Wrong]:\n    " + body + "\n"})
		if len(r.Diagnostics) == 0 || !strings.Contains(strings.Join(texts(r), " "), says) {
			t.Errorf("%v, not %q", r.Diagnostics, says)
		}
	}
}

func texts(r *Result) (out []string) {
	for _, d := range r.Diagnostics {
		out = append(out, d.Error())
	}
	return out
}

func TestArgumentsWithNames(t *testing.T) {
	t.Parallel()
	const spec = `type Order(customer: int, items: int, paid: bool)
type Shape = Dot | Box(wide: int, high: int)

fn area(wide: int, high: int) -> int:
    require 0 <= wide < 1000 and 0 <= high < 1000
    ensure result == wide * high

fn least(a: int, b: int) -> int:
    return a if a < b else b

law named(x: int):
    ensure least(b = 3, a = x) == least(x, 3)
    ensure Order(1, paid = true, items = x) == Order(1, x, true)
`
	const code = `impl area(w: int, h: int) -> int:
    return w * h
proof named(x: int):
    pass
lemma both(x: int, y: int):
    ensure least(x, y) == least(b = x, a = y)
type Pot(coins: int):
    fn holds(self, low: int, most: int) -> bool:
        ensure result == (low <= self.coins <= most)
        return low <= self.coins and self.coins <= most
fn within(p: Pot) -> bool:
    ensure result == (1 <= p.coins <= 5)
    return p.holds(most = 5, low = 1)
fn first[T: Clone](x: T, other: List[T]) -> int:
    ensure result == len(other)
    _ = x.clone()
    return len(other)
fn f() -> int:
    ensure result == 12
    proof:
        both(y = 2, x = 1)
    o = Order(1, 2, paid = false)
    b = Box(high = 3, wide = 2)
    n = first(other = [1, 2], x = 5)
    if not o.paid and b is Box and n == 2:
        return area(high = 6, wide = o.items)
    return area(3, high = 4)
`
	accepted(t, map[string]string{"spec.sa": spec, "a.sa": code})
	for call, want := range map[string]string{
		"least(1, c = 2)":            "least takes no c; it takes a, b",
		"least(1, a = 2)":            "a is given twice",
		"least(b = 2)":               "a is not given",
		"least(a = 1, 2)":            "comes before those with one",
		"least(a = 1, b = 2, a = 3)": "a is given twice",
		"len(xs = [1])":              `expected ")"`,
		"area(w = 1, h = 2)":         "area takes no w; it takes wide, high",
	} {
		r := check(t, map[string]string{"spec.sa": spec, "a.sa": code[:strings.Index(code, "lemma both")] + "fn g() -> int:\n    return " + call + "\n"})
		if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, want) {
			t.Errorf("%s: %v, not %q", call, r.Diagnostics, want)
		}
	}
}

func TestSmallThings(t *testing.T) {
	t.Parallel()
	const spec = `const kilo = 1_000
const mega = kilo * kilo
const mask = (1 << 8) - 1 | 0b1_0000_0000
const least = -kilo // 3
const half = 1.0 / 2.0
const quarter = -half * half

law values():
    ensure mega == 1000000 and mask == 511 and least == -334 and quarter == -0.25 and 0x1_f == 31

fn odds(n: int) -> int:
    require 0 <= n < 1000
    ensure 0 <= result <= n
`
	const code = `proof values():
    pass

impl odds(n: int) -> int:
    mut seen = 0
    for i in range(n):
        invariant 0 <= seen <= i
        if i % 2 == 0:
            continue
        seen += 1
    return seen

fn cut(n: int) -> int:
    ensure result == n // 10 % 7
    mut k = n
    k //= 10
    k %= 7
    return k

fn taken(xs: List[Option[int]]) -> int:
    ensure 0 <= result <= len(xs)
    mut n = 0
    mut i = 0
    while i < len(xs):
        invariant 0 <= n <= i <= len(xs)
        decreases len(xs) - i
        i += 1
        words = [i, i]
        if xs[i - 1] is not None:
            n += len(words) // 2
            continue
        n += 0
    return n
`
	accepted(t, map[string]string{"spec.sa": spec, "a.sa": code})
	for says, text := range map[string]string{
		"made from itself":                       "const a = b + 1\nconst b = a\n",
		"b is not declared":                      "const a = b\n",
		"the divisor is 0":                       "const a = 1 // (2 - 2)\n",
		"no loop here to break out of or to con": "fn f():\n    continue\n",
	} {
		if r := check(t, map[string]string{"a.sa": text}); len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, says) {
			t.Errorf("%v, not %q", r.Diagnostics, says)
		}
	}
	// A continue has to keep what stays true, and to come closer to the end.
	refusedFor(t, map[string]string{"a.sa": `fn f(n: int) -> int:
    require 0 <= n < 9
    mut i = 0
    while i < n:
        decreases n - i
        if i == 5:
            continue
        i += 1
    return i
`}, "unproved", "the loop ends")
	refusedFor(t, map[string]string{"a.sa": `fn f(n: int) -> int:
    require 0 <= n < 9
    mut k = 0
    for i in range(n):
        invariant k == i
        if i == 5:
            continue
        k += 1
    return k
`}, "unproved", "the invariant holds after an iteration")
	refusedFor(t, map[string]string{"a.sa": `fn eat(move xs: List[int]):
    pass
fn f(n: int, move xs: List[int]):
    for i in range(n):
        if i == 5:
            eat(xs)
            continue
        if i == 6:
            return
`}, "moved", "the code of the next round may need it")
}

// Code divides as promises do: it rounds down.
func TestDivisionRoundsDown(t *testing.T) {
	t.Parallel()
	const code = `fn put(mut out: bytes, n: int):
    out.append(n.format(10))
    out.push(' ')
fn by(n: int, d: int) -> int:
    require d > 0
    ensure result == n // d
    return n // d
fn rest(n: int, d: int) -> int:
    require d > 0
    ensure result == n % d and 0 <= result < d
    return n % d
fn least() -> int:
    return -9223372036854775807 - 1
fn all_(mut out: bytes, n: int):
    put(mut out, n // 2)
    put(mut out, n % 2)
    put(mut out, n // 7)
    put(mut out, n % 7)
    put(mut out, n >> 3)
    put(mut out, by(n, 5))
    put(mut out, rest(n, 5))
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    for i in range(len(s)):
        all_(mut out, i - 14)
    all_(mut out, least())
    put(mut out, least() // 1)
    return out
`
	numbers := []int64{}
	for i := range int64(16) {
		numbers = append(numbers, i-14)
	}
	var want strings.Builder
	put := func(n int64) { want.WriteString(strconv.FormatInt(n, 10) + " ") }
	floor := func(n, d int64) (int64, int64) {
		q, r := n/d, n%d
		if r < 0 {
			q, r = q-1, r+d
		}
		return q, r
	}
	for _, n := range append(numbers, -1<<63) {
		for _, d := range []int64{2, 7, 8, 5} {
			q, r := floor(n, d)
			if put(q); d != 8 {
				put(r)
			}
		}
	}
	put(-1 << 63)
	alike(t, code, []byte("0123456789abcdef"), []byte(want.String()))
}

func TestModulesWithAnotherName(t *testing.T) {
	t.Parallel()
	refusedFor(t, map[string]string{"a.sa": "use a::url\nuse std::net::url\n"}, "duplicate", "use std::net::url as other")
	const hidden = "fn g(path: bytes) -> bytes:\n    ensure true\n    return path.clean(path)\n"
	refusedFor(t, map[string]string{"a.sa": "use std::path\n" + hidden}, "unknown-name", "path is a value here, which stands ahead of the module std::path")
	refusedFor(t, map[string]string{"a.sa": hidden}, "unknown-name", "there is no fn named bytes.clean")
	accepted(t, map[string]string{
		"spec.sa":         "use std::net::url as address\nuse std::template\nuse a::tools\nuse b::tools as more\nfn f(x: int) -> int:\n    return tools.up(more.up(x)) + more.most\n",
		"a/tools/spec.sa": "fn up(x: int) -> int:\n    return x\n",
		"b/tools/spec.sa": "pub const most = 3\npub type T(x: int)\nfn up(x: int) -> int:\n    return 0 * x\n",
		"a/tools/a.sa":    "pub impl up(x: int) -> int\n",
		"b/tools/a.sa":    "pub impl up(x: int) -> int\n",
		"a.sa":            "use b::tools as more\nfn g() -> more.T:\n    return more.T(more.most)\n",
	})
}

// Words that meant something once, or do in other languages, are refused with
// what stands in their place.
func TestOldWordsNameTheNewOnes(t *testing.T) {
	t.Parallel()
	const box = "type Box(n: int)\n"
	for _, c := range []struct{ name, spec, code, says string }{
		{"struct", box, "struct Box:\n    n: int\n", "write impl NAME:"},
		{"what a type stands for", "type Box = List[int]\n", "impl Box:\n    items: List[int]\n    self = self.items\n", "write represents"},
		{"private", "private fn f() -> int:\n    return 1\n", "", "a name without pub"},
		{"parallel", "", "fn f(xs: List[int]) -> List[int]:\n    return [parallel x + 1 for x in xs]\n", "mapParallel"},
		{"a proof of no law", "", "proof f():\n    ensure 1 == 1\n    pass\n", "write lemma f"},
		{"a lemma of a law", "law f():\n    ensure 1 == 1\n", "lemma f():\n    pass\n", "write proof f"},
		{"Nothing", "", "fn f() -> Option[Nothing]:\n    return None\n", "Void"},
		{"Task", "", "fn f(t: Task[int]) -> int:\n    return 1\n", "write Coroutine"},
		{"start", "", "fn g() -> int:\n    return 1\n\nfn f() -> int:\n    t = start g()\n    return t.wait()\n", "write spawn"},
		{"own", "", "fn f(xs: view List[int]) -> List[int]:\n    return xs.own()\n", "clone gives"},
		{"twin", "", "fn f(xs: List[int]) -> List[int]:\n    return xs.twin()\n", "clone gives"},
		{"an interface of a type", "interface Sized:\n    fn sizeOf(self) -> int\n\ntype Box(n: int): Sized\n", "", "implements"},
		{"a parameter named result", "", "fn f(result: int) -> int:\n    return result\n", "result is what f gives"},
	} {
		t.Run(c.name, func(t *testing.T) {
			files := map[string]string{"spec.sa": c.spec}
			if c.code != "" {
				files["a.sa"] = c.code
			}
			r := check(t, files)
			if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c.says) {
				t.Errorf("got %v, which does not say %q", r.Diagnostics, c.says)
			}
		})
	}
}

// Words that mean something in one place only are names everywhere else.
func TestWordsThatCanBeNames(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"a.sa": `type Range(from: int, as: int, extern: int)

fn total(sum: int, size: int, set: int, hash: int) -> int:
    require all(0 <= x < 100 for x in [sum, size, set, hash])
    ensure result == sum + size + set + hash
    slow = sum + size
    directly = set + hash
    return slow + directly

fn width(r: Range, as: int) -> int:
    require 0 <= r.from <= r.as < 100 and 0 <= as < 100
    from = r.from
    return r.as - from + as

fn take(take: int) -> int:
    require 0 <= take < 100
    match take:
        case 1: return take
        case _: return take + 1

fn push(mut result: List[int], x: int):
    ensure result == old(result) + [x]
    result.push(x)
`})
	if !r.OK {
		t.Error(r.Diagnostics)
	}
}
