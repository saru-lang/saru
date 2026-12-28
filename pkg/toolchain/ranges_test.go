package toolchain

import (
	"strings"
	"testing"
)

const lines = `
type Line(price: int, count: int):
    invariant 0 <= self.price <= 1000000 and 0 <= self.count <= 1000
`

// A loop that adds up what has a limit needs no invariant about its range.
func TestRangesOfLoopsAreFound(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, spec, code string }{
		{"a list whose type has limits", `
fn f(xs: List[Line]) -> int:
    require len(xs) <= 1000000
    ensure result == sum(x.price * x.count for x in xs)
`, `
impl f(xs: List[Line]) -> int:
    mut n = 0
    for i, x in xs:
        invariant n == sum(y.price * y.count for y in xs[:i])
        n += x.price * x.count
    return n
`},
		{"a require with limits, and the exact end", `
fn f(xs: List[int]) -> int:
    require len(xs) <= 1000 and all(-7 <= x <= 5 for x in xs)
    ensure -7000 <= result <= 5000
`, `
impl f(xs: List[int]) -> int:
    mut n = 0
    for x in xs:
        n += x
    return n
`},
		{"a range that does not begin at 0", `
fn f(a: int, b: int, by: int) -> int:
    require 0 <= a <= b <= 1000000 and 0 <= by <= 1000000
    ensure 5 <= result <= 5 + (b - a) * 1000000
`, `
impl f(a: int, b: int, by: int) -> int:
    mut n = 5
    for _ in range(a, b):
        n += by
    return n
`},
		{"taking away", `
fn f(stock: int, xs: List[Line]) -> int:
    require 0 <= stock <= 1000 and len(xs) <= 100
    ensure stock - 100000000000 <= result <= stock
`, `
impl f(stock: int, xs: List[Line]) -> int:
    mut n = stock
    for x in xs:
        n -= x.price * x.count
    return n
`},
		{"a loop in a loop", `
fn f(rows: List[List[int]]) -> int:
    require len(rows) <= 1000 and all(len(r) <= 1000 for r in rows)
    require all(all(0 <= x <= 1000000 for x in r) for r in rows)
    ensure 0 <= result <= 1000000000000
`, `
impl f(rows: List[List[int]]) -> int:
    mut n = 0
    for r in rows:
        for x in r:
            n += x
    return n
`},
		{"break and continue", `
fn f(xs: List[int]) -> int:
    require len(xs) <= 1000 and all(0 <= x <= 9 for x in xs)
    ensure 0 <= result <= 18000
`, `
impl f(xs: List[int]) -> int:
    mut n = 0
    for x in xs:
        if x == 3:
            continue
        if n > 100:
            break
        n += x
        if x == 4:
            continue
        n += x
    return n
`},
		{"while with two sums", `
fn f(n: int, by: int) -> int:
    require 0 <= n <= 1000 and 0 <= by <= 1000
    ensure result <= 1000000
`, `
impl f(n: int, by: int) -> int:
    mut up = 0
    mut down = 0
    mut i = n
    while i > 0:
        decreases i
        i -= 1
        up += by
        down -= by
    return up if down < 0 else down
`},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": lines + c.spec, "a.sa": c.code}
			for _, d := range check(t, files).Diagnostics {
				t.Errorf("%s\n goal %s\n facts %s", d, d.Goal, strings.Join(d.Facts, "\n  "))
			}
			if again := check(t, files); again.Reused != again.Proved {
				t.Errorf("another check proves %d claims anew", again.Proved-again.Reused)
			}
		})
	}
}

// What was noted of a function holds for the version of it that was checked. One
// with another loop is searched again.
func TestRangesOfLoopsAreFoundAgain(t *testing.T) {
	t.Parallel()
	const spec = `
fn f(xs: List[int]) -> int:
    require len(xs) <= 1000 and all(0 <= x <= 5 for x in xs)
    ensure result >= 0
`
	const first = `
impl f(xs: List[int]) -> int:
    mut n = 0
    for x in xs:
        n += x
`
	const second = `
    mut m = n
    for x in xs:
        m += x * 3
`
	for _, code := range []string{first + "    return n\n", first + second + "    return m\n", first + "    return n + n\n"} {
		for _, d := range check(t, map[string]string{"spec.sa": spec, "a.sa": code}).Diagnostics {
			t.Errorf("%s\n%s", d, code)
		}
	}
}

// Where a limit does not suffice, the message says which one is missing.
func TestRangesOfLoopsThatAreTooLarge(t *testing.T) {
	t.Parallel()
	const sum = `
impl f(xs: List[Line]) -> int:
    mut n = 0
    for i, x in xs:
        invariant n == sum(y.price * y.count for y in xs[:i])
        n += x.price * x.count
    return n
`
	for _, c := range []struct{ name, spec, code, want string }{
		{"no limit for the length", `
fn f(xs: List[Line]) -> int:
    ensure result == sum(x.price * x.count for x in xs)
`, sum, "n grows by up to 1000000000 in a round of the loop in line 4, so a require has to limit len(xs) to 9223372036 at most"},
		{"one more than fits", `
fn f(xs: List[Line]) -> int:
    require len(xs) <= 9223372037
    ensure result == sum(x.price * x.count for x in xs)
`, sum, "a require has to limit len(xs) to 9223372036 at most"},
		{"no limit for a part", `
fn f(xs: List[int]) -> int:
    require len(xs) <= 1000 and all(0 <= x for x in xs)
    ensure result >= 0
`, `
impl f(xs: List[int]) -> int:
    mut n = 0
    for x in xs:
        n += x
    return n
`, "nothing limits how much n grows in a round of the loop in line 4, so a require or an invariant of a type has to limit the parts"},
		{"taking away", `
fn f(xs: List[Line]) -> int:
    ensure result <= 0
`, `
impl f(xs: List[Line]) -> int:
    mut n = 0
    for x in xs:
        n -= x.price * x.count
    return n
`, "n falls by up to 1000000000 in a round of the loop in line 4, so a require has to limit len(xs) to 9223372036 at most"},
		{"the loop around", `
fn f(n: int, xs: List[Line]) -> int:
    require 0 <= n and len(xs) <= 1000
    ensure result >= 0
`, `
impl f(n: int, xs: List[Line]) -> int:
    mut s = 0
    for _ in range(n):
        for x in xs:
            s += x.price * x.count
    return s
`, "s grows by up to 1000000000000 in a round of the loop in line 4, so a require has to limit n to 9223372 at most"},
		{"counting down", `
fn f(n: int) -> int:
    require n <= 40
    decreases n
    return 1 if n <= 0 else 2 * f(n - 1)
`, `
impl f(n: int) -> int:
    mut out = 1
    mut left = n
    while left > 0:
        invariant left <= n and f(n) == out * f(left)
        decreases left
        out = out * 2
        left -= 1
    return out
`, "cannot prove that the result fits in int"},
		{"no end", `
fn f(n: int) -> int:
    ensure false
`, `
impl f(n: int) -> int:
    mut s = 0
    inbox = open(n)
    for x in inbox:
        s += x % 9
    return s

fn open(n: int) -> Receiver[int]:
    _, inbox = Channel[int].new(1)
    return inbox
`, "nothing counts the rounds of the loop in line 5, so an invariant has to limit s"},
		{"a promise that is too narrow by one", `
fn f(xs: List[int]) -> int:
    require len(xs) <= 1000 and all(0 <= x <= 5 for x in xs)
    ensure result <= 4999
`, `
impl f(xs: List[int]) -> int:
    mut n = 0
    for x in xs:
        n += x
    return n
`, "a check of spec f"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": lines + c.spec, "a.sa": c.code})
			for _, d := range r.Diagnostics {
				if strings.Contains(d.Message, c.want) {
					return
				}
			}
			t.Errorf("no message says %q: %v", c.want, r.Diagnostics)
		})
	}
}
