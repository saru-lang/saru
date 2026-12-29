package toolchain

import (
	"fmt"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// allOfFields does with a record what can be done with one, and CASES has the other cases if
// it is one of several.
const allOfFields = `
impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    n = len(xs)
    mut one = made(n * 37 % 256, xs.clone(), 0.5, n + 1000)
    see(one, mut out)
    two = one.clone()
    see(two, mut out)
    take(two, mut out)
    maybe = Some(one.clone())
    match maybe:
        case Some(Row(_, list, _, _)):
            out.push(len(list))
        case _:
            out.push(-2)
    many = [one.clone(), made(n * 37 % 256, xs.clone(), 0.5, n + 1000)]
    for t in many:
        see(t, mut out)
    shared = Shared.new(one.clone())
    also = shared.clone()
    see(also.value, mut out)
    out.push(tried(one, fn(t) = longOf(t) + n))
    kept = keep(one.clone())
    out.append(kept(n))
    first, second = (one.clone(), n)
    see(first, mut out)
    out.push(second)
    OTHERS
    return out

fn made(small: int, move list: List[int], real: f64, number: int) -> T:
    return Row(small % 256, list, real, number)

fn change(mut list: List[int], mut number: int):
    list.push(number)
    number += 1

fn see(t: T, mut out: List[int]):
    match t:
        case Row(small, list, real, number):
            out.push(small)
            out.append(list)
            out.push(f64.bits(real) % 1000003)
            out.push(number)CASES out.push(y)

fn take(move t: T, mut out: List[int]):
    match move t:
        case Row(_, list, _, _):
            mine = list
            out.push(len(mine))
            out.append(mine)CASES out.push(y)

fn longOf(t: T) -> int:
    match t:
        case Row(_, list, _, _):
            return len(list)CASES return y

fn tried(t: T, count: fn(T) -> int) -> int:
    return count(t)

fn keep(move t: T) -> fn(int) -> List[int]:
    return fn(k) = [longOf(t), k]
`

// What exists only in proofs is not there when a program runs, so the fields and parameters
// behind it stand in other places than the text says. All that goes by the place is done with
// ghosts in front, in between and at the end, of records and of cases.
func TestGhostsTakeNoPlace(t *testing.T) {
	t.Parallel()
	record := "type Row(small: u8, list: List[int], real: f64, number: int) implements Clone\n" + strings.NewReplacer(
		"-> T:", "-> Row:", ": T", ": Row", "fn(T)", "fn(Row)", "CASES out.push(y)", "", "CASES return y", "", "OTHERS", `change(mut one.list, mut one.number)
    one.small = 77
    one.real = one.real + 1.0
    see(one, mut out)
    out.push(one.small + one.number + len(one.list))
    part: view List[int] = one.list[:1]
    out.push(len(part))
    was = one.list.replace([4, 4])
    out.append(was)
    out.push(1 if one.list == [4, 4] else 0)
    more = one.clone().with(number = 12, list = [6])
    see(more, mut out)
    see(one, mut out)`).Replace(allOfFields)
	other := "\n        case Other(y, _):\n           %s\n        case Without:\n           %s"
	cased := "type T = Without | Row(small: u8, list: List[int], real: f64, number: int) | Other(n: int, xs: List[int]) implements Clone\n" + strings.NewReplacer(
		"CASES out.push(y)", fmt.Sprintf(other, " out.push(y)", " out.push(-1)"), "CASES return y", fmt.Sprintf(other, " return y", " return -1"),
		"OTHERS", "for t in [Other(3, [4]), Without]:\n        see(t, mut out)\n        out.push(longOf(t))").Replace(allOfFields)
	for name, code := range map[string]string{"a record": record, "a case": cased} {
		for at := range 5 {
			for i, kind := range []string{"int", "List[int]", "f64", "bytes"} {
				t.Run(fmt.Sprintf("%s, %s at %d", name, kind, at), func(t *testing.T) {
					t.Parallel()
					code := withGhost(code, "Row", at, kind)
					if i%2 == 0 { // and one more
						code = withGhost(code, "Row", 4-at, "List[int]")
					}
					if name == "a case" {
						code = withGhost(code, "Other", at%3, kind)
					}
					for _, f := range []string{"made", "change", "see", "take", "tried", "keep"} {
						code = withGhost(code, f, (at+i)%5, kind)
					}
					c, err := compared(code, [][]int64{nil, {5}, {200, -7, 13}, {1, 2, 3, 4, 5, 6, 7, 8, 9}})
					if err != nil {
						t.Fatalf("%v\n%s", err, code)
					}
					if n, xs, wrong, err := c.differs(t.TempDir(), tested(t), nil); err != nil || wrong != "" || n != 4 {
						t.Errorf("%d inputs of 4 ran: %v; for %v %s\n%s", n, err, xs, wrong, code)
					}
				})
			}
		}
	}
}

// The same holds where something else than the type or the function itself counts.
func TestGhostsElsewhere(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"generic": `
type Box[T](ghost seen: T, value: T, ghost every: List[T], n: int)

fn unpacked[T](move b: Box[T]) -> T:
    match move b:
        case Box(_, value, _, _):
            return value

impl f(_: int) -> int:
    a = unpacked(Box([1], [2, 3], [[4]], 5))
    b = unpacked(Box(1, 7, [2], 3))
    return 0 if len(a) == 2 and b == 7 else 1
`,
		"face": `
interface Sized:
    fn size(self, ghost why: int, more: int) -> int:
        ensure true

type A(ghost g: int, xs: List[int]) implements Sized
type B(n: int) implements Sized

impl A:
    fn size(self, ghost why: int, more: int) -> int:
        return len(self.xs) % 100 + more % 100

impl B:
    fn size(self, ghost why: int, more: int) -> int:
        return self.n % 1000 + more % 100

fn total[T: Sized](t: T) -> int:
    return t.size(9, 1)

impl f(_: int) -> int:
    some: List[Sized] = [A(3, [1, 2]), B(5)]
    mut sum = 0
    for s in some:
        sum = (sum * 10 + s.size(1, 2) % 1000) % 1000
    return 0 if total(A(3, [1, 2])) == 3 and total(B(5)) == 6 and sum == 47 else 1
`,
		"spawned": `
type T(ghost seen: int, n: int, xs: List[int])

fn work(ghost why: int, move t: T, more: int) -> T:
    return T(8, t.n % 100 + more % 100, t.xs)

impl f(_: int) -> int:
    c = spawn work(1, T(2, 3, [4]), 5)
    match move c.wait():
        case T(_, n, xs):
            return 0 if n == 8 and len(xs) == 1 else 1
`,
		"mapped": `
type T(ghost seen: int, n: int, xs: List[int]) implements Clone

impl f(_: int) -> int:
    mut m: Map[int, T] = Map.new()
    m.put(1, T(2, 3, [4]))
    m.put(2, T(2, 5, [4, 5]))
    mut sum = 0
    for key, t in m:
        match t:
            case T(_, n, xs):
                sum = (sum * 10 + n + len(xs) + key) % 1000
    return 0 if sum == 59 else 1
`,
		"shared": `
type T(ghost seen: List[int], n: int, xs: List[int]) implements Clone

fn tried(n: int) -> Result[T, string]:
    return Ok(T([1], n, [n])) if n > 0 else Err("no")

impl f(_: int) -> int:
    mut s = Shared.new(T([1], 2, [3]))
    other = s.clone()
    s.value.n = 7
    s.value.xs.push(4)
    match tried(3):
        case Ok(T(_, n, xs)):
            return 0 if n == 3 and len(xs) == 1 and s.value.n == 7 and len(s.value.xs) == 2 and other.value.n == 2 else 1
        case Err(_):
            return 2
`,
		"default": `
fn added(ghost why: int, a: int, b: int = 5) -> int:
    return a % 100 + b % 100

impl f(_: int) -> int:
    return 0 if added(1, 2) == 7 and added(1, 2, 3) == 5 else 1
`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			exe := program(t, code, "fn f(n: int) -> int:\n    ensure true\n", "f")
			if out, err := output(t, exe, "1"); err != nil || strings.TrimSpace(out) != "0" {
				t.Errorf("%q, %v", out, err)
			}
		})
	}
}

// Code that runs cannot read what exists only in proofs, also not by a name that a pattern
// gives to it. A proof can.
func TestGhostsAreNotRead(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, code, refused string }{
		{"a case", "type T(ghost seen: int, n: int)\n\nimpl f(n: int) -> int:\n    match T(n, 2):\n        case T(seen, _):\n            return seen\n", "seen exists only in proofs"},
		{"a list", "type T(ghost seen: List[int], n: int)\n\nimpl f(n: int) -> int:\n    match T([n], 2):\n        case T(seen, _):\n            return len(seen)\n", "seen exists only in proofs"},
		{"one of several", "type T = No | Yes(ghost seen: int, n: int)\n\nimpl f(n: int) -> int:\n    t: T = Yes(n, 2)\n    match t:\n        case Yes(seen, _):\n            return seen\n        case No:\n            return 0\n", "seen exists only in proofs"},
		{"a condition", "type T(ghost seen: int, n: int)\n\nimpl f(n: int) -> int:\n    match T(n, 2):\n        case T(seen, m) if seen > 2:\n            return m\n        case T(_, m):\n            return m + 1\n", "seen exists only in proofs"},
		{"a number in a pattern", "type T(ghost seen: int, n: int)\n\nimpl f(n: int) -> int:\n    match T(n, 2):\n        case T(4, m):\n            return m\n        case T(_, m):\n            return m + 1\n", "code cannot choose a case by what it has"},
		{"a pattern in a pattern", "type T(ghost seen: Option[int], n: int)\n\nimpl f(n: int) -> int:\n    match T(None, n):\n        case T(Some(_), m):\n            return m\n        case T(None, _):\n            return 1\n", "code cannot choose a case by what it has"},
		{"a proof", "type T(ghost seen: int, n: int)\n\nimpl f(n: int) -> int:\n    match T(n, 2):\n        case T(seen, m):\n            assert seen == n\n            return m\n", ""},
	} {
		_, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": c.code, "spec.sa": "fn f(n: int) -> int:\n    ensure true\n"}, Shown: true}, std.Module)
		if c.refused == "" && d != nil || c.refused != "" && (d == nil || !strings.Contains(d.Message, c.refused)) {
			t.Errorf("%s: %v", c.name, d)
		}
	}
}
