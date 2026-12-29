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
