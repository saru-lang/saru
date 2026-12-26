package toolchain

import (
	"fmt"
	"testing"
)

// Small lists that a function keeps for itself are in its frame. Here some are
// made in every round, some move out on one way only, and some grow.
const homes = `use std::strconv

fn swapped(mut l: view List[int], n: int):
    require len(l) == 4 and 0 <= n < 4
    ensure len(l) == 4
    l[n] = l[3 - n] & 0xffff

fn inner(n: int, depth: int) -> int:
    require 0 <= depth <= 20 and 0 <= n < 1000
    ensure 0 <= result <= 0xfffff
    decreases depth
    mut l = [n, n + 1, n + 2, n + 3]
    if depth > 0:
        l[1] = inner(n, depth - 1)
    swapped(mut l, n % 4)
    return (l[0] ^ l[1] ^ l[2] ^ l[3]) & 0xffff

fn kept(n: int) -> List[int]:
    require 0 <= n < 1000
    mut l = [n, 2, 3]
    if n % 3 == 0:
        return [7]
    if n % 3 == 1:
        l.push(n)
    return l

fn far(n: int) -> int:
    require 0 <= n < 1000
    ensure 0 <= result <= 0xffff
    mut l = [n, n, n, n]
    swapped(mut l, 1)
    return l[1] & 0xffff

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    for i in range(100):
        out.append(strconv.intText(inner(i, i % 20)))
        out.push(' ')
        l = kept(i)
        out.append(strconv.intText(len(l)))
        out.push(' ')
        t = spawn far(i)
        out.append(strconv.intText(t.wait()))
        out.push('\n')
    return out
`

func TestSmallListsInTheFrame(t *testing.T) {
	t.Parallel()
	var want []byte
	var inner func(n, depth int) int
	inner = func(n, depth int) int {
		l := [4]int{n, n + 1, n + 2, n + 3}
		if depth > 0 {
			l[1] = inner(n, depth-1)
		}
		l[n%4] = l[3-n%4] & 0xffff
		return (l[0] ^ l[1] ^ l[2] ^ l[3]) & 0xffff
	}
	for i := range 100 {
		want = fmt.Appendf(want, "%d %d %d\n", inner(i, i%20), []int{1, 4, 3}[i%3], i)
	}
	alike(t, homes, nil, want[:len(want)-1])
}

// A case that a loop makes again in every round lives in the frame, and what is
// read from it is what the same round wrote, not what was there before the loop.
// Found by TestRandomPrograms, seed 607822.
//
// [spec: building/optimizations-keep-the-meaning]
func TestHomeMadeAgainInALoop(t *testing.T) {
	t.Parallel()
	const code = `type Shape = Dot | Line(a: int, b: int)
fn byteAt(xs: bytes, i: int) -> int:
    return xs[i] if 0 <= i < len(xs) else -1
fn second(v: bytes) -> int:
    w = v.clone()
    return byteAt(w, 1)
fn line() -> Shape:
    return Line(33, second("key"))
impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut s: Shape = line()
    for _ in range(len(xs)):
        s = line()
    match s:
        case Dot:
            out.push(7)
        case Line(a, b):
            out.push(a - b)
    return out
`
	_, xs, wrong, err := differs(t.TempDir(), code, tested(t), nil, [][]int64{{168, 1}})
	if err != nil {
		t.Fatal(err)
	}
	if wrong != "" {
		t.Errorf("f(%v): %s", xs, wrong)
	}
}
