package toolchain

import (
	"fmt"
	"testing"
)

// Small lists that a function keeps for itself are in its frame. Here some are
// made in every round, some move out on one way only, and some grow.
const homes = `use std.strconv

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

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    for i in range(100):
        out.append(strconv.intText(inner(i, i % 20)))
        out.push(' ')
        l = kept(i)
        out.append(strconv.intText(len(l)))
        out.push(' ')
        t = start far(i)
        out.append(strconv.intText(t.wait()))
        out.push('\n')
    return out
`

func TestSmallListsInTheFrame(t *testing.T) {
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
