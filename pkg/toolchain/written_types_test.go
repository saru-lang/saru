package toolchain

import "testing"

// A type that is written down is the one that counts, also where the value that a variable
// begins with has a smaller one. Each function here needs the room that its text asks for,
// so with the type of the value it is refused.
func TestWrittenTypesCount(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `
fn name(x: int) -> int:
    require 0 <= x < 256
    ensure result == x + 1000

fn part(xs: List[int]) -> int:
    require len(xs) > 0 and all(0 <= x < 256 for x in xs)
    ensure result == xs[0] * 300000

fn chosen(x: int, y: int) -> int:
    require 0 <= x < 256 and 0 <= y < 256
    ensure result == (x if x < y else y) + 70000

fn repeated(n: int) -> int:
    require 0 < n < 100
    ensure result == 5

fn listed(xs: List[int]) -> int:
    require len(xs) > 0 and all(0 <= x < 256 for x in xs)
    ensure result == 70000

fn field(x: int) -> int:
    require 0 <= x < 256
    ensure result == x + 1000

fn made(xs: List[int]) -> int:
    ensure result == 70000
`, "a.sa": `
type Held(n: int)

impl name(x: u8) -> int:
    mut out: int = x
    out += 1000
    return out

impl part(xs: List[u16]) -> int:
    mut out: int = xs[0]
    out *= 300000
    return out

impl chosen(x: u8, y: u8) -> int:
    mut out: int = x if x < y else y
    out += 70000
    return out

impl repeated(n: int) -> int:
    mut out: List[u64] = [0].repeat(n)
    out[0] = 0xffffffffffffffff
    return out[0] - 0xfffffffffffffffa

impl listed(xs: List[u16]) -> int:
    mut out: List[int] = [xs[0]]
    out[0] = 70000
    return out[0]

impl field(x: u8) -> int:
    mut held = Held(x)
    held.n += 1000
    return held.n

impl made(xs: List[int]) -> int:
    first: u8 = 7
    mut out: List[int] = [first for _ in range(3)]
    out[1] = 70000
    return out[1]
`})
	for _, d := range r.Diagnostics {
		t.Errorf("%s\n goal %s", d, d.Goal)
	}
}
