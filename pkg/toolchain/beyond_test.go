package toolchain

import (
	"strings"
	"testing"
)

// What a function without a body says with result == E is known of all values. What else it
// promises was shown by code only, which has none but those that fit in memory, so it is not
// known of others: each of the refused programs would prove something false with it.
func TestPromisesBeyondMemory(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		spec, code string
		refused    bool
	}{
		"one equation": {`fn some(n: int) -> int:
    ensure result == 3

law a(n: int):
    ensure some(n) == 3
`, `impl some(n: int) -> int:
    return 3

proof a(n: int):
    pass
`, false},
		"behind a require, beside another promise": {`fn half(n: int) -> int:
    require n >= 0
    ensure result == n // 2
    ensure result >= 0

law a(n: int):
    require n >= 0
    ensure half(n) * 2 <= n
`, `impl half(n: int) -> int:
    return n // 2

proof a(n: int):
    pass
`, false},
		"of lists": {`fn twice(xs: List[int]) -> List[int]:
    ensure result == xs + xs

law a(xs: List[int]):
    ensure len(twice(xs)) == 2 * len(xs)
`, `impl twice(xs: List[int]) -> List[int]:
    mut out = xs.clone()
    out.append(xs)
    return out

proof a(xs: List[int]):
    pass
`, false},
		"without its require": {`fn half(n: int) -> int:
    require n >= 0
    ensure result == n // 2

law a(n: int):
    ensure half(n) == n // 2
`, `impl half(n: int) -> int:
    return n // 2

proof a(n: int):
    pass
`, true},
		"a bound that no code breaks": {`fn some(n: int) -> int:
    ensure -0x8000000000000000 <= n < 0x8000000000000000
    ensure result == 3

law a(n: int):
    ensure 1 == 2
`, `impl some(n: int) -> int:
    return 3

proof a(n: int):
    assert some(0x8000000000000000) == 3
`, true},
		"two equations that differ beyond memory": {`fn some(n: int) -> int:
    ensure result == n
    ensure result == (n if -0x8000000000000000 <= n < 0x8000000000000000 else n + 1)

law a(n: int):
    ensure 1 == 2
`, `impl some(n: int) -> int:
    return n

proof a(n: int):
    k = 0x8000000000000000
    assert some(k) == k
    assert some(k) == k + 1
`, true},
		"an equation about itself": {`fn some(n: int) -> int:
    ensure result == (n if -0x8000000000000000 <= n < 0x8000000000000000 else result + 1)

law a(n: int):
    ensure 1 == 2
`, `impl some(n: int) -> int:
    return n

proof a(n: int):
    k = 0x8000000000000000
    assert some(k) == some(k) + 1
`, true},
		"two that rest on each other": {`fn one(n: int) -> int:
    ensure result == (n if -0x8000000000000000 <= n < 0x8000000000000000 else two(n) + 1)

fn two(n: int) -> int:
    ensure result == (n if -0x8000000000000000 <= n < 0x8000000000000000 else one(n) + 1)

law a(n: int):
    ensure 1 == 2
`, `impl one(n: int) -> int:
    return n

impl two(n: int) -> int:
    return n

proof a(n: int):
    k = 0x8000000000000000
    assert one(k) == two(k) + 1
`, true},
		"no equation": {`fn some(n: int) -> int:
    ensure result <= n

law a(n: int):
    ensure some(n) <= n
`, `impl some(n: int) -> int:
    return n

proof a(n: int):
    pass
`, true},
		"a result that would fit": {`fn some(n: int) -> int:
    ensure result == n

law a(n: int):
    ensure -0x8000000000000000 <= some(n) < 0x8000000000000000
`, `impl some(n: int) -> int:
    return n

proof a(n: int):
    pass
`, true},
		"a byte that is none": {`fn some(n: int) -> bytes:
    ensure result == [n if -0x8000000000000000 <= n < 0x8000000000000000 and 0 <= n < 256 else 0 if n < 0x8000000000000000 and n >= -0x8000000000000000 else 300]

law a(n: int):
    ensure 1 == 2
`, `impl some(n: int) -> bytes:
    return [n if 0 <= n < 256 else 0]

proof a(n: int):
    k = 0x8000000000000000
    assert some(k)[0] == 300
    assert 0 <= some(k)[0] < 256
`, true},
		"an invariant that is broken beyond memory": {`type Small(n: int):
    invariant -0x8000000000000000 <= self.n < 0x8000000000000000

fn some(n: int) -> Small:
    ensure result == Small(n)

law a(n: int):
    ensure 1 == 2
`, `impl some(n: int) -> Small:
    return Small(n)

proof a(n: int):
    k = 0x8000000000000000
    assert some(k).n == k
    assert some(k).n < k
`, true},
		"a length that would fit": {`fn some(xs: List[int]) -> List[int]:
    ensure result == xs

law a(xs: List[int]):
    ensure len(some(xs)) <= 0x7fffffffffffffff
`, `impl some(xs: List[int]) -> List[int]:
    return xs.clone()

proof a(xs: List[int]):
    pass
`, true},
		"an equation about itself in a function without a name": {`fn applied(change: fn(int) -> int, n: int) -> int:
    return change(n)

fn some(n: int) -> int:
    ensure result == (n if -0x8000000000000000 <= n < 0x8000000000000000 else applied(fn(x) = result + x, 1))

law a(n: int):
    ensure 1 == 2
`, `impl some(n: int) -> int:
    return n

proof a(n: int):
    k = 0x8000000000000000
    assert some(k) == applied(fn(x) = some(k) + x, 1)
    assert some(k) == some(k) + 1
`, true},
		"a number that is none": {`fn some(n: int) -> f64:
    ensure result == (0.0 if -0x8000000000000000 <= n < 0x8000000000000000 else 0.0 / 0.0)

law a(n: int):
    ensure 1 == 2
`, `impl some(n: int) -> f64:
    return 0.0

proof a(n: int):
    k = 0x8000000000000000
    nan = 0.0 / 0.0
    assert some(k) == nan
    assert not some(k) == nan
`, true},
		"a record that holds one": {`type Box(x: f64)

fn some(n: int) -> Box:
    ensure result == Box(0.0 if -0x8000000000000000 <= n < 0x8000000000000000 else 0.0 / 0.0)

law a(n: int):
    ensure 1 == 2
`, `impl some(n: int) -> Box:
    return Box(0.0)

proof a(n: int):
    k = 0x8000000000000000
    nan = 0.0 / 0.0
    assert some(k) == Box(nan)
    assert some(k).x == nan
    assert not some(k).x == nan
`, true},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ds := check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.code}).Diagnostics
			if c.refused != (len(ds) > 0) {
				t.Errorf("refused: %v, and not %v", ds, c.refused)
			}
		})
	}
}

// Where a promise is not known for this reason, a note says so, with the require that helps.
func TestNotesOnValuesBeyondMemory(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct{ spec, code, note string }{
		"a number": {`fn some(n: int) -> int:
    ensure result <= n

law a(n: int):
    ensure some(n) <= n
`, `impl some(n: int) -> int:
    return n

proof a(n: int):
    pass
`, "with require -0x8000000000000000 <= n < 0x8000000000000000 it is known here"},
		"a list": {"fn some(xs: List[int]) -> int:\n    ensure result >= 0\n\nlaw a(xs: List[int]):\n    ensure some(xs) >= 0\n", "impl some(xs: List[int]) -> int:\n    return len(xs)\n\nproof a(xs: List[int]):\n    pass\n", "what some says with return, or with ensure result == ..., is known of all"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ds := check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.code}).Diagnostics
			if len(ds) != 1 || !strings.Contains(ds[0].Note, c.note) {
				t.Fatalf("%v has no note %q", ds, c.note)
			}
		})
	}
}

// These were found by somebody who wrote a program and knew only the guide.
func TestMessagesSayWhatToWrite(t *testing.T) {
	t.Parallel()
	refusals(t, []refusal{
		{"lemma empty has no ensure line", "lemma empty(n: int):\n    require n > 0\n    assert n >= 1\n"},
		{"ensure comes ahead of the first step", "lemma late(order: List[int], p: int):\n    require 0 <= p < len(order)\n    assert p >= 0\n    ensure order[p] in order\n"},
		{"write ready.len()", "use std::collections::heap\n\nfn f() -> int:\n    ensure true\n    ready = heap.Heap[int].new()\n    return len(ready)\n"},
		{"so this is chain, without result ahead of it", "fn longest(n: int) -> (total: int, chain: List[int]):\n    ensure len(result.chain) >= 0\n    return (n, [n])\n"},
		{"put is written behind the value: write was.put(k, 1)", "lemma stays(was: Map[string, int], k: string):\n    ensure Map.put(was, k, 1) == was\n    pass\n"},
	})
	const spec = "type Bag(items: List[int]):\n    fn total(self) -> int:\n        ensure result >= len(self.items)\n"
	ds := check(t, map[string]string{"spec.sa": spec, "a.sa": "impl Bag:\n    impl total(self) -> int:\n        return len(self.items)\n\nlemma some(bag: Bag):\n    ensure bag.total() >= 0\n    pass\n"}).Diagnostics
	if len(ds) != 1 || !strings.Contains(ds[0].Note, "shows what bag.total() promises only for what fits in memory") {
		t.Errorf("a method with only an ensure line: %v", ds)
	}
}

// The type of a list tells that of an empty one within it, also where each is made with for.
func TestEmptyListsInLists(t *testing.T) {
	t.Parallel()
	const code = `impl run(n: int) -> int:
    mut waiting: List[List[int]] = [[] for _ in range(n)]
    waiting.push([n])
    return len(waiting) + count([[], ["order"]]) + len(made(n))

fn count(names: List[List[string]]) -> int:
    ensure result == len(names)
    return len(names)

fn made(n: int) -> List[List[int]]:
    return [[] for _ in range(n)]
`
	runsAlike(t, "fn run(n: int) -> int:\n    require 0 <= n <= 9\n    ensure true\n", code, "17\n")
}
