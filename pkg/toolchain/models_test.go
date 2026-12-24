package toolchain

import (
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
)

// What a type says always holds of the value that it stands for has to be
// proved of the struct that stores it, and code that has such a value may use it.
func TestInvariantOfWhatATypeStandsFor(t *testing.T) {
	const spec = `type Few = List[int]:
    invariant len(self) <= 3

    fn new() -> Few:
        ensure result == []

    fn add(mut self, x: int):
        require len(self) < 3
        ensure self == old(self) + [x]

fn room(f: Few) -> int:
    ensure 0 <= result <= 3
`
	const code = `struct Few:
    items: List[int]

    self = self.items

    impl new() -> Few:
        return Few([])

    impl add(mut self, x: int):
        self.items.push(x)

    fn len(self) -> int:
        ensure result == len(self)
        return len(self.items)

impl room(f: Few) -> int:
    return 3 - f.len()
`
	if r := check(t, map[string]string{"spec.sa": spec, "few.sa": code}); !r.OK {
		t.Fatal(r.Diagnostics)
	}
	loose := strings.Replace(spec, "        require len(self) < 3\n", "", 1)
	if r := check(t, map[string]string{"spec.sa": loose, "few.sa": code}); r.OK {
		t.Fatal("a value that breaks the invariant can be made")
	}
	if r := check(t, map[string]string{"spec.sa": spec, "few.sa": "\n"}); r.OK {
		t.Fatal("nothing stores the values")
	}
}

// A list made with for is the same wherever it is written, also if a nameless
// function says which elements it has.
func TestListsThatAreWrittenTwice(t *testing.T) {
	const spec = `use std.map

fn below(xs: List[int], n: int) -> List[int]:
    return [x for x in xs if x < n]

fn clean(mut m: map.Map[int, bool]):
    ensure m == [e for e in old(m) if not e.value]
`
	const code = `use std.map
use std.slices

impl below(xs: List[int], n: int) -> List[int]:
    return slices.filter(xs, fn(y) = y < n)

impl clean(mut m: map.Map[int, bool]):
    m.removeWhere(fn(e) = e.value)

proof oneMore[T](a: List[T], e: T, b: List[T]):
    ensure [x for x in a + [e] if x in b] == [x for x in a if x in b] + ([e] if e in b else [])

# The x of the nameless function is not the x of the list.
proof apart(xs: List[int], ys: List[int]):
    ensure slices.filter(xs, fn(y) = all(x != y for x in ys)) == [y for y in xs if all(z != y for z in ys)]
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": code}); !r.OK {
		t.Fatal(r.Diagnostics)
	}
}

func TestSets(t *testing.T) {
	const code = `use std.container.set

impl f(s: Bytes) -> Bytes:
    mut a = set.Set[int].new()
    mut b = set.Set[int].new()
    mut out: Bytes = []
    for i in range(len(s)):
        c = s[i]
        if i % 2 == 0:
            new = a.add(c)
            out.push('+' if new else '=')
        else:
            new = b.add(c)
            out.push('+' if new else '=')
        if c % 7 == 0:
            was = a.remove(c + 1)
            out.push('-' if was else '.')
    mut both = a.clone()
    both.keepAll(b)
    mut each = a.clone()
    each.addAll(b)
    a.removeAll(b)
    appendAll(mut out, both.values())
    appendAll(mut out, each.values())
    appendAll(mut out, a.values())
    return out

fn appendAll(mut out: Bytes, xs: List[int]):
    ensure true
    out.push(' ')
    for i in range(len(xs)):
        x = xs[i]
        if 0 <= x < 256:
            out.push(x)
`
	r := rand.New(rand.NewPCG(5, 6))
	data := make([]byte, 3000)
	for i := range data {
		data[i] = byte(r.IntN(250))
		if i > 1500 {
			data[i] = byte(r.IntN(40))
		}
	}
	data = data[:200+r.IntN(200)]
	var want []byte
	sides := [2][]int{}
	mark := func(yes bool, a, b byte) {
		if yes {
			want = append(want, a)
		} else {
			want = append(want, b)
		}
	}
	for i, b := range data {
		c, side := int(b), &sides[i%2]
		if is := slices.Contains(*side, c); is {
			mark(true, '=', '+')
		} else {
			*side = append(*side, c)
			mark(true, '+', '=')
		}
		if c%7 == 0 {
			at := slices.Index(sides[0], c+1)
			if mark(at >= 0, '-', '.'); at >= 0 {
				last := len(sides[0]) - 1
				sides[0][at] = sides[0][last]
				sides[0] = sides[0][:last]
			}
		}
	}
	list := func(xs []int, wanted func(int) bool) {
		for _, x := range xs {
			if wanted(x) {
				want = append(want, byte(x))
			}
		}
	}
	inA := func(x int) bool { return slices.Contains(sides[0], x) }
	inB := func(x int) bool { return slices.Contains(sides[1], x) }
	want = append(want, ' ')
	list(sides[0], inB)
	want = append(want, ' ')
	list(sides[0], func(int) bool { return true })
	list(sides[1], func(x int) bool { return !inA(x) })
	want = append(want, ' ')
	list(sides[0], func(x int) bool { return !inB(x) })
	alike(t, code, data, want)
}

// A method of a value that is only lent reads it where it is. A copy would take
// time, and nobody would free it.
func TestMethodsOfWhatIsLent(t *testing.T) {
	const code = `use std.io

type Outer(inner: io.Buffer, n: int)

type Holder[T](held: T)

impl f(s: Bytes) -> Bytes:
    p = Outer(io.Buffer.of(s), 1)
    h = Holder(io.Buffer.of(s))
    v = inner(p)
    mut out: Bytes = []
    n = heldBy(h).len()
    if n > 1 and v.len() > 1:
        a = heldBy(h).readAt(mut out, 1, 1)
        b = v.readAt(mut out, 1, 0)
    return out

fn inner(p: Outer) -> view io.Buffer:
    ensure result == p.inner
    return p.inner

fn heldBy[T](h: Holder[T]) -> view T:
    ensure result == h.held
    return h.held
`
	alike(t, code, []byte("abc"), []byte("ba"))
}
