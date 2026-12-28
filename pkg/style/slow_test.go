package style

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// What runs of slowPromises has no impl.
const slowPromises = `
fn anyWithinAll(a: List[string], b: List[string]) -> bool:
    return all(any(x == y for y in b) for x in a)

fn byPlace(a: List[string], b: List[string]) -> bool:
    return all(not a[i] in b for i in range(len(a)))

fn before(a: List[string]) -> bool:
    return all(not a[i] in a[:i] for i in range(len(a)))

fn fewOnes(a: List[string], b: List[string]) -> bool:
    require len(b) <= 8
    return all(x in b for x in a)

fn fib(n: int) -> int:
    decreases n
    return 1 if n < 2 or n > 30 else (fib(n - 1) + fib(n - 2)) % 1000

fn given(a: List[string], b: List[string]) -> bool:
    return all(x in b for x in a)

fn onlyPromised(a: List[string]) -> bool:
    return all(x in a for x in a)

fn withImpl(a: List[string]) -> int:
    ensure onlyPromised(a) or result == 0
`

const slowCode = `
pub impl given(a: List[string], b: List[string]) -> bool

impl withImpl(a: List[string]) -> int:
    return 0

fn common(a: List[string], b: List[string]) -> List[string]:
    return [x.clone() for x in a if x in b]

fn inLoop(a: List[string], b: List[string]) -> int:
    mut n = 0
    for i, x in a:
        invariant 0 <= n <= i
        if x in b:
            n += 1
    return n

fn byIndex(a: List[string], b: List[string]) -> int:
    mut n = 0
    for i, x in a:
        invariant 0 <= n <= i
        if b.index(x) is Some:
            n += 1
    return n

fn madeThere(text: string, b: List[string]) -> int:
    mut n = 0
    for i, x in text.split(","):
        invariant 0 <= n <= i
        if x in b:
            n += 1
    return n

fn addsUp(a: List[string]) -> List[string]:
    mut seen: List[string] = []
    for x in a:
        if not x in seen:
            seen.push(x.clone())
    return seen

fn inOrder(a: List[string]) -> List[string]:
    mut seen: List[string] = []
    for x in a:
        if not x in seen:
            seen.push(x.clone())
            seen.sort()
    return seen

fn asksSet(a: List[string], known: Set[string]) -> int:
    mut n = 0
    for i, x in a:
        invariant 0 <= n <= i
        if x in known:
            n += 1
    return n

fn listOfEach(a: List[string]) -> int:
    mut n = 0
    for i, x in a:
        invariant 0 <= n <= i
        parts = x.split(",")
        if x in parts:
            n += 1
    return n

fn writtenOut(a: List[string]) -> int:
    mut n = 0
    for i, x in a:
        invariant 0 <= n <= i
        if x in ["a", "b"]:
            n += 1
    return n

fn signs(text: bytes) -> int:
    mut n = 0
    for i, c in text:
        invariant 0 <= n <= i
        if c in text:
            n += 1
    return n

fn once(a: List[string]) -> bool:
    return "a" in a

fn twice(n: int) -> int:
    ensure 0 <= result < 9
    decreases n
    if n < 1:
        return 0
    x = twice(n - 1)
    y = twice(n - 1)
    return (x + y) % 9

fn oneOfTwo(n: int) -> int:
    decreases n
    ensure 0 <= result
    if n < 2:
        return 0
    if n % 2 == 0:
        return oneOfTwo(n - 1)
    return oneOfTwo(n - 2)

fn halves(n: int) -> int:
    ensure 0 <= result < 9
    decreases n
    if n < 2:
        return 0
    return (halves(n // 2) + halves(n - n // 2)) % 9

fn perhaps(n: int, m: int) -> bool:
    ensure true
    decreases n
    if n < 2:
        return m > 0
    return perhaps(n - 1, m) or perhaps(n - 2, m)

fn tree(mut nodes: List[int], n: int) -> int:
    ensure 0 <= result < 9
    decreases n
    if n < 1:
        return 0
    left = tree(mut nodes, n - 1)
    right = tree(mut nodes, n - 1)
    nodes.push(left)
    return (left + right) % 9

fn main(args: List[bytes]) -> int:
    a: List[string] = ["a", "b"]
    b: List[string] = ["b", "c"]
    known: Set[string] = {"a"}
    mut nodes: List[int] = []
    if anyWithinAll(a, b) or byPlace(a, b) or before(a) or fewOnes(a, b) or once(a) or perhaps(3, 1):
        return fib(3) + withImpl(a) + inLoop(a, b) + byIndex(a, b)
    both = common(a, b)
    first = addsUp(a)
    second = inOrder(a)
    n = madeThere("a,b", b) + asksSet(a, known) + listOfEach(a) + writtenOut(a) + signs("ab") + twice(2) + oneOfTwo(3) + halves(4)
    grown = tree(mut nodes, 2)
    return n % 7 + len(both) % 2 + len(first) % 2 + len(second) % 2 + grown
`

func TestSlow(t *testing.T) {
	t.Parallel()
	const runs, own = " runs as spec.sa says it, and ", " "
	const search, write = "; fill a Set or a Map once and ask that", "; write an impl: fill a Set or a Map once and ask that"
	want := map[string]string{
		"anyWithinAll": runs + "goes through b for each of a" + write,
		"byPlace":      runs + "goes through b for each of a" + write,
		"before":       runs + "goes through a for each of a" + write,
		"given":        runs + "goes through b for each of a" + write,
		"fib":          runs + "calls itself twice for nearly as much as it is given; write an impl: keep the results that come again in a list, or in variables of a loop",
		"common":       own + "goes through b for each of a" + search,
		"inLoop":       own + "goes through b for each of a" + search,
		"byIndex":      own + "goes through b for each of a" + search,
		"madeThere":    own + "goes through b for each of another list" + search,
		"addsUp":       own + "goes through seen for each of a" + search,
		"twice":        own + "calls itself twice for nearly as much as it is given; keep the results that come again in a list, or in variables of a loop",
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": slowPromises, "main.sa": slowCode}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for _, h := range Slow(prog, func(file string) bool { return !core.Foreign(file) }) {
		name, _, _ := strings.Cut(h.Text, " ")
		if h.Rule != Slowness || h.Text != name+want[name]+" (saru doc guide performance)" {
			t.Errorf("%s, and wanted %q", h, want[name])
		}
		delete(want, name)
	}
	for name := range want {
		t.Error("nothing is said of", name)
	}
	if got := (Hint{core.Pos{File: "a.sa", Line: 3}, Slowness, "x"}).String(); got != "a.sa:3: slow: x" {
		t.Error(got)
	}
}
