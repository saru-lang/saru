package toolchain

import (
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// What a type says always holds of the value that it stands for has to be
// proved of the struct that stores it, and code that has such a value may use it.
func TestInvariantOfWhatATypeStandsFor(t *testing.T) {
	t.Parallel()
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
	const code = `impl Few:
    items: List[int]

    represents self.items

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
	t.Parallel()
	const spec = `use std::map

fn below(xs: List[int], n: int) -> List[int]:
    return [x for x in xs if x < n]

fn clean(mut m: map.Map[int, bool]):
    ensure m == [e for e in old(m) if not e.value]

fn zeros(xs: List[int]) -> r: List[int]:
    ensure r == [0 for x in xs] and len([0 for x in xs]) == len(xs)
`
	const code = `use std::map
use std::slices

impl below(xs: List[int], n: int) -> List[int]:
    return slices.filter(xs, fn(y) = y < n)

impl clean(mut m: map.Map[int, bool]):
    m.removeWhere(fn(e) = e.value)

impl zeros(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    for i in range(len(xs)):
        invariant out == [0 for x in xs[:i]]
        out.push(0)
    return out

lemma oneMore[T](a: List[T], e: T, b: List[T]):
    ensure [x for x in a + [e] if x in b] == [x for x in a if x in b] + ([e] if e in b else [])

# The x of the nameless function is not the x of the list.
lemma apart(xs: List[int], ys: List[int]):
    ensure slices.filter(xs, fn(y) = all(x != y for x in ys)) == [y for y in xs if all(z != y for z in ys)]
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": code}); !r.OK {
		t.Fatal(r.Diagnostics)
	}
}

func TestSets(t *testing.T) {
	t.Parallel()
	const code = `use std::container::set

impl f(s: bytes) -> bytes:
    mut a = set.Set[int].new()
    mut b = set.Set[int].new()
    mut out: bytes = []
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

fn appendAll(mut out: bytes, xs: List[int]):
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
	t.Parallel()
	const code = `use std::io

type Outer(inner: io.Buffer, n: int)

type Holder[T](held: T)

impl f(s: bytes) -> bytes:
    p = Outer(io.Buffer.of(s), 1)
    h = Holder(io.Buffer.of(s))
    v = inner(p)
    mut out: bytes = []
    n = heldBy(h).len()
    if n > 1 and v.len() > 1:
        _ = heldBy(h).readAt(mut out, 1, 1)
        _ = v.readAt(mut out, 1, 0)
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

func TestTrees(t *testing.T) {
	t.Parallel()
	const code = `use std::container::tree
use std::map

impl f(s: bytes) -> bytes:
    mut t = tree.Tree[int, int].new()
    mut out: bytes = []
    mut i = 0
    while i + 2 < len(s):
        invariant 0 <= i
        decreases len(s) - i
        how = s[i]
        key = s[i + 1] * 7 + s[i + 2] % 7
        if how < 130:
            t.put(key, i)
        elif how < 190:
            was = t.remove(key)
            out.push('-' if was else '.')
        elif how < 220:
            if t.len() > 0:
                gone = t.removeAt(key % t.len())
                number(mut out, gone.key)
        elif how < 230:
            if t.len() > 0:
                t.setValue(key % t.len(), i)
        elif how < 240:
            number(mut out, t.search(key))
        else:
            number(mut out, t.get(key, 1))
        i += 3
    number(mut out, t.len())
    each = t.slice(t.len() // 5, t.len())
    for k in range(len(each)):
        number(mut out, each[k].key)
        number(mut out, each[k].value)
    again = tree.Tree[int, int].from(each)
    for k in range(again.len()):
        e = again.at(k)
        number(mut out, e.key)
    return out

fn number(mut out: bytes, n: int):
    ensure true
    out.push((n // 256) % 256)
    out.push(n % 256)
`
	exe := program(t, code, bytesToBytes, "f")
	r := rand.New(rand.NewPCG(7, 8))
	for _, size := range []int{0, 90, 3000, 30000, 60000} {
		data := make([]byte, size)
		for i := range data {
			data[i] = byte(r.IntN(256))
		}
		type entry struct{ key, value int }
		var all []entry
		var want []byte
		number := func(n int) { want = append(want, byte(n>>8), byte(n)) }
		for i := 0; i+2 < size; i += 3 {
			key := int(data[i+1])*7 + int(data[i+2])%7
			at, there := slices.BinarySearchFunc(all, key, func(e entry, k int) int { return e.key - k })
			switch how := data[i]; {
			case how < 130 && there:
				all[at].value = i
			case how < 130:
				all = slices.Insert(all, at, entry{key, i})
			case how < 190 && there:
				all = slices.Delete(all, at, at+1)
				want = append(want, '-')
			case how < 190:
				want = append(want, '.')
			case how < 220:
				if len(all) > 0 {
					number(all[key%len(all)].key)
					all = slices.Delete(all, key%len(all), key%len(all)+1)
				}
			case how < 230:
				if len(all) > 0 {
					all[key%len(all)].value = i
				}
			case how < 240:
				number(at)
			case there:
				number(all[at].value)
			default:
				number(1)
			}
		}
		number(len(all))
		all = all[len(all)/5:]
		for _, e := range all {
			number(e.key)
			number(e.value)
		}
		for _, e := range all {
			number(e.key)
		}
		file := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(file, data, 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := output(t, exe, file); err != nil || strings.TrimSpace(out) != strings.TrimSpace(string(want)) {
			t.Fatalf("%d bytes: %v, %d bytes came and %d were wanted", size, err, len(out), len(want))
		}
	}
}

// What a reader or a writer of the library promises has to reach those who put one
// around another, where both are stored in another way than their promises say.
func TestPromisesOfWhatIsAroundAnother(t *testing.T) {
	t.Parallel()
	const spec = `fn total(s: bytes) -> int:
    require len(s) < 1000
    ensure result == -1 or result == len(s)

fn head(s: bytes) -> bytes:
    require len(s) > 3
    ensure result == "" or result == s[:3]

fn kept(s: bytes) -> bytes:
    ensure result == s or result == "x"
`
	const code = `use std::bufio
use std::compress::gzip
use std::io

impl total(s: bytes) -> int:
    mut r = bufio.Reader.new(io.Buffer.of(s))
    match io.readAll(mut r, 1000):
        case Ok(got):
            return len(got)
        case Err(_):
            return -1

impl head(s: bytes) -> bytes:
    mut r = bufio.Reader.new(io.Buffer.of(s))
    mut out: bytes = []
    match r.readExactly(mut out, 3):
        case Ok:
            return out
        case Err(_):
            return []

impl kept(s: bytes) -> bytes:
    mut w = bufio.Writer.new(io.Buffer.new())
    proof:
        begun = w
    match w.write(s):
        case Err(_):
            return "x".clone()
        case Ok:
            pass
    proof:
        middle = w
        before = acts
    match w.flush():
        case Err(_):
            return "x".clone()
        case Ok:
            pass
    proof:
        w.tookMore(begun, middle, before, s, acts[len(before):], "")
        assert s + "" == s
        assert w.took(begun, before + acts[len(before):], s)
        assert w.passed[len(begun.passed):] == w.passed
        assert begun.held + s == s
        assert w.passed + w.held == w.passed
        assert w.passed == s
    mut b = w.to.clone()
    mut out: bytes = []
    if s == "":
        return out
    match io.readAll(mut b, 9223372036854775807):
        case Ok(got):
            proof:
                assert got + "" == got
            return got
        case Err(_):
            return "x".clone()
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": code}); !r.OK {
		t.Fatal(r.Diagnostics)
	}
	wrong := strings.Replace(code, "return len(got)", "return len(got) - 1", 1)
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": wrong}); r.OK {
		t.Fatal("a wrong length is taken for the right one")
	}
}

// What always holds of a type is promised with its name, so code has to give that
// type and not another one that stands for the same.
func TestTheTypeThatIsPromised(t *testing.T) {
	t.Parallel()
	const spec = `type Few = List[int]:
    invariant len(self) <= 3

type Many = List[int]

`
	const code = `impl Few:
    items: List[int]

    represents self.items

    fn new() -> Few:
        ensure result == [1]
        return Few([1])

impl Many:
    items: List[int]

    represents self.items

    fn new() -> Many:
        ensure result == [1, 2, 3, 4, 5]
        return Many([1, 2, 3, 4, 5])

`
	const some = ":\n    ensure len(result) > 0\n"
	for _, c := range []struct {
		promise, impl string
		good          bool
	}{
		{"fn make() -> Few" + some, "impl make() -> Few:\n    return Few.new()\n", true},
		{"fn make() -> List[int]" + some, "impl make() -> Many:\n    return Many.new()\n", true},
		{"fn make() -> Few" + some, "impl make() -> Many:\n    return Many.new()\n", false},
		{"fn make() -> Few" + some, "impl make() -> List[int]:\n    return [1, 2, 3, 4, 5]\n", false},
		{"fn make() -> List[Few]" + some, "impl make() -> List[Many]:\n    return [Many.new()]\n", false},
		{"fn make() -> Few:\n    return [1, 2, 3, 4, 5]\n", "impl make() -> Many:\n    return Many.new()\n", false},
	} {
		r := check(t, map[string]string{"spec.sa": spec + c.promise, "a.sa": code + c.impl})
		if r.OK != c.good || !c.good && r.Diagnostics[0].Code != "signature" {
			t.Errorf("%s%s: %v", c.promise, c.impl, r.Diagnostics)
		}
	}
}
