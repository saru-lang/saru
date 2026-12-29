package toolchain

import (
	"errors"
	"flag"
	"fmt"
	"maps"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/saru-lang/saru/pkg/cache"
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/packages"
	"github.com/saru-lang/saru/pkg/prover"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// TestMain keeps the proofs of the tests apart, so that a proof from an earlier
// run cannot hide that the prover no longer finds it. Those of the standard
// library take too long for that.
func TestMain(m *testing.M) {
	if os.Getenv(startsPrograms) != "" {
		startPrograms()
		return
	}
	var err error
	if starting, err = newStarter(); err != nil {
		panic(err)
	}
	ir.Careful = true
	flag.Parse()
	// A check uses several processors by itself, and where somebody works, the tests
	// leave some.
	if at := flag.Lookup("test.parallel"); at.Value.String() == at.DefValue && os.Getenv("CI") == "" {
		if err := at.Value.Set(strconv.Itoa(max(2, runtime.GOMAXPROCS(0)/2))); err != nil {
			panic(err)
		}
	}
	if tests, some, err := chosen(os.Getenv("TESTS"), os.Getenv("PART"), os.Getenv("CHANGED"), os.Getenv("TOOK")); err != nil {
		panic(err)
	} else if some {
		if err := flag.Set("test.run", "^("+strings.Join(tests, "|")+")$"); err != nil {
			panic(err)
		}
	}
	os.Exit(func() int {
		usual, err := cache.Dir()
		if err != nil {
			panic(err)
		}
		dir, err := os.MkdirTemp("", "saru-cache")
		if err != nil {
			panic(err)
		}
		defer os.RemoveAll(dir)
		lib := filepath.Join(cache.Proofs(usual), "std")
		if err := errors.Join(os.MkdirAll(lib, 0o755), os.MkdirAll(cache.Proofs(dir), 0o755),
			os.Symlink(lib, filepath.Join(cache.Proofs(dir), "std")), os.Setenv("SARU_CACHE", dir)); err != nil {
			panic(err)
		}
		code := m.Run()
		if err := errors.Join(frontend.KeptAsRead(), starting.end()); err != nil {
			fmt.Println("FAIL:", err)
			return max(code, 1)
		}
		return code
	}())
}

// samples are written for tests, so that a change of an example takes nothing from them.
var samples = []string{"testdata/basics", "testdata/search", "testdata/shapes", "testdata/order", "testdata/functions", "testdata/mixed", "testdata/coroutines", "testdata/trees"}

func load(t *testing.T, dir string) map[string]string {
	t.Helper()
	root, err := packages.Load(dir)
	if err != nil {
		t.Fatal(err)
	}
	return root.Files
}

func write(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	for n, s := range files {
		if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, n)), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, n), []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func check(t *testing.T, files map[string]string) *Result {
	t.Helper()
	r, err := Check(write(t, files))
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range r.Diagnostics {
		if d.Code == verify.Fault {
			t.Fatal(d) // no test is about code that Saru itself fails at
		}
	}
	return r
}

func TestWrongCodeIsRejected(t *testing.T) {
	t.Parallel()
	const spec = `
fn total(xs: List[int], n: int) -> int:
    decreases n
    if n <= 0:
        return 0
    return total(xs, n - 1) + xs[n - 1]
fn double(x: int) -> int:
    require -100 <= x <= 100
    return 2 * x
fn first(xs: List[int]) -> int:
    require len(xs) > 0
    return xs[0]
fn wide(x: int) -> int:
    return x + 1
law doubles(x: int):
    ensure double(x) == x + 1
law grows(x: int):
    ensure x * x > x
fn clear(before: List[int]) -> after: List[int]:
    ensure len(after) == len(before)
    ensure all(x == 0 for x in after)
`
	cases := []struct{ name, impl, code, counter string }{
		{"wrong answer", `impl double(x: int) -> int:
    return x * 3`, "unproved", "double("},
		{"a composite number said to be prime", `fn prime(n: int) -> bool:
    return n >= 2 and all(n % d != 0 for d in range(2, n))
fn composite() -> bool:
    ensure prime(1000001)
    proof:
        assert prime(2)
        assert prime(5)
    return true`, "unproved", ""},
		{"a sum of words", `fn add(x: u64, y: u64) -> u64:
    return x + y`, "unproved", "add("},
		{"a difference of words", `fn less(x: u64, y: u64) -> u64:
    return x - y`, "unproved", "less("},
		{"a word as a number with a sign", `fn same(x: u64) -> int:
    return x`, "unproved", "same("},
		{"a number below 0 as a word", `fn same(x: int) -> u64:
    return x`, "unproved", "same("},
		{"the upper half of a sum", `fn top(x: u64, y: u64) -> u64:
    return x + y >> 64`, "type", ""},
		{"wrong for one number", `impl double(x: int) -> int:
    if x == 77:
        return 5
    return x + x`, "unproved", "double(77)"},
		{"overflow", `impl wide(x: int) -> int:
    return x + 1`, "unproved", "wide at spec.sa:13 allows x = 9223372036854775807, and then x + 1 is 9223372036854775808"},
		{"out of range", `impl first(xs: List[int]) -> int:
    return xs[len(xs)]`, "unproved", "out of range"},
		{"endless loop", `impl double(x: int) -> int:
    while x == x:
        decreases 0
        pass
    return 2 * x`, "unproved", "does not finish"},
		{"number too large", `impl first(xs: List[int]) -> int:
    mut small: List[u16] = []
    small.push(xs[0])
    return small[0]`, "unproved", "does not fit in u16"},
		{"does nothing", `impl clear(mut xs: view List[int]):
    pass`, "unproved", "clear("},
		{"weaker contract", `impl first(xs: List[int]) -> int:
    require len(xs) > 5
    return xs[0]`, "weakened-spec", ""},
		{"wrong sum", `lemma lie(xs: List[int], x: int):
    ensure sum(v for v in xs + [x]) == sum(v for v in xs)
    pass`, "unproved", ""},
		{"bytes in a proof", `type Pack(data: bytes)
lemma lie(p: Pack):
    ensure all(0 <= b < 256 for b in p.data)
    pass`, "unproved", ""},
		{"wrong filter", `lemma lie(xs: List[int], x: int):
    ensure [v for v in xs + [x] if v > 0] == [v for v in xs if v > 0] + [x]
    pass`, "unproved", ""},
		{"endless sum", `type Tree(value: int, kids: List[Tree])
fn weight(t: Tree) -> int:
    decreases size(t)
    return 1 + sum(weight(t) for k in t.kids)`, "unproved", ""},
		{"clock", `use std::internal::syscall`, "effect", ""},
		{"rest that is wrong", `type Shade = Red | Green | Blue(depth: int)
fn depth(s: Shade) -> int:
    ensure result == 0 or s is Blue
    match s:
        case Red:
            return 0
        case _:
            return 1`, "unproved", ""},
		{"rest of nothing", `type Shade = Red | Green
fn depth(s: Shade) -> int:
    match s:
        case Red:
            return 0
        case Green:
            return 1
        case _:
            return 2`, "duplicate", ""},
		{"extern", `extern fn now() -> int`, "extern", ""},
		{"ghost parameter runs", `fn at(xs: List[int], ghost n: int) -> int:
    return n`, "ghost", ""},
		{"ghost parameter lies", `fn head(xs: List[int], ghost n: int) -> int:
    require n == len(xs) and n > 0
    return xs[0]
impl double(x: int) -> int:
    return head([], 1)`, "unproved", ""},
		{"holds a view", `interface Kept:
    fn new() -> Self
type Look(of: view bytes) implements Kept:
    fn new() -> Look:
        return Look("x")`, "reference", ""},
		{"circular lemma", `lemma lie(x: int):
    ensure 1 == 2
    decreases x
    lie(x)`, "unproved", ""},
		{"lemma without measure", `lemma lie(x: int):
    ensure 1 == 2
    lie(x)`, "termination", ""},
		{"circular lemmas", `lemma a():
    ensure 1 == 2
    b()
lemma b():
    ensure 1 == 2
    a()`, "termination", ""},
		{"lemma about any number", `lemma lie(x: int):
    ensure x < 9223372036854775808
    pass`, "unproved", ""},
		{"ghost leaks", `impl double(x: int) -> int:
    proof:
        y = 2 * x
    return y`, "ghost", ""},
		{"aliasing", `fn two(mut a: view List[int], mut b: view List[int]):
    pass
impl clear(mut xs: view List[int]):
    two(mut xs, mut xs)`, "aliasing", ""},
		{"law about a spec", `proof doubles(x: int):
    pass`, "unproved", "doubles("},
		{"false law", `proof grows(x: int):
    pass`, "unproved", "grows("},
		{"name of a function of the language", `fn size(x: int) -> int:
    return x`, "syntax", ""},
		{"used after a move", `impl double(x: int) -> int:
    a = [x]
    _ = a
    return a[0]`, "moved", ""},
		{"moved in a loop", `fn eat(move a: List[int]):
    pass
impl double(x: int) -> int:
    a: List[int] = []
    for _ in range(2):
        eat(a)
    return 2 * x`, "moved", ""},
		{"changed while matched", `type E = A(xs: List[int]) | B implements Clone
fn f(mut e: E):
    match e:
        case A(_):
            e = B
        case B:
            pass`, "borrowed", ""},
		{"used after match move", `type E = A(xs: List[int]) | B implements Clone
fn f(move e: E) -> int:
    match move e:
        case A(_):
            pass
        case B:
            pass
    match e:
        case A(_):
            return 1
        case B:
            return 0`, "moved", ""},
		{"stale fact", `fn poke(mut xs: view List[int]):
    require len(xs) > 0
    xs[0] = 1
impl clear(mut xs: view List[int]):
    if len(xs) == 1:
        xs[0] = 0
        poke(mut xs)
        assert xs[0] == 0`, "unproved", ""},
		{"view of a changed sequence", `fn f() -> int:
    mut a = [1, 2]
    v = a[0:1]
    a.push(3)
    return v[0]`, "ended-view", ""},
		{"cut beyond the end", `fn f(mut xs: List[int]):
    xs.truncate(len(xs) + 1)`, "unproved", "more elements than there are"},
		{"view of a local", `fn f() -> view List[int]:
    a = [1, 2]
    return a[0:1]`, "ended-view", ""},
		{"view stored past its owner", `fn f() -> int:
    mut keep: List[view List[int]] = []
    if len(keep) == 0:
        a = [1, 2]
        keep.push(a[0:1])
    if len(keep) > 0:
        return len(keep[0])
    return 0`, "ended-view", ""},
		{"view changed in a loop", `fn f(n: int) -> int:
    mut a = [1, 2]
    mut v = a[0:1]
    for _ in range(n):
        invariant len(v) == 1 and len(a) >= 2
        x = v[0]
        a.push(5)
        v = a[0:1]
        a.push(x)
    return v[0]`, "ended-view", ""},
		{"view of an unnamed parameter", `fn f(a: List[int], b: List[int]) -> view List[int] from a:
    return b`, "ended-view", ""},
		{"view of either", `fn f(a: List[int], b: List[int]) -> view List[int]:
    return b`, "reference", ""},
		{"view through a call", `fn head(a: List[int]) -> view List[int]:
    require len(a) > 0
    return a[0:1]
fn f() -> int:
    mut a = [1, 2]
    v = head(a)
    a.clear()
    return len(v)`, "ended-view", ""},
		{"view kept by a call", `type Keep(v: view List[int])
fn keep(mut k: Keep, v: view List[int]):
    k.v = v
fn f(mut k: Keep):
    a = [1, 2]
    keep(mut k, a)`, "ended-view", ""},
		{"view kept by a generic call", `fn keep[T: Clone](mut out: List[T], x: T):
    out.push(x.clone())
fn f() -> int:
    mut a = [1, 2]
    mut vs: List[view List[int]] = []
    keep(mut vs, a[0:1])
    a.push(3)
    return len(vs)`, "ended-view", ""},
		{"writing through a view", `fn f(v: List[int]):
    require len(v) > 0
    v[0] = 1`, "immutable", ""},
		{"never true of a new one", counterType + `fn f() -> Counter:
    return Counter(-1)`, "unproved", ""},
		{"always broken", `type Counter(n: int):
    invariant self.n >= 0
    fn down(mut self):
        require self.n < 100
        self.n -= 1`, "unproved", ""},
		{"always never true at first", `type Counter(n: int):
    invariant self.n >= 0
    fn new() -> Counter:
        return Counter(-1)`, "unproved", ""},
		{"always broken at a call", `type Counter(n: int):
    invariant self.n >= 0
    fn get(self) -> int:
        ensure result >= 0
        return self.n
    fn down(mut self) -> int:
        self.n = -1
        x = self.get()
        self.n = 0
        return x`, "unproved", ""},
		{"interface unmet", sizedType + `type S(n: int) implements Sized:
    fn sizeOf(self) -> int:
        return self.n`, "unproved", ""},
		{"interface missing", sizedType + `type S(n: int) implements Sized`, "missing-method", ""},
		{"type without the interface", sizedType + `type S(n: int)
fn f[T: Sized](x: T):
    pass
fn g(s: S):
    f(s)`, "type", ""},
		{"circle through an interface", `interface Lies:
    law lie(self):
        ensure 1 == 2
lemma useIt[T: Lies](x: T):
    ensure 1 == 2
    decreases 0
    x.lie()
type S(n: int) implements Lies:
    proof lie(self):
        decreases 1
        useIt(self)`, "termination", ""},
		{"generic code that needs more", `fn f[T](xs: List[T]) -> int:
    ensure result > 0
    return len(xs)`, "unproved", ""},
		{"ever larger types", `type Box[T](x: List[Box[Box[T]]])`, "type", ""},
		{"wrong after break", `fn f(n: int) -> int:
    require n > 3
    ensure result == n
    mut i = 0
    while i < n:
        invariant 0 <= i <= n
        decreases n - i
        if i == 3:
            break
        i += 1
    return i`, "unproved", ""},
		// What follows the first loop is proved for each of its breaks.
		{"wrong after the second break", `fn f(xs: List[int]) -> int:
    ensure result == 0
    mut j = 0
    mut found = 0
    mut out = 0
    while j < len(xs):
        invariant 0 <= j <= len(xs) and found == 0
        decreases len(xs) - j
        if xs[j] == 1:
            break
        elif xs[j] == 2:
            found = 7
            break
        j += 1
    out = found
    for _ in range(3):
        pass
    return out`, "unproved", "f([2])"},
		{"hash known", `fn f(x: int) -> int:
    ensure result == 7
    return hash(x)`, "unproved", ""},
		{"wrong about what is lent", `type Pair(a: int, b: int)
fn f(x: int) -> int:
    return fore(Pair(x, 2))
fn fore(p: view Pair) -> int:
    ensure result == p.a
    return p.b`, "unproved", "fore("},
		{"spec rests on the code", `fn cheat(x: int) -> int:
    return x
proof doubles(x: int):
    pass
impl nothing(x: int) -> int:
    return 0`, "unknown-spec", ""},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			r := check(t, map[string]string{"spec.sa": spec, "a.sa": c.impl})
			if r.OK {
				t.Fatal("accepted")
			}
			d := r.Diagnostics[0]
			if d.Code != c.code || !strings.Contains(d.Counterexample+d.Lacks, c.counter) {
				t.Fatalf("got %s, counterexample %q", d, d.Counterexample+d.Lacks)
			}
		})
	}
}

func TestInterfacesInSpecs(t *testing.T) {
	t.Parallel()
	const ordered = `type Size(n: int) implements Ordered:
    fn before(self, b: Size) -> bool:
        return self.n <= b.n
`
	for name, c := range map[string]struct {
		spec, impl, code string
	}{
		"a law that does not hold": {ordered, `impl Size:
    proof oneWay(self, b: Size):
        pass
    proof leadsOn(self, b: Size, c: Size):
        pass
    proof decides(self, b: Size):
        pass`, "unproved"},
		"a law without a proof": {ordered, `impl Size:
    n: int`, "missing-method"},
		"a type without an order": {`type Size(n: int)
fn least(xs: List[Size]) -> Size:
    require len(xs) > 0
    return xs.min()`, "", "type"},
		"methods for numbers": {`fn int.twice(self) -> int:
    return 2 * self`, "", "syntax"},
		"a law for other types": {`fn same[T](x: T) -> T:
    return x
law l[U](x: U) for same:
    ensure same(x) == x`, "", "signature"},
		"a false law for any type": {`fn same[T](x: T) -> T:
    return x
law l[T](x: T) for same:
    ensure same(x) != x`, `proof l[T](x: T):
    pass`, "unproved"},
		"a law that rests on itself": {`fn odd[T](x: T) -> int:
    return 1
law l[T](x: T) for odd:
    ensure odd(x) == 2`, `proof l[T](x: T):
    assert odd(x) == 2`, "unproved"},
		"a law that is left unproved": {`fn one[T](x: T) -> int:
    return 1
law l[T](x: T) for one:
    ensure one(x) == 1`, "", "unimplemented-spec"},
		"nothing carries out a promise": {`fn add(mut xs: List[int], x: int):
    ensure xs == old(xs) + [x]`, "", "unimplemented-spec"},
		"a promise that is not kept": {`fn add(mut xs: List[int], x: int):
    ensure xs == old(xs) + [x]`, `impl add(mut xs: List[int], x: int):
    xs.push(x + 1)`, "unproved"},
		"a promise for fewer inputs": {`fn add(mut xs: List[int], x: int):
    ensure xs == old(xs) + [x]`, `impl add(mut xs: List[int], x: int):
    require x > 0
    xs.push(x)`, "weakened-spec"},
		"a change that is not promised": {`fn fit(mut xs: List[int], ys: List[int]):
    ensure len(xs) == len(ys)`, `impl fit(mut xs: List[int], mut ys: List[int]):
    xs.clear()
    ys.clear()`, "signature"},
		"another type than promised": {`fn add(mut xs: List[int], x: int):
    ensure len(xs) == len(old(xs)) + 1`, `impl add(mut xs: List[bool], x: int):
    xs.push(true)`, "signature"},
		"a method that is not as promised": {`type Many = List[int]:
    fn add(mut self, x: int):
        ensure self == old(self) + [x]`, `impl Many:
    items: List[int]
    more: int
    represents self.items
    impl add(mut self, x: int):
        self.more = x`, "unproved"},
		"a promise about what is not promised": {`fn add(mut xs: List[int], x: int):
    ensure xs == more(old(xs), x)`, `fn more(xs: List[int], x: int) -> List[int]:
    return xs
impl add(mut xs: List[int], x: int):
    pass`, "weakened-spec"},
		"a promise about memory": {`fn keep(move xs: List[int]) -> int:
    ensure result == len(xs)`, "", "syntax"},
		"code among the promises": {`fn size(xs: List[int]) -> int:
    ensure result == len(xs)
impl size(xs: List[int]) -> int:
    return len(xs)`, "", "syntax"},
		"places that are not there": {"", `fn turn(mut xs: List[int]):
    xs.swap(0, 1)`, "unproved"},
	} {
		t.Run(name, func(t *testing.T) {
			r := check(t, map[string]string{"spec.sa": c.spec, "a.sa": c.impl})
			if r.OK || r.Diagnostics[0].Code != c.code {
				t.Fatalf("got %v", r.Diagnostics)
			}
		})
	}
}

// Code may give a type of its own to generic functions of others, whose promises
// then speak of its methods. The promises of the package itself cannot.
func TestTypeOfCodeForAPromise(t *testing.T) {
	t.Parallel()
	const version = `type Version(n: int) implements Ordered
impl Version:
    n: int
    fn before(self, b: Version) -> bool:
        return self.n < b.n
    proof oneWay(self, b: Version):
        pass
    proof leadsOn(self, b: Version, c: Version):
        pass
    proof decides(self, b: Version):
        pass
impl top(xs: List[int]) -> int:
    mut vs: List[Version] = []
    for i in range(len(xs)):
        vs.push(Version(xs[i]))
    return vs.max().n if len(vs) > 0 else 0
`
	const top = "fn top(xs: List[int]) -> int:\n    ensure true\n"
	if ds := check(t, map[string]string{"spec.sa": top, "a.sa": version}).Diagnostics; len(ds) > 0 {
		t.Error(ds)
	}
	const known = "type Version(n: int) implements Ordered\n" + top
	hidden := strings.Replace(version, "type Version(n: int) implements Ordered\n", "", 1)
	for name, more := range map[string]string{
		"its type":              "",
		"a method":              "fn first(a: Version, b: Version) -> bool:\n    return a.before(b)\n",
		"a generic function":    "fn most(vs: List[Version]) -> Version:\n    require len(vs) > 0\n    return vs.max()\n",
		"a method in an ensure": "fn first(a: Version, b: Version) -> bool:\n    ensure result == a.before(b)\n",
	} {
		spec, impl := known+more, hidden
		if more == "" {
			impl, spec = version, top+"fn most(vs: List[Version]) -> int:\n    return len(vs)\n"
		}
		ds := check(t, map[string]string{"spec.sa": spec, "a.sa": impl}).Diagnostics
		if !slices.ContainsFunc(ds, func(d *core.Diagnostic) bool { return d.Code == "weakened-spec" }) {
			t.Errorf("%s: got %v, not weakened-spec", name, ds)
		}
	}
}

// A function for one type takes the place of the generic one.
func TestFittedFunction(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `fn count[T](xs: List[T], x: T) -> int:
    return len([y for y in xs if y == x])

fn zeros(xs: List[int]) -> int:
    return count(xs, 0)
`, "a.sa": `
impl count[T](xs: List[T], x: T) -> int:
    mut n = 0
    for i in range(len(xs)):
        invariant n == count(xs[:i], x) and n <= i
        if xs[i] == x:
            n += 1
    return n

# Takes the place of count for numbers.
impl count(xs: List[int], x: int) -> int:
    mut n = 0
    for i in range(len(xs)):
        invariant n == count(xs[:i], x) and n <= i
        y = xs[i]
        if y == x:
            n += 1
    return n

impl zeros(xs: List[int]) -> int:
    return count(xs, 0)
`})
	if !r.OK || r.program.Fn("count'") == nil || r.program.Fn("count[i64]") != nil {
		t.Fatal(r.Diagnostics)
	}
}

// A name that stands for no function would otherwise look like one that is fine.
func TestOnlyOneFunction(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"a.sa": `type Pair[T](a: T):
    fn first(self) -> int:
        return 9223372036854775807 + 1
fn fine() -> int:
    return 1`})
	for name, ok := range map[string]bool{"first": false, "Pair.first": false, "fine": true} {
		if r, err := CheckWith(dir, Options{Only: name}); err != nil || r.OK != ok {
			t.Errorf("%s: %v, %v", name, r, err)
		}
	}
	if _, err := CheckWith(dir, Options{Only: "second"}); err == nil {
		t.Error("found a function that does not exist")
	}
}

const counterType = `type Counter(n: int):
    fn len(self) -> int:
        ensure result == self.n
        return self.n
    invariant self.n >= 0
`

const sizedType = `interface Sized:
    ghost fn sizeOf(self) -> n: int:
        ensure n >= 0
`

// Code that uses what the language has to offer and is right.
func TestRightCodeIsProved(t *testing.T) {
	t.Parallel()
	for name, impl := range map[string]string{
		"equal lists written out": `
fn same(a: int, b: int, c: int, d: int) -> bool:
    require [a, c] == [b, d]
    ensure a == b and c == d
    return true
fn last(a: int, b: int, xs: List[int], ys: List[int]) -> bool:
    require xs + [a] == ys + [b]
    ensure a == b and xs == ys
    return true
`,
		"primes by certificate": `
fn prime(n: int) -> bool:
    return n >= 2 and all(n % d != 0 for d in range(2, n))
fn mersenne() -> bool:
    ensure prime(2305843009213693951)
    proof:
        assert prime(2)
        assert prime(3)
        assert prime(5)
        assert prime(7)
        assert prime(11)
        assert prime(13)
        assert prime(31)
        assert prime(41)
        assert prime(61)
        assert prime(151)
        assert prime(331)
        assert prime(1321)
    return true
`,
		"operations on bits": `
use std::math::bits
fn turned(x: int, n: int) -> int:
    return (x >> n | x << 32 - n) % 0x100000000
fn turn(x: u32, n: int) -> u32:
    require 2 <= n < 32
    ensure result == turned(x, n)
    proof:
        bits.twoGrows(32 - n, 30)
    return (x >> n | x << 32 - n) % 0x100000000
fn choose(x: u32, y: u32, z: u32) -> u32:
    ensure result == x & y ^ (0xffffffff - x) & z
    return x & y ^ (0xffffffff - x) & z
fn swap(mut a: int, mut b: int):
    ensure a == old(b) and b == old(a)
    proof:
        x = a
        y = b
    a = a ^ b
    b = a ^ b
    proof:
        bits.differTwice(x, y)
    a = a ^ b
    proof:
        bits.differTurned(x, y)
        bits.differTwice(y, x)`,
		"a claim about a few places holds for a place that is not given": `
lemma alike(x: bytes, y: bytes):
    require len(x) == 16 and len(y) == 16 and all(x[i] == y[i] for i in range(16))
    ensure x == y
lemma one(x: bytes, y: bytes, z: bytes, k: int):
    require len(x) == 16 and all(x[i] == y[i] ^ z[i] for i in range(16)) and 3 <= k < len(x)
    ensure x[k] == y[k] ^ z[k]`,
		"words without a sign": `
const whole = 0x10000000000000000
fn total(x: u64, y: u64, z: u64) -> u64:
    ensure result == (x * y - z + 5) % whole
    return (x * y - z + 5) % whole
fn upper(x: u64, y: u64) -> u64:
    ensure result == x * y // whole
    return x * y >> 64
fn carry(x: u64, y: u64) -> int:
    ensure result == (x + y) // whole
    sum = (x + y) % whole
    if sum < x:
        return 1
    return 0
fn mean(x: u64, y: u64) -> u64:
    ensure result == (x + y) // 2
    if x < y:
        return x + (y - x) // 2
    return y + (x - y) // 2
fn sum(xs: view List[u64]) -> u64:
    mut s: u64 = 0
    for i in range(len(xs)):
        s = (s + xs[i]) % whole
    return s`,
		"the rest of a match": `
type Shade = Red | Green | Blue(depth: int) | Named(name: bytes)
fn isPlain(s: Shade) -> bool:
    match s:
        case Blue(depth):
            return depth == 0
        case _:
            return true
fn plain(move s: Shade) -> bool:
    ensure result == isPlain(s)
    match move s:
        case Blue(depth):
            return depth == 0
        case _:
            return true`,
		"views": `
type Words(text: bytes, parts: List[view bytes])
fn shorter(a: bytes, b: bytes) -> view bytes from a, b:
    ensure len(result) <= len(a) and len(result) <= len(b)
    if len(a) < len(b):
        return a
    return b
fn first(parts: List[view bytes]) -> view bytes:
    require len(parts) > 0
    ensure result == parts[0]
    return parts[0]
fn f() -> int:
    ensure result == 1
    mut text: bytes = "ab".clone()
    mut parts: List[view bytes] = []
    parts.push(text[0:1])
    v = first(parts)
    parts.clear()
    n = len(v)
    text.push('c')
    return n`,
		"disjoint parts": `
type Two(a: List[int], b: List[int])
fn moveAll(mut to: List[int], from: List[int]):
    ensure to == old(to) + from
    to.append(from)
fn f(mut t: Two):
    ensure t.a == old(t).a + old(t).b and t.b == old(t).b
    moveAll(mut t.a, t.b)`,
		"invariants": `
type Counter = int
impl Counter:
    n: int
    invariant self.n >= 0
    represents self.n
    fn new() -> Counter:
        ensure result == 0
        return Counter(0)
    fn up(mut self):
        require self < 100
        ensure self == old(self) + 1
        self.n += 1
    fn get(self) -> int:
        ensure result == self and result >= 0
        return self.n
fn f(c: Counter) -> int:
    ensure result >= 0
    return c.get()
fn two() -> int:
    ensure result == 2
    mut c = Counter.new()
    c.up()
    c.up()
    return c.get()`,
		"interfaces": sizedType + `
type S(n: int) implements Clone, Sized:
    fn sizeOf(self) -> int:
        return self.n if self.n > 0 else 0
fn f[T: Sized](xs: List[T]):
    assert all(x.sizeOf() >= 0 for x in xs)
fn g(s: S):
    f([s.clone()])`,
		"small numbers": `
type Mixed(a: u8, b: u32, c: u16, d: int) implements Clone
fn f(n: int, m: Mixed) -> int:
    require 0 <= n < 70000
    ensure result == n + m.a + m.b + m.c
    mut ns: List[u32] = [1, 2]
    ns.push(n)
    wide: u32 = m.c
    assert m.b < 4294967296 and m.c < 65536
    return ns[2] + m.a + m.b + wide`,
		"append named elements": `
fn f(mut xs: List[int], a: int):
    require len(xs) > 0
    ensure xs == old(xs) + [a, old(xs)[0]]
    xs.append([a, xs[0]])`,
		"a list is all of itself": `
fn total(xs: List[int]) -> int:
    return sum(x for x in xs)
lemma none(xs: List[int]):
    ensure total(xs[:0]) == 0
    pass
lemma whole(xs: List[int], ys: List[int], i: int):
    require ys == xs[:i] and i == len(xs)
    ensure total(ys) == total(xs)
    assert xs[:len(xs)] == xs`,
		"ghost parameters": `
fn add(mut xs: List[int], x: int, ghost was: List[int]):
    require xs == was
    ensure xs == was + [x]
    xs.push(x)
fn f(n: int) -> List[int]:
    require 0 <= n
    ensure len(result) == n
    mut xs: List[int] = []
    proof:
        mut was: List[int] = []
    for i in range(n):
        invariant xs == was and len(was) == i
        add(mut xs, i, was)
        proof:
            was = was + [i]
    return xs`,
		"sums over trees": `
type Tree(value: int, kids: List[Tree])
fn total(t: Tree) -> int:
    decreases size(t)
    return t.value + sum(total(k) for k in t.kids)
fn twice(t: Tree) -> Tree:
    decreases size(t)
    return Tree(2 * t.value, [twice(k) for k in t.kids])
lemma grows(t: Tree, k: Tree):
    ensure total(t.with(kids = t.kids + [k])) == total(t) + total(k)
    pass
lemma doubled(t: Tree):
    ensure total(twice(t)) == 2 * total(t)
    decreases size(t), 0
    kidsDoubled(t.kids, len(t.kids))
lemma kidsDoubled(kids: List[Tree], n: int):
    require 0 <= n <= len(kids)
    ensure sum(total(k) for k in [twice(k) for k in kids][:n]) == 2 * sum(total(k) for k in kids[:n])
    decreases size(kids), n
    if n > 0:
        kidsDoubled(kids, n - 1)
        doubled(kids[n - 1])`,
		"ghost state": `
fn f(xs: List[int]) -> int:
    ensure result == len(xs)
    proof:
        mut seen: List[int] = []
    mut n = 0
    for i in range(len(xs)):
        invariant n == i and len(seen) == i
        proof:
            seen = seen + [xs[i]]
        n += 1
    return n`,
		"sums and lists": `
type Line(count: int, price: int)
type Order(user: int, lines: List[Line], paid: bool)
fn total(o: Order) -> int:
    return sum(l.price * l.count for l in o.lines)
fn ofUser(os: List[Order], user: int) -> List[Order]:
    return [o for o in os if o.user == user]
fn prices(lines: List[Line]) -> List[int]:
    ensure result == [l.price for l in lines] and len(result) == len(lines)
    mut out: List[int] = []
    for i in range(len(lines)):
        invariant out == [l.price for l in lines[:i]]
        out.push(lines[i].price)
    return out
fn cost(ls: List[Line]) -> int:
    require all(0 <= l.price <= 100 and 0 <= l.count <= 100 for l in ls) and len(ls) < 1000
    ensure result == sum(l.price * l.count for l in ls)
    mut n = 0
    for i in range(len(ls)):
        invariant n == sum(l.price * l.count for l in ls[:i]) and 0 <= n <= i * 10000
        n += ls[i].price * ls[i].count
    return n
fn paid(os: List[Order], user: int) -> int:
    ensure result == len([o for o in os if o.user == user and o.paid])
    mut n = 0
    for i in range(len(os)):
        invariant n == len([o for o in os[:i] if o.user == user and o.paid]) and 0 <= n <= i
        if os[i].paid and user == os[i].user:
            n += 1
    return n
lemma oneMore(os: List[Order], o: Order):
    ensure sum(total(x) for x in os + [o]) == sum(total(x) for x in os) + total(o)
    pass
lemma replaced(os: List[Order], i: int, o: Order):
    require 0 <= i < len(os) and total(o) == total(os[i])
    ensure sum(total(x) for x in set(os, i, o)) == sum(total(x) for x in os)
    pass
lemma joined(a: List[Order], b: List[Order], u: int):
    ensure ofUser(a + b, u) == ofUser(a, u) + ofUser(b, u)
    pass
lemma only(os: List[Order], u: int):
    ensure all(o.user == u for o in ofUser(os, u))
    pass
lemma members(os: List[Order], o: Order):
    ensure o in os + [o] and all(x in os + [o] for x in os) and all(x.paid for x in os if x.paid)
    pass`,
		"generics": `
type Pair[A: Clone, B: Clone](a: A, b: B):
    fn swap(move self) -> Pair[B, A]:
        ensure result.a == self.b and result.b == self.a
        return Pair(self.b.clone(), self.a.clone())
fn same[T](x: T, y: T) -> bool:
    ensure result == (x == y)
    return x == y
fn f() -> bool:
    ensure result
    return same([1, 2], [1, 2])`,
		"breaks": `
fn f(xs: List[int]) -> int:
    ensure result == -1 or 0 <= result < len(xs) and xs[result] == 0
    mut at = -1
    for i in range(len(xs)):
        invariant at == -1
        if xs[i] == 0:
            at = i
            break
    return at`,
	} {
		t.Run(name, func(t *testing.T) {
			for _, d := range check(t, map[string]string{"a.sa": impl}).Diagnostics {
				t.Errorf("%s\n goal %s", d, d.Goal)
			}
		})
	}
}

// What is given for a parameter that is a function.
func TestFunctionsAsParameters(t *testing.T) {
	t.Parallel()
	const head = "type Person(name: bytes, age: int)\n"
	for _, c := range []struct{ name, spec, impl, code, says string }{
		{"a function", `fn ages(ps: List[Person]) -> List[int]:
    return ps.map(fn(p) = p.age)`, `impl ages(ps: List[Person]) -> List[int]:
    return ps.map(fn(q) = q.age)`, "", ""},
		{"another function", `fn ages(ps: List[Person]) -> List[int]:
    return ps.map(fn(p) = p.age)`, `impl ages(ps: List[Person]) -> List[int]:
    return ps.map(fn(p) = len(p.name))`, "unproved", "the result equals spec ages"},
		{"another value", `fn above(xs: List[int], least: int, other: int) -> List[int]:
    return xs.filter(fn(x) = x > least)`, `impl above(xs: List[int], least: int, other: int) -> List[int]:
    return xs.filter(fn(x) = x > other)`, "unproved", "the result equals spec above"},
		{"a result that does not fit", `fn next(xs: List[int]) -> r: List[int]:
    ensure len(r) == len(xs)`, `impl next(xs: List[int]) -> List[int]:
    return xs.map(fn(x) = x + 1)`, "unproved", "int"},
		{"a place out of range", `fn picked(xs: List[int], ks: List[int]) -> r: List[int]:
    ensure len(r) == len(ks)`, `impl picked(xs: List[int], ks: List[int]) -> List[int]:
    return ks.map(fn(k) = xs[k])`, "unproved", "range"},
		{"a function of the other files", `fn ages(ps: List[Person]) -> List[int]:
    return ps.map(age)`, `fn age(p: Person) -> int:
    return p.age`, "weakened-spec", "a promise cannot use age"},
		{"a function that uses one of the other files", `fn ages(ps: List[Person]) -> List[int]:
    return ps.map(fn(p) = age(p))`, `fn age(p: Person) -> int:
    return p.age
fn before(ps: List[Person]) -> List[int]:
    return ps.map(fn(p) = age(p))`, "weakened-spec", "a promise cannot use age"},
		{"what is changed by the same call", `fn sorted(xs: List[int]) -> r: List[int]:
    ensure len(r) >= 0`, `impl sorted(xs: List[int]) -> List[int]:
    mut ys = xs.clone()
    ys.sortBy(fn(x) = 0 if len(ys) == 0 else ys[0])
    return ys`, "aliasing", "ys is read and changed by one call"},
		{"a record that is changed by the same call", `fn sorted(xs: List[int]) -> r: List[int]:
    ensure len(r) >= 0`, `type Box(ks: List[int], one: Person)
fn same(b: Box, x: int) -> bool:
    return len(b.ks) == x
impl sorted(xs: List[int]) -> List[int]:
    mut b = Box(xs.clone(), Person([], 1))
    b.ks.sortBy(fn(x) = same(b, x))
    return b.ks.clone()`, "aliasing", "b is read and changed by one call"},
		{"a part of what a function holds", `fn names(ps: List[Person], one: Person) -> r: List[bytes]:
    ensure len(r) == len(ps) and all(x == one.name for x in r)`, `impl names(ps: List[Person], one: Person) -> List[bytes]:
    return ps.map(fn(p) = one.name)`, "", ""},
		{"a function to keep", `fn f(x: int) -> int:
    _ = fn(y) = y
    return x`, "", "type", "the type of this function is not known here"},
		{"two functions compared", `fn f(g: fn(int) -> int, h: fn(int) -> int) -> bool:
    return g == h`, "", "type", "functions cannot be compared"},
		{"a function compared with itself", `fn f(g: fn(int) -> int) -> bool:
    return g == g`, "", "type", "functions cannot be compared"},
		{"too many parameters", `fn f(xs: List[int]) -> List[int]:
    return xs.map(fn(x, y) = x)`, "", "type", "takes 2 parameters, and 1 are wanted"},
		{"too many arguments", `fn f(x: int, g: fn(int) -> int) -> int:
    return g(x, x)`, "", "type", "g takes 1 arguments, found 2"},
		{"a circle", `type Tree(kids: List[Tree])
fn deep(t: Tree) -> List[int]:
    return t.kids.map(fn(k) = len(deep(k)))`, "", "termination", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			files := map[string]string{"spec.sa": head + c.spec + "\n"}
			if c.impl != "" {
				files["a.sa"] = c.impl + "\n"
			}
			ds := check(t, files).Diagnostics
			if c.code == "" {
				for _, d := range ds {
					t.Error(d)
				}
				return
			}
			if len(ds) == 0 || ds[0].Code != c.code || !strings.Contains(ds[0].Message, c.says) {
				t.Errorf("got %v, not %s: %s", ds, c.code, c.says)
			}
		})
	}
}

// An interface as the type of a value.
func TestInterfacesAsTypes(t *testing.T) {
	t.Parallel()
	const shape = "interface Shape:\n    fn area(self) -> int\n"
	const square = "type Square(n: int) implements Shape:\n    fn area(self) -> int:\n        return self.n\n"
	const bad = "interface Bad:\n    fn f(self) -> int\n    law up(self):\n        ensure self.f() > 0\n    law down(self):\n        ensure self.f() < 0\n"
	const single = "fn go(n: int) -> int:\n    return n\n"
	const wrong = "law wrong(n: int):\n    ensure n == n + 1\n"
	for _, c := range []struct{ name, spec, impl, code, says string }{
		{"a value", shape + square + single, `impl go(n: int) -> int:
    s: Shape = Square(n)
    return s.area()`, "", ""},
		{"a value written out", shape + `type Halves(half: int, odd: bool) implements Shape:
    invariant 0 <= self.half <= 1000
    fn area(self) -> int:
        return self.half * 2 + (1 if self.odd else 0)
` + single, `impl go(n: int) -> int:
    ss: List[Shape] = [Halves(3, false), Halves(3, true)]
    assert ss[0].area() == 6 and ss[1].area() == 7
    return n`, "", ""},
		{"for code of any type", shape + square + `fn first[T: Shape](xs: List[T]) -> int:
    require len(xs) > 0
    return xs[0].area()
` + single, `impl go(n: int) -> int:
    ss: List[Shape] = [Square(n), Square(4)]
    return first(ss)`, "", ""},
		{"a type that takes types", shape + `type Box[T](x: T, n: int) implements Shape:
    fn area(self) -> int:
        return self.n
` + single, `impl go(n: int) -> int:
    ss: List[Shape] = [Box(true, 1), Box("abc", 2), Box(5, n)]
    return ss[2].area()`, "", ""},
		{"a struct with other fields", `interface Log:
    fn write(mut self, x: int)
type Kept = List[int] implements Log:
    fn new() -> Kept:
        ensure result == []
` + single, `impl Kept:
    items: List[int]
    represents self.items
    impl new() -> Kept:
        return Kept([])
    fn write(mut self, x: int):
        self.items.push(x)
impl go(n: int) -> int:
    mut log: Log = Kept.new()
    log.write(n)
    return n`, "", ""},
		{"a struct with other fields and a fn for promises", shape + "type Square(n: int) implements Shape:\n    fn new(n: int) -> Square:\n        ensure result == Square(n)\n" + single, `impl Square:
    m: int
    represents Square(self.m)
    impl new(n: int) -> Square:
        ensure result.area() == n
        return Square(n)
    fn area(self) -> int:
        return self.m
impl go(n: int) -> int:
    s: Shape = Square.new(n)
    return s.area()`, "", ""},
		{"a struct with other fields and a fn of the type", shape + square + single, `impl Square:
    m: int
    represents Square(self.m)
    impl area(self) -> int:
        return self.m`, "", ""},
		{"a type that holds a struct with other fields", shape + `type Side(n: int):
    fn long(self) -> int:
        return self.n
    fn new(n: int) -> Side:
        ensure result == Side(n)
type Square(side: Side) implements Shape:
    fn area(self) -> int:
        return self.side.long()
` + single, `impl Side:
    m: int
    represents Side(self.m)
    impl long(self) -> int:
        return self.m
    impl new(n: int) -> Side:
        return Side(n)
impl Square:
    side: Side
    impl area(self) -> int:
        return self.side.long()
impl go(n: int) -> int:
    s: Shape = Square(Side.new(n))
    return s.area()`, "", ""},
		{"which types there are", shape + `type Four(n: int) implements Shape:
    fn area(self) -> int:
        return 4
law four(s: Shape):
    ensure s.area() == 4
` + single, `impl go(n: int) -> int:
    s: Shape = Four(n)
    return s.area() + n - 4
proof four(s: Shape):
    pass`, "unproved", ""},
		{"a promise that no type keeps", bad + wrong, `lemma both(xs: List[Bad]):
    ensure 1 == 2
    xs[0].up()
    xs[0].down()
proof wrong(n: int):
    both([])`, "type", "nothing shows that what it promises is possible"},
		{"a promise that rests on itself", bad + "type Loop(xs: List[Bad], n: int) implements Bad:\n    fn f(self) -> int:\n        return self.n\n" + wrong, `impl Loop:
    proof up(self):
        up(self)
    proof down(self):
        down(self)
lemma up(b: Bad):
    ensure b.f() > 0
    b.up()
lemma down(b: Bad):
    ensure b.f() < 0
    b.down()
proof wrong(n: int):
    up(Loop([], n))
    down(Loop([], n))`, "termination", ""},
		{"a circle", shape + square + `type Group(all1: List[Shape]) implements Shape:
    fn area(self) -> int:
        return self.all1[0].area()
` + single, `impl go(n: int) -> int:
    s: Shape = Group([Square(n)])
    return s.area()`, "termination", "can lead to itself"},
		{"two values of one type", "fn go(xs: List[Ordered]) -> int:\n    return len(xs)\n", "", "type", "write a type parameter"},
		{"a type that does not implement it", shape + square + single, `impl go(n: int) -> int:
    s: Shape = n
    return s.area()`, "type", "expected Shape, found int"},
		{"a list of one type", shape + square + "fn go(ss: List[Square]) -> int:\n    ensure result == len(ss)\n", `fn many(ss: List[Shape]) -> int:
    ensure result == len(ss)
    return len(ss)
impl go(ss: List[Square]) -> int:
    return many(ss)`, "type", "expected view List[Shape]"},
		{"a value of another owner", shape + "type Names(xs: List[int]) implements Shape:\n    fn area(self) -> int:\n        return len(self.xs)\nfn go(ns: Names) -> int:\n    return ns.area()\n", `fn see(s: Shape) -> int:
    ensure result == s.area()
    return s.area()
impl go(ns: Names) -> int:
    return see(ns)`, "type", "give it a name first"},
		{"a type that holds a view", shape + "fn go(xs: List[int]) -> int:\n    return len(xs)\n", `type Look(xs: view List[int]) implements Shape:
    fn area(self) -> int:
        return len(self.xs)
impl go(xs: List[int]) -> int:
    s: Shape = Look(xs)
    return s.area()`, "reference", "holds a view"},
		{"a view that has ended", single, `interface Holder:
    fn parts(self) -> view List[int]:
        ensure len(result) == 2
type Two(xs: List[int], n: int) implements Holder:
    invariant len(self.xs) == 2
    fn parts(self) -> view List[int]:
        return self.xs
impl go(n: int) -> int:
    mut h: Holder = Two([n, n], n)
    ps = h.parts()
    h = Two([1, 2], n)
    return ps[0]`, "ended-view", "ps looks into memory that was changed"},
		{"a field", shape + square + single, `impl go(n: int) -> int:
    s: Shape = Square(n)
    return s.n`, "type", "its methods are all that its values have"},
		{"the type of a value", shape + square + single, `impl go(n: int) -> int:
    s: Shape = Square(n)
    match s:
        case Square(m):
            return m`, "type", "match cannot tell"},
	} {
		t.Run(c.name, func(t *testing.T) {
			files := map[string]string{"spec.sa": c.spec}
			if c.impl != "" {
				files["a.sa"] = c.impl + "\n"
			}
			ds := check(t, files).Diagnostics
			if c.code == "" {
				for _, d := range ds {
					t.Error(d)
				}
				return
			}
			if len(ds) == 0 || ds[0].Code != c.code || !strings.Contains(ds[0].Message, c.says) {
				t.Errorf("got %v, not %s: %s", ds, c.code, c.says)
			}
		})
	}
}

// What a method requires holds for the impl of it in a struct as well, and the
// impl cannot require more.
func TestImplHasTheRequireOfItsMethod(t *testing.T) {
	t.Parallel()
	const spec = "type Order(price: int, xs: List[int]):\n    fn half(self) -> int:\n        require self.price >= 0\n        return self.price // 2\n"
	const impl = "impl Order:\n    impl half(self) -> int:\n"
	if ds := check(t, map[string]string{"spec.sa": spec, "a.sa": impl + "        return self.price // 2\n"}).Diagnostics; len(ds) > 0 {
		t.Error(ds)
	}
	ds := check(t, map[string]string{"spec.sa": spec, "a.sa": impl + "        require self.price > 5\n        return self.price // 2\n"}).Diagnostics
	if !slices.ContainsFunc(ds, func(d *core.Diagnostic) bool { return d.Code == "weakened-spec" }) {
		t.Errorf("got %v, not weakened-spec", ds)
	}
}

func TestBadDefIsRejected(t *testing.T) {
	t.Parallel()
	for name, spec := range map[string]string{
		"endless": `fn bad(n: int) -> int:
    decreases n
    return bad(n) + 1
`,
		"false promise": `fn bad(n: int) -> r: int:
    ensure r > n
    return n
`,
		"promise of itself": `fn bad(n: int) -> r: int:
    decreases n
    ensure bad(n) == r + 1
    return 0
`,
		"ends by its promise": `fn bad(n: int) -> r: int:
    decreases n
    ensure r < n
    return bad(bad(n))
`,
	} {
		if check(t, map[string]string{"spec.sa": spec}).OK {
			t.Errorf("%s: accepted", name)
		}
	}
}

// What was proved in one worktree is not proved again in another, and neither
// gets any files of its own.
// [spec: proving/worktrees-share-proofs]
func TestProofsAreReused(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	files := load(t, "../../examples/rooms")
	if r, err := Check(write(t, files)); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	for range 5 {
		dir := write(t, files)
		if r, err := Check(dir); err != nil || r.Reused != r.Proved {
			t.Fatalf("only %d of %d proofs are reused: %v", r.Reused, r.Proved, err)
		}
		if _, err := os.Stat(filepath.Join(dir, ".saru")); err == nil {
			t.Error("the package has files of the cache")
		}
	}
}

func TestSameProgramIsKeptOnce(t *testing.T) {
	t.Setenv("SARU_CACHE", t.TempDir())
	one, err := keep("f", []byte("code"))
	if err != nil {
		t.Fatal(err)
	}
	if two, err := keep("f", []byte("code")); err != nil || two != one {
		t.Error("the same program has two places", one, two, err)
	}
	if other, err := keep("f", []byte("other")); err != nil || other == one {
		t.Error("another program has the same place", err)
	}
}

func TestUnmetLawIsTried(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `law grows(x: int):
    ensure x * x > x
`})
	if r.OK || !strings.Contains(r.Diagnostics[0].Counterexample, "grows(") {
		t.Fatal("no counterexample")
	}
}

// The profile has to name the line that takes the time, even when the loop it
// is in was rewritten.
func TestPerfFindsTheSlowLine(t *testing.T) {
	hosted(t)
	dir := write(t, map[string]string{
		"spec.sa": `fn work(n: int) -> r: int:
    require 0 <= n <= 1000
    ensure r == 0
`,
		"a.sa": `impl work(n: int) -> int:
    mut xs: List[f64] = []
    for i in range(4096):
        invariant len(xs) == i
        xs.push(1.5)
    for _ in range(n * 100):
        invariant len(xs) == 4096
        for i in range(len(xs)):
            invariant len(xs) == 4096
            xs[i] = xs[i] * 0.5 + 1.0
    return 0`,
	})
	r, p, err := Perf(dir, "work", []string{"1000"}, nil)
	if err != nil || p == nil {
		t.Fatal(err, r)
	}
	if h := p.Lines[0]; h.Pos.Line != 10 || h.Share < 0.8 || h.Function != "work" || p.Samples < 100 {
		t.Fatalf("%d samples, most at %+v", p.Samples, h)
	}
}

// Only a change while somebody else owns the value makes a copy, and only that is told.
func TestPerfNamesCopies(t *testing.T) {
	hosted(t)
	const code = `type Row = List[int] implements Clone:
    fn new() -> Row:
        ensure result == []

    fn add(mut self, x: int):
        ensure self == old(self) + [x]

fn work(n: int) -> int:
    require 0 <= n <= 1000
    ensure true
`
	const row = `impl Row:
    s: Shared[List[int]]

    represents self.s.value

    impl new() -> Row:
        return Row(Shared.new([]))

    impl add(mut self, x: int):
        self.s.value.push(x)

`
	kept := row + `impl work(n: int) -> int:
    mut row = Row.new()
    mut kept = row.clone()
    for i in range(n):
        row.add(i)
        KEEP
    return 1 if kept == row else 0
`
	each := strings.Replace(kept, "KEEP", "if kept == row:\n            return 2\n        kept = row.clone()", 1)
	alone := strings.NewReplacer("    mut kept = row.clone()\n", "", "        KEEP\n", "", "1 if kept == row else 0", "0").Replace(kept)
	// The list of round i has i numbers of 8 bytes, and the Shared three words and the count.
	for name, c := range map[string]struct {
		code         string
		times, bytes int64
	}{
		"a clone in each round": {each, 1000, 1000*32 + 8*999*1000/2},
		"one at the beginning":  {strings.Replace(kept, "KEEP", "pass", 1), 1, 32},
		"one that nobody reads": {strings.Replace(kept, "KEEP", "kept = row.clone()", 1), 0, 0},
		"none":                  {alone, 0, 0},
	} {
		r, f, err := proved(write(t, map[string]string{"spec.sa": code, "a.sa": c.code}), "work")
		if err != nil || f == nil {
			t.Fatal(name, err, r)
		}
		got, err := copies(r.program, f, t.TempDir(), []string{"1000"}, nil)
		if err != nil {
			t.Fatal(name, err)
		}
		if c.times == 0 && len(got) == 0 {
			continue
		}
		if len(got) != 1 || got[0].Times != c.times || got[0].Bytes != c.bytes || got[0].Function != "Row~.add" {
			t.Errorf("%s: %+v", name, got)
		}
	}
	_, p, err := Perf(write(t, map[string]string{"spec.sa": code, "a.sa": each}), "work", []string{"1000"}, nil)
	if err != nil || len(p.Copies) != 1 || p.Copies[0].Text != "self.s.value.push(x)" {
		t.Error(err, p)
	}
}

func TestPrivateNames(t *testing.T) {
	t.Parallel()
	inner := map[string]string{
		"own/spec.sa": `pub const three = 3

pub fn double(n: int) -> int:
    return n + n

pub type Total(n: int):
    fn shown(self) -> int:
        ensure result == self.n

fn count(mut to: Total, n: int):
    require 0 <= to.n < 1000 and 0 <= n < 1000
    ensure to.n == old(to).n + n

pub law doubled(n: int):
    ensure double(n) == 2 * n

fn third(n: int) -> int:
    return n // 3

fn thirds(n: int) -> int:
    require n >= 0
    ensure result == third(n)
`,
		"own/own.sa": `impl Total:
    pub impl shown(self) -> int:
        return self.n

    fn hidden(self) -> int:
        ensure result == self.n
        return self.n

pub impl count(mut to: Total, n: int):
    to.n = to.hidden() + n

proof doubled(n: int):
    pass

type Inner(n: int)

const four = 4

fn helper(n: int) -> int:
    return n

lemma more(n: int):
    ensure helper(n) == n
    pass

pub impl thirds(n: int) -> int:
    return n // 3
`,
	}
	for use, bad := range map[string]bool{
		`fn a(mut to: own.Total) -> int:
    require to.n == 1
    ensure result == 4
    own.count(mut to, own.three)
    return to.shown()`: false,
		`fn a() -> int:
    ensure result == own.double(2)
    proof:
        own.doubled(2)
    return 4`: false,
		`fn a() -> int:
    ensure result == 3
    return own.thirds(9)`: false,
		`fn a() -> int:
    return own.third(9)`: true,
		`fn a() -> int:
    ensure result == own.third(9)
    return 3`: true,
		`fn a(to: own.Total) -> int:
    return to.hidden()`: true,
		`fn a() -> int:
    return own.helper(1)`: true,
		`fn a() -> int:
    ensure own.helper(1) == 1
    return 0`: true,
		`fn a(t: own.Inner) -> int:
    return 0`: true,
		`fn a() -> int:
    return own.four`: true,
		`lemma a(n: int):
    ensure n + own.four == n + 4
    pass`: true,
		`fn a() -> int:
    proof:
        own.more(1)
    return 0`: true,
	} {
		inner["a.sa"] = "use own\n" + use + "\n"
		r := check(t, inner)
		if bad == r.OK || bad && r.Diagnostics[0].Code != "private" {
			t.Errorf("%s: %v", use, r.Diagnostics)
		}
	}
}

// What a struct stands for cannot be said with values that stand for something
// only when that is known.
func TestEndlessModelIsRejected(t *testing.T) {
	t.Parallel()
	spec := "type Node(value: int, next: Option[Node])\n\nfn node(v: int) -> Node:\n    return Node(v, None)\n"
	for _, fields := range []string{
		"    v: int\n    rest: Option[Node]\n    represents Node(self.v, self.rest)\n\nimpl node(v: int) -> Node:\n    return Node(v, None)\n",
		"    v: int\n    rest: List[Node]\n    represents Node(self.v, None if self.rest == [] else Some(self.rest[0]))\n\nimpl node(v: int) -> Node:\n    return Node(v, [])\n",
	} {
		r := check(t, map[string]string{"spec.sa": spec, "a.sa": "impl Node:\n" + fields})
		if r.OK || r.Diagnostics[0].Code != "endless" {
			t.Error(r.Diagnostics)
		}
	}
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": "impl Node:\n    value: int\n    next: Option[Node]\n\nimpl node(v: int) -> Node:\n    return Node(v, None)\n"}); !r.OK {
		t.Error(r.Diagnostics)
	}
}

// A function that gives nothing is a program that says nothing.
func TestProgramWithoutAResult(t *testing.T) {
	t.Parallel()
	exe := program(t, "use std::time\n\nimpl f(n: int):\n    _ = time.sleep(n * time.millisecond)\n", "fn f(n: int):\n    require n > 5\n    ensure true\n", "f")
	if out, err := output(t, exe, "7"); out != "" || err != nil {
		t.Errorf("%q, %v", out, err)
	}
	if out, err := output(t, exe, "5"); out != "" || err == nil || err.Error() != "exit status 3" {
		t.Errorf("%q, %v", out, err)
	}
}

func TestUnmetSpecIsRejected(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `law sum(x: int):
    ensure x + x == 2 * x
`})
	if r.OK || r.Diagnostics[0].Code != "unimplemented-spec" {
		t.Fatal("accepted")
	}
}

// A law without a proof is a mistake by itself, and none of those who use it.
func TestLawsWithoutAProof(t *testing.T) {
	t.Parallel()
	spec := "fn twice(x: int) -> int:\n    return x + x\nlaw even(x: int)%s:\n    ensure twice(x) %% 2 == 0\nlaw both(x: int, y: int):\n    ensure twice(x) %% 2 == 0 and twice(y) %% 2 == 0\n"
	code := "proof both(x: int, y: int):\n    even(x)\n    even(y)\n"
	for _, about := range []string{"", " for twice"} {
		r := check(t, map[string]string{"spec.sa": fmt.Sprintf(spec, about), "a.sa": code})
		if len(r.Diagnostics) != 1 || r.Diagnostics[0].Code != "unimplemented-spec" || !strings.Contains(r.Diagnostics[0].Message, "even") {
			t.Error("not only the law itself is refused", r.Diagnostics)
		}
	}
}

// Small changes to the code of the examples must be refused, or must leave a
// program that still meets its spec on every input tried. MUTANTS sets
// how many changes are tried for each package. Without it, only CI does this, because
// each change is a check of a whole package. MUTANTS_PART=0/2 takes every second one of
// these changes, and MUTANTS_SEED chooses others.
func TestMutants(t *testing.T) {
	t.Parallel()
	sample := 10
	if n, err := strconv.Atoi(os.Getenv("MUTANTS")); err == nil {
		sample = n
	} else if os.Getenv("CI") == "" {
		t.Skip("MUTANTS=10 runs it")
	}
	// A check uses all processors by itself, and many at once fill the memory.
	turns := make(chan bool, 3)
	of, parts, err := partOf(os.Getenv("MUTANTS_PART"))
	if err != nil {
		t.Fatal(err)
	}
	seed := int64(1)
	if s := os.Getenv("MUTANTS_SEED"); s != "" {
		if seed, err = strconv.ParseInt(s, 10, 64); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("MUTANTS=%d MUTANTS_PART=%d/%d MUTANTS_SEED=%d tries the same again", sample, of, parts, seed)
	for i, dir := range changedByMutants(t) {
		t.Run(strings.TrimPrefix(dir, "../../"), func(t *testing.T) {
			t.Parallel()
			turns <- true
			defer func() { <-turns }()
			root, err := packages.Load(dir)
			if err != nil {
				t.Fatal(err)
			}
			files := root.Files
			changed := func(files map[string]string) *frontend.Package {
				p := &frontend.Package{Files: files, Data: root.Data}
				if path := strings.TrimPrefix(dir, "../../"); strings.HasPrefix(path, "std/") {
					p.Std, p.Path = true, path
				}
				return p
			}
			right, d := frontend.Load(changed(files), std.Module)
			if d != nil {
				t.Fatal(d) // then the mutants would be refused for nothing
			}
			// Some functions need more steps than the interpreter allows, as f64 does to write
			// the smallest number in full. That says nothing about a change.
			long := sync.OnceValue(func() map[string]bool {
				out := map[string]bool{}
				for _, f := range right.Fns {
					if bad, _ := interp.Counterexample(right, f); strings.HasSuffix(bad, interp.Endless) {
						out[f.Name] = true
					}
				}
				return out
			})
			all := mutantsOf(files)
			chosen := shareOfMutants(all, sample, seed, i, of, parts)
			refused := 0
			for _, m := range chosen {
				r, err := checkPackage(changed(m.files), false, Options{First: true})
				if err != nil {
					t.Fatal(err)
				}
				if !r.OK {
					refused++
					continue
				}
				for _, f := range r.program.Fns {
					if f.Implements == nil || f.Proof || core.Foreign(f.Pos.File) {
						continue
					}
					if bad, _ := interp.Counterexample(r.program, f); bad != "" && !(strings.HasSuffix(bad, interp.Endless) && long()[f.Name]) {
						t.Errorf("proved a wrong program: %s (%s)", bad, m.where)
					}
				}
				t.Logf("still right: %s", m.where)
			}
			t.Logf("%d refused, %d proved and still right, of %d", refused, len(chosen)-refused, len(all))
		})
	}
}

// changedByMutants gives the directories of the packages that TestMutants changes.
func changedByMutants(t *testing.T) []string {
	return append(examples(t), "../../bench/programs/json/saru", "../../bench/programs/ledger/saru", "../../bench/programs/matrix/saru",
		"../../bench/programs/rle/saru", "../../bench/programs/words/saru", "../../std/builtin/bytes", "../../std/builtin/int", "../../std/builtin/f64", "../../std/builtin/map", "../../std/net/url", "testdata/functions", "testdata/mixed", "testdata/coroutines")
}

// mutant is a package with one small change.
type mutant struct {
	files map[string]string
	where string
}

// mutantsOf gives all small changes, in the same order each time, because the parts of
// TestMutants run in processes of their own.
func mutantsOf(files map[string]string) []mutant {
	swaps := [][2]string{
		{" < ", " <= "}, {" <= ", " < "}, {" > ", " >= "}, {" + 1", " + 2"}, {" + 1", ""}, {" - 1", ""}, {" + ", " - "},
		{" == ", " != "}, {"= 0\n", "= 1\n"}, {"= 1\n", "= 0\n"}, {" and ", " or "}, {" or ", " and "}, {"i - 1", "i"}, {"return None", "return Some(0)"},
		{" is None", " is Some"}, {" is Some", " is None"}, {" is Ok", " is Err"}, {" is Err", " is Ok"}, {"Some(", "Some(1 + "}, {"Ok(", "Ok(1 + "},
		{"return true", "return false"}, {"', ", "' or "}, {"not ", ""}, {"[]", "[0]"},
	}
	var out []mutant
	for _, name := range slices.Sorted(maps.Keys(files)) {
		src := files[name]
		if !strings.HasSuffix(name, ".sa") || filepath.Base(name) == "spec.sa" {
			continue
		}
		for _, s := range swaps {
			for at := strings.Index(src, s[0]); at >= 0; {
				m := maps.Clone(files)
				m[name] = src[:at] + s[1] + src[at+len(s[0]):]
				out = append(out, mutant{m, fmt.Sprintf("%q to %q on line %d of %s", s[0], s[1], 1+strings.Count(src[:at], "\n"), name)})
				next := strings.Index(src[at+1:], s[0])
				if next < 0 {
					break
				}
				at += 1 + next
			}
		}
	}
	return out
}

// shareOfMutants chooses a sample of the mutants of a package, and of that what falls to a
// part. The place of the package decides which part begins, so that none always has one more.
func shareOfMutants(all []mutant, sample int, seed int64, place, of, parts int) []mutant {
	var out []mutant
	order := rand.New(rand.NewSource(seed)).Perm(len(all))
	for k, i := range order[:min(sample, len(order))] {
		if (place+k)%parts == of {
			out = append(out, all[i])
		}
	}
	return out
}

// The parts of TestMutants together try each change of the sample once. They read the
// packages on their own, as processes do.
func TestPartsOfMutants(t *testing.T) {
	t.Parallel()
	for place, dir := range changedByMutants(t) {
		read := func() []mutant {
			root, err := packages.Load(dir)
			if err != nil {
				t.Fatal(err)
			}
			return mutantsOf(root.Files)
		}
		tried := func(sample, parts int) map[string]int {
			out := map[string]int{}
			for of := range parts {
				for _, m := range shareOfMutants(read(), sample, int64(sample), place, of, parts) {
					out[fmt.Sprint(m.files)]++
				}
			}
			return out
		}
		for _, c := range []struct{ sample, parts int }{{10, 2}, {30, 4}} {
			if whole := tried(c.sample, 1); len(whole) == 0 || !maps.Equal(whole, tried(c.sample, c.parts)) {
				t.Errorf("%s: %d parts do not try each of the %d changes once", dir, c.parts, len(whole))
			}
		}
	}
}

func TestKernelRefusesAlteredProofs(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Files: load(t, samples[0])}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	r := rand.New(rand.NewSource(1))
	altered := 0
	for _, o := range verify.Obligations(prog, false) {
		p := prover.Prove(o.Env, o.Sequent)
		if p == nil {
			t.Fatalf("no proof of %q at %s is found that could be altered", o.What, o.Pos)
		}
		wrong := kernel.Sequent{Hyps: o.Sequent.Hyps, Goal: kernel.False()}
		if kernel.Check(o.Env, wrong, p) == nil && reachable(o) {
			t.Errorf("a proof of %q also proves False at %s", o.What, o.Pos)
		} else {
			var steps []*kernel.Step
			var walk func(*kernel.Step)
			walk = func(s *kernel.Step) {
				steps = append(steps, s)
				for _, n := range s.Next {
					walk(n)
				}
			}
			walk(p)
			s := steps[r.Intn(len(steps))]
			s.Next = append(s.Next, s)
			if kernel.Check(o.Env, o.Sequent, p) == nil {
				t.Errorf("an altered proof of %q is accepted", o.What)
			}
			altered++
		}
	}
	t.Logf("%d proofs were altered", altered)
	if altered < 50 {
		t.Errorf("only %d proofs were altered", altered)
	}
}

func reachable(o *verify.Obligation) bool {
	return prover.Prove(o.Env, kernel.Sequent{Hyps: o.Sequent.Hyps, Goal: kernel.False()}) == nil
}

// rows appends elements that hold memory of their own, and changes the copies.
const rows = `
type Row(cells: List[int], next: Option[List[int]], n: int) implements Clone
fn extend[T: Clone](mut a: List[T], b: List[T]):
    ensure a == old(a) + b
    a.append(b)
impl rows(xs: List[int]) -> List[int]:
    mut all_: List[Row] = []
    for i in range(len(xs)):
        if i % 3 == 0:
            all_.push(Row(xs[:i].clone(), Some(xs[i:].clone()), i))
        else:
            all_.push(Row(xs[:i].clone(), None, i))
    mut twice: List[Row] = []
    extend(mut twice, all_)
    extend(mut twice, all_[len(all_) // 2:])
    twice.append(all_)
    for i in range(len(twice)):
        twice[i].cells.push(i)
    mut numbers: List[int] = []
    extend(mut numbers, xs)
    extend(mut numbers, xs)
    for i in range(len(twice)):
        numbers.append(twice[i].cells)
        match twice[i].next:
            case Some(more):
                numbers.append(more)
            case None:
                numbers.push(twice[i].n)
    for i in range(len(all_)):
        numbers.append(all_[i].cells)
    return numbers
`

// counted calls what the processor has instructions for, on words of every
// length. The interpreter runs the code of the library in their place.
const counted = `use std::math::bits

fn put(mut out: List[int], x: u64):
    ensure true
    out.push(x >> 32)
    out.push(x % 4294967296)

fn note(mut out: List[int], x: u64, k: int):
    ensure true
    put(mut out, bits.bitLength64(x))
    put(mut out, bits.leadingZeros64(x))
    put(mut out, bits.leadingZeros8(x % 256))
    put(mut out, bits.trailingZeros64(x))
    put(mut out, bits.trailingZeros16(x % 65536))
    put(mut out, bits.countOnes64(x))
    put(mut out, bits.reverse64(x))
    put(mut out, bits.reverse8(x % 256))
    put(mut out, bits.reverseBytes16(x % 65536))
    put(mut out, bits.reverseBytes32(x % 4294967296))
    put(mut out, bits.reverseBytes64(x))
    put(mut out, bits.rotateLeft64(x, k))
    put(mut out, bits.rotateLeft64(x, 13))
    put(mut out, bits.rotateLeft64(x, 64))
    put(mut out, bits.rotateLeft32(x % 4294967296, k))

impl counted(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    note(mut out, 0, 0)
    note(mut out, 0xffffffffffffffff, -1)
    for i in range(len(xs)):
        x = xs[i]
        word: u64 = x if x >= 0 else -(x + 1)
        note(mut out, word, x)
        put(mut out, word ^ (0x8000000000000000 if x > 0 else 0))
        put(mut out, f64.bits(f64.ofBits(word) * 0.5))
        for places in range(1, 5):
            note(mut out, (word << 13 * places) % 0x10000000000000000 ^ word, -places)
            note(mut out, word >> 15 * places, places * 17)
    return out
`

func TestMachineCodeAgreesWithInterpreter(t *testing.T) {
	target := tested(t)
	files := map[string]string{
		"spec.sa": `
fn ops(a: int, b: int) -> int:
    require -1000 <= a <= 1000 and 0 <= b <= 1000
    return (a * b - a + b // 7 + b % 7) * (-1) if a < b and not (a == 3 or b == 5) else a - b
fn even(n: int) -> bool:
    require n >= 0
    return n % 2 == 0
fn kept(n: int, step: int) -> xs: List[int]:
    require 0 <= n <= 1000 and 0 <= step <= 1000
    ensure len(xs) == 9 and all(xs[i] == (n * 1000 + step * i) * 3000 for i in range(9))
`,
		"ops.sa": `
fn helper(a: int, b: int) -> int:
    require -1000 <= a <= 1000 and 0 <= b <= 1000
    ensure result == a * b - a
    size = a * b
    return size - a
impl ops(a: int, b: int) -> int:
    if a < b and not (a == 3 or b == 5):
        h = helper(a, b)
        return -(h + b // 7 + b % 7)
    return a - b
impl even(n: int) -> bool:
    return n % 2 == 0
type Mixed(a: u8, b: u32, c: u16, d: int) implements Clone
impl kept(n: int, step: int) -> List[int]:
    mut xs: List[int] = []
    for i in range(9):
        invariant len(xs) == i and all(xs[k] == (n * 1000 + step * k) * 3000 for k in range(i))
        invariant all(0 <= x < 4294967296 for x in xs)
        assert 0 <= step * i <= 8000
        xs.push((n * 1000 + step * i) * 3000)
    nothing: List[int] = []
    xs.reserve(20)
    xs.append(nothing)
    mut mixed: List[Mixed] = []
    mut shorts: List[u16] = []
    mut words: List[u32] = []
    for i in range(len(xs)):
        invariant len(mixed) == i and len(shorts) == i and len(words) == i
        invariant all(mixed[k].a == xs[k] % 256 and mixed[k].b == xs[k] and mixed[k].c == xs[k] % 65536 and mixed[k].d == xs[k] for k in range(i))
        invariant all(shorts[k] == xs[k] % 65536 and words[k] == xs[k] for k in range(i))
        mixed.push(Mixed(xs[i] % 256, xs[i], xs[i] % 65536, xs[i]))
        shorts.push(xs[i] % 65536)
        words.push(xs[i])
    mut out: List[int] = []
    for i in range(len(xs)):
        invariant len(out) == i and all(out[k] == xs[k] for k in range(i))
        m = mixed[i].clone()
        d = m.a + m.b + m.c - m.a - m.c
        out.push(d - shorts[i] + m.c + words[i] - m.d)
    return out
`}
	files["spec.sa"] += `fn floats(xs: List[int]) -> out: List[int]:
    ensure len(out) >= 0
`
	files["floats.sa"] = floats
	files["spec.sa"] += `fn crews(xs: List[int]) -> out: List[int]:
    ensure len(out) >= 0
`
	files["crews.sa"] = crews
	files["spec.sa"] += `fn mixed(xs: List[int]) -> out: List[int]:
    ensure len(out) >= 0
`
	files["mixed.sa"] = mixed
	files["spec.sa"] += `fn longs(xs: List[int]) -> out: List[int]:
    ensure len(out) >= 0
`
	files["longs.sa"] = longs
	files["spec.sa"] += `fn failures(xs: List[int]) -> out: List[int]:
    ensure len(out) >= 0
`
	files["failures.sa"] = outcomes
	files["spec.sa"] += `fn above(n: int) -> int:
    require n >= 0
    return 0x8000000000000000 + n
`
	files["above.sa"] = `impl above(n: int) -> u64:
    return 0x8000000000000000 + n
`
	files["spec.sa"] += `fn rows(xs: List[int]) -> out: List[int]:
    ensure len(out) >= 0
`
	files["rows.sa"] = rows
	files["spec.sa"] += `fn counted(xs: List[int]) -> out: List[int]:
    ensure len(out) >= 0
`
	files["counted.sa"] = counted
	sources := []map[string]string{files}
	for _, p := range samples {
		sources = append(sources, load(t, p))
	}
	r := rand.New(rand.NewSource(7))
	defer func(n int) { interp.Budget = n }(interp.Budget)
	interp.Budget *= 100
	for _, s := range sources {
		prog, d := frontend.Load(&frontend.Package{Files: s, Shown: true}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		for _, f := range prog.Fns {
			if f.Implements == nil || f.Proof || core.Foreign(f.Pos.File) || !numbers(f) {
				continue
			}
			if f.Name == "floats" {
				if list, err := native.Listing(prog, f, limits(target)); err != nil || strings.Count(list, "= map") != 9 {
					t.Errorf("%d loops of floats run two rounds at a time, not 9: %v", strings.Count(list, "= map"), err)
				}
			}
			code, err := executable(prog, f, native.Options{CheckMemory: true, Target: target})
			if errors.Is(err, nil) {
				compare(t, r, prog, f, code)
			} else if f.Name != "find" { // what it requires is no check at run time
				t.Error(err)
			}
		}
	}
}

// numbers says that f takes and gives numbers and lists of them only, so that
// it can run as a program.
func numbers(f *core.Fn) bool {
	plain := func(t *core.Type) bool {
		return t.IsInt() || t.Kind == core.Bool || t.IsSeq() && t.Elem.Logic().Kind == core.Int && t.Elem.Kind != core.U8
	}
	return plain(f.Result) && !slices.ContainsFunc(f.Params, func(p core.Param) bool { return !plain(p.Type) })
}

func compare(t *testing.T, r *rand.Rand, prog *core.Program, f *core.Fn, exe []byte) {
	path := filepath.Join(t.TempDir(), f.Name)
	if err := writeProgram(path, exe); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 40; i++ {
		var args []*interp.Value
		var text []string
		for _, p := range f.Params {
			ns := make([]int64, 1)
			if p.Type.IsSeq() {
				ns = make([]int64, r.Intn(12))
			}
			for k := range ns {
				ns[k] = r.Int63n(2100) - 1050
				if p.Type.IsSeq() && r.Intn(3) == 0 {
					ns[k] = int64(r.Uint64())
				}
				text = append(text, fmt.Sprint(ns[k]))
			}
			if p.Type.IsSeq() {
				args = append(args, interp.ListValue(ns...))
			} else {
				args = append(args, interp.IntValue(ns[0]))
			}
		}
		out, err := starting.run(true, path, text...)
		ok, _ := interp.Admits(prog, f.Implements, args)
		if !ok {
			if code, _ := exitCode(err); code != native.ExitPrecondition {
				t.Fatalf("%s %v: precondition not enforced: %v", f.Name, text, err)
			}
			continue
		}
		if err != nil {
			t.Fatalf("%s %v: %v", f.Name, text, err)
		}
		want, err := interp.Run(prog, f, args)
		if err != nil {
			t.Fatal(err)
		}
		plain := want.String()
		if want.Kind == core.List {
			var parts []string
			for _, p := range want.Parts {
				parts = append(parts, p.String())
			}
			plain = strings.Join(parts, " ")
		}
		if got := strings.TrimSpace(out); got != plain {
			t.Fatalf("%s %v: machine code gives %s, interpreter %s", f.Name, text, got, plain)
		}
	}
}

// Programs that read and write bytes, run as machine code on inputs pieced
// together from the literals of their specs.
func TestProgramsAgreeWithSpecs(t *testing.T) {
	t.Parallel()
	target := tested(t)
	for dir, name := range map[string]string{
		"bench/programs/ledger/saru": "ledger", "bench/programs/json/saru": "compact", "bench/programs/words/saru": "words",
		"examples/rooms": "rooms", "examples/shop": "shop",
	} {
		t.Run(dir, func(t *testing.T) {
			t.Parallel()
			prog, d := frontend.Load(&frontend.Package{Files: load(t, "../../"+dir), Shown: true}, std.Module)
			if d != nil {
				t.Fatal(d)
			}
			f := prog.Fn(name)
			code, err := executable(prog, f, native.Options{CheckMemory: true, Target: target})
			if err != nil {
				t.Fatal(err)
			}
			path := filepath.Join(t.TempDir(), name)
			if err := writeProgram(path, code); err != nil {
				t.Fatal(err)
			}
			g := interp.NewSampler(prog, 5)
			judged := 0
			for i := 0; i < 300; i++ {
				args := g.Args(f, i/20, i%2 == 0)
				in, _ := args[0].Bytes()
				cmd := exec.Command(path, "-")
				cmd.Stdin = strings.NewReader(in)
				out, err := cmd.Output()
				if err != nil {
					t.Fatalf("%q: %v", in, err)
				}
				why, err := interp.Judge(prog, f.Implements, args, interp.TextValue(string(out)))
				if why != "" {
					t.Fatalf("%q gives %q, but %s", in, out, why)
				}
				if err == nil {
					judged++
				} else {
					t.Logf("%q: %v", in, err)
				}
			}
			if judged < 250 {
				t.Errorf("the spec could judge only %d of 300 outputs", judged)
			}
		})
	}
}

func TestStackEndsCleanly(t *testing.T) {
	t.Parallel()
	target := tested(t)
	dir := write(t, map[string]string{
		"spec.sa": `fn same(n: int) -> int:
    require n >= 0
    return n
`,
		"a.sa": `impl same(n: int) -> int:
    decreases n
    if n == 0:
        return 0
    m = same(n - 1)
    return m + 1`,
	})
	exe := filepath.Join(dir, "same")
	if r, err := Build(dir, "same", exe, native.Options{Target: target}); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	if out, err := exec.Command(exe, "10000").Output(); err != nil || string(out) != "10000\n" {
		t.Fatalf("got %q, %v", out, err)
	}
	var exit *exec.ExitError
	if _, err := exec.Command(exe, "1000000000").Output(); !errors.As(err, &exit) || exit.ExitCode() != native.ExitNoStack {
		t.Fatalf("got %v", err)
	}
}

// Which case of a statement about all numbers is of use shows where it reads a
// list, also in steps of more than one and from the end.
func TestStatementsAboutPlacesInSteps(t *testing.T) {
	t.Parallel()
	for _, c := range []struct {
		all, one string
		right    bool
	}{
		{"xs[2 * k + 1] == 7", "xs[2 * i + 1] == 7", true},
		{"xs[len(xs) - 1 - k] == 7", "xs[len(xs) - 1 - i] == 7", true},
		{"xs[len(xs) - 1 - 2 * k] == 7", "xs[len(xs) - 2 * i - 1] == 7", true},
		{"xs[2 * k + 1] == 7", "xs[2 * i] == 7", false},
		{"xs[2 * k] == 7", "xs[i] == 7", false},
	} {
		for _, spec := range []string{
			"law one(xs: List[int], i: int):\n    require 0 <= i < len(xs) // 2 and all(%s for k in range(len(xs) // 2))\n    ensure %s\n",
			"law one(xs: List[int], i: int):\n    require 0 <= i < len(xs) // 2 and %[2]s\n    ensure any(%[1]s for k in range(len(xs) // 2))\n",
		} {
			r := check(t, map[string]string{"spec.sa": fmt.Sprintf(spec, c.all, c.one), "a.sa": "proof one(xs: List[int], i: int):\n    pass\n"})
			if (len(r.Diagnostics) == 0) != c.right {
				t.Errorf("%s from %s: %v", c.one, c.all, r.Diagnostics)
			}
		}
	}
}

// TestFunctionCalledMain runs a function with the name that others give to the
// begin of a program.
func TestFunctionCalledMain(t *testing.T) {
	t.Parallel()
	exe := program(t, "impl main() -> int:\n    return 7\n", "fn main() -> int:\n    return 7\n", "main")
	if out, err := output(t, exe); out != "7\n" || err != nil {
		t.Fatalf("%q, %v", out, err)
	}
}
