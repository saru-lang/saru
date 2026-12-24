package toolchain

import (
	"errors"
	"fmt"
	"maps"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/saltbo/attest/pkg/arm64"
	"github.com/saltbo/attest/pkg/core"
	"github.com/saltbo/attest/pkg/frontend"
	"github.com/saltbo/attest/pkg/interp"
	"github.com/saltbo/attest/pkg/kernel"
	"github.com/saltbo/attest/pkg/packages"
	"github.com/saltbo/attest/pkg/prover"
	"github.com/saltbo/attest/pkg/verify"
	"github.com/saltbo/attest/std"
)

var samples = []string{"../../examples/basics", "../../examples/search", "testdata/shapes", "testdata/order"}

func examples(t *testing.T) []string {
	t.Helper()
	dirs, err := filepath.Glob("../../examples/*")
	if err != nil || len(dirs) < 8 {
		t.Fatalf("found %d examples: %v", len(dirs), err)
	}
	return dirs
}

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
	return r
}

func TestExamplesAreProved(t *testing.T) {
	for _, p := range append(examples(t), "testdata/shapes", "testdata/order") {
		t.Run(filepath.Base(p), func(t *testing.T) {
			t.Parallel()
			for _, d := range check(t, load(t, p)).Diagnostics {
				t.Errorf("%s\n goal %s\n facts %s", d, d.Goal, strings.Join(d.Facts, "\n  "))
			}
		})
	}
}

func TestWrongCodeIsRejected(t *testing.T) {
	const spec = `
def total(xs: list[int], n: int) -> int:
    decreases n
    if n <= 0: return 0
    return total(xs, n - 1) + xs[n - 1]
spec double(x: int) -> int:
    require -100 <= x <= 100
    return 2 * x
spec first(xs: list[int]) -> int:
    require len(xs) > 0
    return xs[0]
spec wide(x: int) -> int:
    return x + 1
law doubles(x: int):
    check double(x) == x + 1
law grows(x: int):
    check x * x > x
spec clear(before: list[int]) -> after: list[int]:
    check len(after) == len(before)
    check all(x == 0 for x in after)
`
	cases := []struct{ name, impl, code, counter string }{
		{"wrong answer", `fn double(x: i64) -> i64 implements double { return x * 3 }`, "unproved", "double("},
		{"a sum of words", `fn add(x: u64, y: u64) -> u64 { return x + y }`, "unproved", "add("},
		{"a difference of words", `fn less(x: u64, y: u64) -> u64 { return x - y }`, "unproved", "less("},
		{"a word as a number with a sign", `fn same(x: u64) -> i64 { return x }`, "unproved", "same("},
		{"a number below 0 as a word", `fn same(x: i64) -> u64 { return x }`, "unproved", "same("},
		{"the upper half of a sum", `fn top(x: u64, y: u64) -> u64 { return x + y >> 64 }`, "type", ""},
		{"wrong for one number", `fn double(x: i64) -> i64 implements double {
if x == 77 { return 5 }
return x + x }`, "unproved", "double(77)"},
		{"overflow", `fn wide(x: i64) -> i64 implements wide { return x + 1 }`, "unproved", "wide(9223372036854775807) fails: i64 overflow"},
		{"out of range", `fn first(xs: [i64]) -> i64 implements first { return xs[len(xs)] }`, "unproved", "out of range"},
		{"endless loop", `fn double(x: i64) -> i64 implements double { while x == x decreases 0 { }
return 2 * x }`, "unproved", "does not finish"},
		{"number too large", `fn first(xs: [i64]) -> i64 implements first {
let mut small: [u16] = []
small.push(xs[0])
return small[0] }`, "unproved", "does not fit in u16"},
		{"call past the end in parallel", `fn at(xs: [i64], i: i64) -> i64 requires 0 <= i < len(xs) { return xs[i] }
fn first(xs: [i64]) -> i64 implements first {
let ys = [parallel at(xs, i) for i in range(len(xs) + 1)]
return xs[0] }`, "unproved", ""},
		{"less than no calls", `fn same(i: i64) -> i64 { return i }
fn double(x: i64) -> i64 implements double {
let ys = [parallel same(i) for i in range(x)]
return 2 * x }`, "unproved", "a negative number of calls"},
		{"more than parallel calls promise", `fn some(i: i64) -> i64 { return 0 }
fn first(xs: [i64]) -> i64 implements first {
let ys = [parallel some(i) for i in range(5)]
assert ys[2] == 0
return xs[0] }`, "unproved", ""},
		{"parallel change", `fn add(mut xs: [i64], i: i64) -> i64 { xs.push(i)
return i }
fn first(xs: [i64]) -> i64 implements first {
let mut a = xs.own()
let ys = [parallel add(mut a, i) for i in range(5)]
return xs[0] }`, "nested-call", ""},
		{"parallel move", `fn eat(take xs: [i64], i: i64) -> i64 { return i }
fn first(xs: [i64]) -> i64 implements first {
let a = xs.own()
let ys = [parallel eat(a, i) for i in range(5)]
return xs[0] }`, "parallel", ""},
		{"parallel views", `fn cut(xs: [i64], i: i64) -> view [i64] from xs { return xs }
fn first(xs: [i64]) -> i64 implements first {
let ys = [parallel cut(xs, i) for i in range(5)]
return xs[0] }`, "parallel", ""},
		{"parallel argument that varies", `fn same(i: i64) -> i64 { return i }
fn first(xs: [i64]) -> i64 implements first {
let ys = [parallel same(i + 1) for i in range(5)]
return xs[0] }`, "parallel", ""},
		{"parallel recursion", `fn again(i: i64) -> i64 decreases i {
if i <= 0 { return 0 }
let ys = [parallel again(k) for k in range(i)]
return 1 }`, "parallel", ""},
		{"does nothing", `fn clear(mut xs: view [i64]) implements clear { }`, "unproved", "clear("},
		{"weaker contract", `fn first(xs: [i64]) -> i64 implements first requires len(xs) > 5 { return xs[0] }`, "weakened-spec", ""},
		{"wrong sum", `proof fn lie(xs: list[int], x: int) ensures sum(v for v in xs + [x]) == sum(v for v in xs) {}`, "unproved", ""},
		{"bytes in a proof", `struct Pack { data: bytes }
proof fn lie(p: Pack) ensures all(0 <= b < 256 for b in p.data) {}`, "unproved", ""},
		{"wrong filter", `proof fn lie(xs: list[int], x: int) ensures [v for v in xs + [x] if v > 0] == [v for v in xs if v > 0] + [x] {}`, "unproved", ""},
		{"endless sum", `struct Tree { value: i64, kids: [Tree] }
def weight(t: Tree) -> int:
    decreases size(t)
    return 1 + sum(weight(t) for k in t.kids)`, "unproved", ""},
		{"clock", `use std.syscall`, "effect", ""},
		{"rest that is wrong", `enum Shade { Red, Green, Blue(depth: i64) }
fn depth(s: Shade) -> i64 ensures result == 0 or s is Blue { match s { Red => { return 0 }
_ => { return 1 } } }`, "unproved", ""},
		{"rest of nothing", `enum Shade { Red, Green }
fn depth(s: Shade) -> i64 { match s { Red => { return 0 }
Green => { return 1 }
_ => { return 2 } } }`, "duplicate", ""},
		{"extern", `extern fn now() -> i64`, "extern", ""},
		{"ghost parameter runs", `fn first(xs: [i64], ghost n: int) -> i64 { return n }`, "ghost", ""},
		{"ghost parameter lies", `fn first(xs: [i64], ghost n: int) -> i64 requires n == len(xs) and n > 0 { return xs[0] }
fn double(x: i64) -> i64 implements double { return first([], 1) }`, "unproved", ""},
		{"holds a view", `owned interface Kept {
fn new() -> Self
}
struct Look implements Kept { of: view bytes
fn new() -> Look { return Look("x") } }`, "reference", ""},
		{"circular lemma", `proof fn lie(x: int) ensures 1 == 2 decreases x { proof lie(x) }`, "unproved", ""},
		{"lemma without measure", `proof fn lie(x: int) ensures 1 == 2 { proof lie(x) }`, "termination", ""},
		{"circular lemmas", `proof fn a() ensures 1 == 2 { proof b() }
proof fn b() ensures 1 == 2 { proof a() }`, "termination", ""},
		{"lemma about any number", `proof fn lie(x: int) ensures x < 9223372036854775808 { }`, "unproved", ""},
		{"ghost leaks", `fn double(x: i64) -> i64 implements double { ghost let y = 2 * x
return y }`, "ghost", ""},
		{"aliasing", `fn two(mut a: view [i64], mut b: view [i64]) { }
fn clear(mut xs: view [i64]) implements clear { two(mut xs, mut xs) }`, "aliasing", ""},
		{"law about a spec", `proof fn doubles(x: int) implements doubles { }`, "unproved", "doubles("},
		{"false law", `proof fn grows(x: int) implements grows { }`, "unproved", "grows("},
		{"name of a function of the language", `fn size(x: i64) -> i64 { return x }`, "syntax", ""},
		{"used after a move", `fn double(x: i64) -> i64 implements double { let a = [x]
let b = a
return a[0] }`, "moved", ""},
		{"moved in a loop", `fn eat(take a: [i64]) { }
fn double(x: i64) -> i64 implements double { let a: [i64] = []
for i in range(2) { eat(a) }
return 2 * x }`, "moved", ""},
		{"changed while matched", `enum E { A(xs: [i64]), B }
fn f(mut e: E) { match e { A(xs) => { e = B }
B => { } } }`, "borrowed", ""},
		{"used after match take", `enum E { A(xs: [i64]), B }
fn f(take e: E) -> i64 { match take e { A(xs) => { }
B => { } }
match e { A(xs) => { return 1 }
B => { return 0 } } }`, "moved", ""},
		{"stale fact", `fn poke(mut xs: view [i64]) requires len(xs) > 0 { xs[0] = 1 }
fn clear(mut xs: view [i64]) implements clear { if len(xs) == 1 { xs[0] = 0
poke(mut xs)
assert xs[0] == 0 } }`, "unproved", ""},
		{"view of a changed sequence", `fn f() -> i64 { let mut a = [1, 2]
let v = a[0:1]
a.push(3)
return v[0] }`, "ended-view", ""},
		{"view of a local", `fn f() -> view [i64] { let a = [1, 2]
return a[0:1] }`, "ended-view", ""},
		{"view stored past its owner", `fn f() -> i64 { let mut keep: [view [i64]] = []
if len(keep) == 0 { let a = [1, 2]
keep.push(a[0:1]) }
if len(keep) > 0 { return len(keep[0]) }
return 0 }`, "ended-view", ""},
		{"view changed in a loop", `fn f(n: i64) -> i64 { let mut a = [1, 2]
let mut v = a[0:1]
for i in range(n) invariant len(v) == 1 and len(a) >= 2 { let x = v[0]
a.push(5)
v = a[0:1]
a.push(x) }
return v[0] }`, "ended-view", ""},
		{"view of an unnamed parameter", `fn f(a: [i64], b: [i64]) -> view [i64] from a { return b }`, "ended-view", ""},
		{"view of either", `fn f(a: [i64], b: [i64]) -> view [i64] { return b }`, "reference", ""},
		{"view through a call", `fn head(a: [i64]) -> view [i64] requires len(a) > 0 { return a[0:1] }
fn f() -> i64 { let mut a = [1, 2]
let v = head(a)
a.clear()
return len(v) }`, "ended-view", ""},
		{"view kept by a call", `struct Keep { v: view [i64] }
fn keep(mut k: Keep, v: view [i64]) { k.v = v }
fn f(mut k: Keep) { let a = [1, 2]
keep(mut k, a) }`, "ended-view", ""},
		{"writing through a view", `fn f(v: [i64]) requires len(v) > 0 { v[0] = 1 }`, "immutable", ""},
		{"private field", counterType + `fn f(c: Counter) -> i64 { return c.n }`, "private", ""},
		{"private constructor", counterType + `fn f() -> Counter { return Counter(-1) }`, "private", ""},
		{"always broken", `struct Counter { private n: i64
always self.n >= 0
fn down(mut self) requires self.n < 100 { self.n -= 1 } }`, "unproved", ""},
		{"always never true at first", `struct Counter { private n: i64
always self.n >= 0
fn new() -> Counter { return Counter(-1) } }`, "unproved", ""},
		{"always broken at a call", `struct Counter { private n: i64
always self.n >= 0
fn get(self) -> i64 ensures result >= 0 { return self.n }
fn down(mut self) -> i64 { self.n = -1
let x = self.get()
self.n = 0
return x } }`, "unproved", ""},
		{"interface unmet", sizedType + `struct S implements Sized { n: i64
def size_of(self) -> int: return self.n }`, "unproved", ""},
		{"interface missing", sizedType + `struct S implements Sized { n: i64 }`, "missing-method", ""},
		{"type without the interface", sizedType + `struct S { n: i64 }
fn f[T: Sized](x: T) { }
fn g(s: S) { f(s) }`, "type", ""},
		{"circle through an interface", `interface Lies { law lie(self): check 1 == 2 }
proof fn use_it[T: Lies](x: T) ensures 1 == 2 decreases 0 { proof x.lie() }
struct S implements Lies { n: i64
proof fn lie(self) decreases 1 { proof use_it(self) } }`, "termination", ""},
		{"generic code that needs more", `fn f[T](xs: [T]) -> i64 ensures result > 0 { return len(xs) }`, "unproved", ""},
		{"ever larger types", `struct Box[T] { x: [Box[Box[T]]] }`, "type", ""},
		{"wrong after break", `fn f(n: i64) -> i64 ensures result == n requires n > 3 { let mut i = 0
while i < n invariant 0 <= i <= n decreases n - i { if i == 3 { break }
i += 1 }
return i }`, "unproved", ""},
		{"hash known", `fn f(x: i64) -> i64 ensures result == 7 { return hash(x) }`, "unproved", ""},
		{"spec rests on the code", `def cheat(x: int) -> int: return x
proof fn doubles(x: int) implements doubles { }
fn wide(x: i64) -> i64 implements nothing { return 0 }`, "unknown-spec", ""},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			r := check(t, map[string]string{"a.spec": spec, "a.impl": c.impl})
			if r.OK {
				t.Fatal("accepted")
			}
			d := r.Diagnostics[0]
			if d.Code != c.code || !strings.Contains(d.Counterexample, c.counter) {
				t.Fatalf("got %s, counterexample %q", d, d.Counterexample)
			}
		})
	}
}

func TestInterfacesInSpecs(t *testing.T) {
	const ordered = `use std.cmp
type Size(n: int)
def Size.before(self, b: Size) -> bool: return self.n <= b.n
`
	for name, c := range map[string]struct {
		spec, impl, code string
	}{
		"a law that does not hold": {ordered, `use std.cmp
struct Size implements cmp.Ordered { n: i64
fn before(self, b: Size) -> bool { return self.n <= b.n }
proof fn one_way(self, b: Size) { }
proof fn leads_on(self, b: Size, c: Size) { }
proof fn decides(self, b: Size) { } }`, "unproved"},
		"a law without a proof": {ordered, `use std.cmp
struct Size implements cmp.Ordered { n: i64
fn before(self, b: Size) -> bool { return self.n <= b.n } }`, "missing-method"},
		"a type without an order": {`use std.slices
type Size(n: int)
spec least(xs: list[Size]) -> Size:
    require len(xs) > 0
    return slices.min(xs)`, "", "type"},
		"methods for numbers":         {"def int.twice(self) -> int: return 2 * self", "", "syntax"},
		"a law for other types":       {"def same[T](x: T) -> T: return x\nlaw l[U](x: U) for same: check same(x) == x", "", "signature"},
		"a false law for any type":    {"def same[T](x: T) -> T: return x\nlaw l[T](x: T) for same: check same(x) != x", "proof fn l[T](x: T) implements l { }", "unproved"},
		"a law that rests on itself":  {"def odd[T](x: T) -> int: return 1\nlaw l[T](x: T) for odd: check odd(x) == 2", "proof fn l[T](x: T) implements l { assert odd(x) == 2 }", "unproved"},
		"a law that is left unproved": {"def one[T](x: T) -> int: return 1\nlaw l[T](x: T) for one: check one(x) == 1", "", "unimplemented-spec"},
		"places that are not there":   {"", "fn turn(mut xs: [i64]) { xs.swap(0, 1) }", "unproved"},
	} {
		t.Run(name, func(t *testing.T) {
			r := check(t, map[string]string{"a.spec": c.spec, "a.impl": c.impl})
			if r.OK || r.Diagnostics[0].Code != c.code {
				t.Fatalf("got %v", r.Diagnostics)
			}
		})
	}
}

// A function for one type takes the place of the generic one.
func TestFittedFunction(t *testing.T) {
	r := check(t, map[string]string{"a.spec": `spec count[T](xs: list[T], x: T) -> int:
    return len([y for y in xs if y == x])

spec zeros(xs: list[int]) -> int:
    return count(xs, 0)
`, "a.impl": `
fn count[T](xs: [T], x: T) -> i64
    implements count
{
    let mut n = 0
    for i in range(len(xs))
        invariant n == count(xs[:i], x) and n <= i
    {
        if xs[i] == x { n += 1 }
    }
    return n
}

# Takes the place of count for numbers.
fn count_ints(xs: [i64], x: i64) -> i64
    implements count
{
    let mut n = 0
    for i in range(len(xs))
        invariant n == count(xs[:i], x) and n <= i
    {
        let y = xs[i]
        if y == x { n += 1 }
    }
    return n
}

fn zeros(xs: [i64]) -> i64
    implements zeros
{
    return count(xs, 0)
}
`})
	if !r.OK || r.program.Fn("count_ints") == nil || r.program.Fn("count[i64]") != nil {
		t.Fatal(r.Diagnostics)
	}
}

// A name that stands for no function would otherwise look like one that is fine.
func TestOnlyOneFunction(t *testing.T) {
	dir := write(t, map[string]string{"a.impl": `struct Pair[T] { a: T
fn first(self) -> i64 { return 9223372036854775807 + 1 } }
fn fine() -> i64 { return 1 }`})
	for name, ok := range map[string]bool{"first": false, "Pair.first": false, "fine": true} {
		if r, err := CheckWith(dir, Options{Only: name}); err != nil || r.OK != ok {
			t.Errorf("%s: %v, %v", name, r, err)
		}
	}
	if _, err := CheckWith(dir, Options{Only: "second"}); err == nil {
		t.Error("found a function that does not exist")
	}
}

const counterType = `struct Counter { private n: i64
fn len(self) -> i64 ensures result == self.n { return self.n }
always self.n >= 0 }
`

const sizedType = `interface Sized { def size_of(self) -> n: int
check n >= 0 }
`

// Code that uses what the language has to offer and is right.
func TestRightCodeIsProved(t *testing.T) {
	for name, impl := range map[string]string{
		"operations on bits": `
use std.math.bits
def turned(x: int, n: int) -> int: return (x >> n | x << 32 - n) % 0x100000000
fn turn(x: u32, n: i64) -> u32
    requires 2 <= n < 32
    ensures result == turned(x, n)
{
    proof bits.two_grows(32 - n, 30)
    return (x >> n | x << 32 - n) % 0x100000000
}
fn choose(x: u32, y: u32, z: u32) -> u32
    ensures result == x & y ^ (0xffffffff - x) & z
{
    return x & y ^ (0xffffffff - x) & z
}
fn swap(mut a: i64, mut b: i64)
    ensures a == old(b) and b == old(a)
{
    ghost let x = a
    ghost let y = b
    a = a ^ b
    b = a ^ b
    proof bits.differ_twice(x, y)
    a = a ^ b
    proof bits.differ_turned(x, y)
    proof bits.differ_twice(y, x)
}`,
		"words without a sign": `
const WHOLE = 0x10000000000000000
fn total(x: u64, y: u64, z: u64) -> u64
    ensures result == (x * y - z + 5) % WHOLE
{ return (x * y - z + 5) % WHOLE }
fn upper(x: u64, y: u64) -> u64
    ensures result == x * y // WHOLE
{ return x * y >> 64 }
fn carry(x: u64, y: u64) -> i64
    ensures result == (x + y) // WHOLE
{
    let sum = (x + y) % WHOLE
    if sum < x { return 1 }
    return 0
}
fn mean(x: u64, y: u64) -> u64
    ensures result == (x + y) // 2
{
    if x < y { return x + (y - x) // 2 }
    return y + (x - y) // 2
}
fn sum(xs: view [u64]) -> u64 {
    let mut s: u64 = 0
    for i in range(len(xs)) { s = (s + xs[i]) % WHOLE }
    return s
}`,
		"the rest of a match": `
enum Shade { Red, Green, Blue(depth: i64), Named(name: bytes) }
def is_plain(s: Shade) -> bool:
    match s:
        case Blue(depth): return depth == 0
        case _: return True
fn plain(take s: Shade) -> bool
    ensures result == is_plain(s)
{
    match take s {
        Blue(depth) => { return depth == 0 }
        _ => { return True }
    }
}`,
		"views": `
struct Words { text: bytes, parts: [view bytes] }
fn shorter(a: bytes, b: bytes) -> view bytes from a, b
    ensures len(result) <= len(a) and len(result) <= len(b)
{
    if len(a) < len(b) { return a }
    return b
}
fn first(parts: [view bytes]) -> view bytes
    requires len(parts) > 0
    ensures result == parts[0]
{ return parts[0] }
fn f() -> i64
    ensures result == 1
{
    let mut text = "ab".own()
    let mut parts: [view bytes] = []
    parts.push(text[0:1])
    let v = first(parts)
    parts.clear()
    let n = len(v)
    text.push('c')
    return n
}`,
		"disjoint parts": `
struct Two { a: [i64], b: [i64] }
fn move_all(mut to: [i64], from: [i64]) ensures to == old(to) + from { to.append(from) }
fn f(mut t: Two) ensures t.a == old(t).a + old(t).b and t.b == old(t).b { move_all(mut t.a, t.b) }`,
		"invariants": `
struct Counter {
    private n: i64
    always self.n >= 0
    model self.n
    fn new() -> Counter ensures model(result) == 0 { return Counter(0) }
    fn up(mut self) requires model(self) < 100 ensures model(self) == model(old(self)) + 1 { self.n += 1 }
    fn get(self) -> i64 ensures result == model(self) and result >= 0 { return self.n }
}
fn f(c: Counter) -> i64 ensures result >= 0 { return c.get() }
fn two() -> i64 ensures result == 2 {
    let mut c = Counter.new()
    c.up()
    c.up()
    return c.get()
}`,
		"interfaces": sizedType + `
struct S implements Sized { n: i64
    def size_of(self) -> int: return self.n if self.n > 0 else 0
}
fn f[T: Sized](xs: [T]) { assert all(x.size_of() >= 0 for x in xs) }
fn g(s: S) { f([s.clone()]) }`,
		"small numbers": `
struct Mixed { a: u8, b: u32, c: u16, d: i64 }
fn f(n: i64, m: Mixed) -> i64
    requires 0 <= n < 70000
    ensures result == n + m.a + m.b + m.c
{
    let mut ns: [u32] = [1, 2]
    ns.push(n)
    let wide: u32 = m.c
    assert m.b < 4294967296 and m.c < 65536
    return ns[2] + m.a + m.b + wide
}`,
		"append named elements": `
fn f(mut xs: [i64], a: i64)
    requires len(xs) > 0
    ensures xs == old(xs) + [a, old(xs)[0]]
{
    xs.append([a, xs[0]])
}`,
		"a list is all of itself": `
def total(xs: list[int]) -> int: return sum(x for x in xs)
proof fn none(xs: list[int]) ensures total(xs[:0]) == 0 { }
proof fn whole(xs: list[int], ys: list[int], i: int)
    requires ys == xs[:i] and i == len(xs)
    ensures total(ys) == total(xs)
{ assert xs[:len(xs)] == xs }`,
		"ghost parameters": `
fn add(mut xs: [i64], x: i64, ghost was: list[int])
    requires xs == was
    ensures xs == was + [x]
{ xs.push(x) }
fn f(n: i64) -> [i64]
    requires 0 <= n
    ensures len(result) == n
{
    let mut xs: [i64] = []
    ghost let mut was: list[int] = []
    for i in range(n) invariant xs == was and len(was) == i {
        add(mut xs, i, was)
        ghost was = was + [i]
    }
    return xs
}`,
		"sums over trees": `
struct Tree { value: i64, kids: [Tree] }
def total(t: Tree) -> int:
    decreases size(t)
    return t.value + sum(total(k) for k in t.kids)
def twice(t: Tree) -> Tree:
    decreases size(t)
    return Tree(2 * t.value, [twice(k) for k in t.kids])
proof fn grows(t: Tree, k: Tree) ensures total(t.with(kids = t.kids + [k])) == total(t) + total(k) { }
proof fn doubled(t: Tree)
    ensures total(twice(t)) == 2 * total(t)
    decreases size(t), 0
{ proof kids_doubled(t.kids, len(t.kids)) }
proof fn kids_doubled(kids: list[Tree], n: int)
    requires 0 <= n <= len(kids)
    ensures sum(total(k) for k in [twice(k) for k in kids][:n]) == 2 * sum(total(k) for k in kids[:n])
    decreases size(kids), n
{
    if n > 0 {
        proof kids_doubled(kids, n - 1)
        proof doubled(kids[n - 1])
    }
}`,
		"ghost state": `
fn f(xs: [i64]) -> i64
    ensures result == len(xs)
{
    ghost let mut seen: list[int] = []
    let mut n = 0
    for i in range(len(xs))
        invariant n == i and len(seen) == i
    {
        ghost seen = seen + [xs[i]]
        n += 1
    }
    return n
}`,
		"sums and lists": `
struct Line { count: i64, price: i64 }
struct Order { user: i64, lines: [Line], paid: bool }
def total(o: Order) -> int: return sum(l.price * l.count for l in o.lines)
def of_user(os: list[Order], user: int) -> list[Order]: return [o for o in os if o.user == user]
fn prices(lines: [Line]) -> [i64]
    ensures result == [l.price for l in lines] and len(result) == len(lines)
{
    let mut out: [i64] = []
    for i in range(len(lines)) invariant out == [l.price for l in lines[:i]] { out.push(lines[i].price) }
    return out
}
fn cost(ls: [Line]) -> i64
    requires all(0 <= l.price <= 100 and 0 <= l.count <= 100 for l in ls) and len(ls) < 1000
    ensures result == sum(l.price * l.count for l in ls)
{
    let mut n = 0
    for i in range(len(ls)) invariant n == sum(l.price * l.count for l in ls[:i]) and 0 <= n <= i * 10000 {
        n += ls[i].price * ls[i].count
    }
    return n
}
fn paid(os: [Order], user: i64) -> i64
    ensures result == len([o for o in os if o.user == user and o.paid])
{
    let mut n = 0
    for i in range(len(os)) invariant n == len([o for o in os[:i] if o.user == user and o.paid]) and 0 <= n <= i {
        if os[i].paid and user == os[i].user { n += 1 }
    }
    return n
}
proof fn one_more(os: list[Order], o: Order)
    ensures sum(total(x) for x in os + [o]) == sum(total(x) for x in os) + total(o) {}
proof fn replaced(os: list[Order], i: int, o: Order)
    requires 0 <= i < len(os) and total(o) == total(os[i])
    ensures sum(total(x) for x in set(os, i, o)) == sum(total(x) for x in os) {}
proof fn joined(a: list[Order], b: list[Order], u: int)
    ensures of_user(a + b, u) == of_user(a, u) + of_user(b, u) {}
proof fn only(os: list[Order], u: int) ensures all(o.user == u for o in of_user(os, u)) {}
proof fn members(os: list[Order], o: Order)
    ensures o in os + [o] and all(x in os + [o] for x in os) and all(x.paid for x in os if x.paid) {}`,
		"generics": `
struct Pair[A, B] { a: A, b: B
    fn swap(take self) -> Pair[B, A] ensures result.a == self.b and result.b == self.a {
        return Pair(self.b.clone(), self.a.clone())
    }
}
fn same[T](x: T, y: T) -> bool ensures result == (x == y) { return x == y }
fn f() -> bool ensures result { return same([1, 2], [1, 2]) }`,
		"breaks": `
fn f(xs: [i64]) -> i64
    ensures result == -1 or 0 <= result < len(xs) and xs[result] == 0
{
    let mut at = -1
    for i in range(len(xs)) invariant at == -1 {
        if xs[i] == 0 {
            at = i
            break
        }
    }
    return at
}`,
		"parallel": `
struct Line { text: bytes, sum: i64 }
def total(row: list[int]) -> int:
    return sum(x for x in row)
fn line(rows: [[i64]], i: i64, more: i64) -> Line
    requires 0 <= i < len(rows) and 0 <= more <= 10
    requires all(all(0 <= x <= 9 for x in row) for row in rows) and all(len(row) <= 1000 for row in rows)
    ensures result.sum == total(rows[i]) + more and len(result.text) == 1
{
    let mut n = 0
    for k in range(len(rows[i])) invariant n == total(rows[i][:k]) and 0 <= n <= 9 * k {
        assert rows[i][:k + 1] == rows[i][:k] + [rows[i][k]]
        n += rows[i][k]
    }
    assert rows[i][:len(rows[i])] == rows[i]
    return Line("x".own(), n + more)
}
fn lines(rows: [[i64]]) -> i64
    requires len(rows) == 3
    requires all(all(0 <= x <= 9 for x in row) for row in rows) and all(len(row) <= 1000 for row in rows)
    ensures result == total(rows[2]) + 5
{
    let mut out = [parallel line(rows, i, 5) for i in range(len(rows))]
    assert len(out[0].text) == 1
    let last = out.pop()
    return last.sum
}`,
	} {
		t.Run(name, func(t *testing.T) {
			for _, d := range check(t, map[string]string{"a.impl": impl}).Diagnostics {
				t.Errorf("%s\n goal %s", d, d.Goal)
			}
		})
	}
}

func TestBadDefIsRejected(t *testing.T) {
	for name, spec := range map[string]string{
		"endless":             "def bad(n: int) -> int:\n decreases n\n return bad(n) + 1\n",
		"false promise":       "def bad(n: int) -> r: int:\n check r > n\n return n\n",
		"promise of itself":   "def bad(n: int) -> r: int:\n decreases n\n check bad(n) == r + 1\n return 0\n",
		"ends by its promise": "def bad(n: int) -> r: int:\n decreases n\n check r < n\n return bad(bad(n)) \n",
	} {
		if check(t, map[string]string{"a.spec": spec}).OK {
			t.Errorf("%s: accepted", name)
		}
	}
}

// A package that was proved is proved again at once.
func TestProofsAreReused(t *testing.T) {
	files := load(t, "../../examples/rooms")
	dir := write(t, files)
	for range 2 {
		if r, err := Check(dir); err != nil || !r.OK {
			t.Fatal(err, r)
		}
	}
	names := map[string]bool{}
	for range 5 {
		if r, err := Check(dir); err != nil || r.Reused != r.Proved {
			t.Fatalf("only %d of %d proofs are reused: %v", r.Reused, r.Proved, err)
		}
		kept, err := os.Stat(filepath.Join(dir, ".attest", "proofs", "package"))
		if err != nil {
			t.Fatal(err)
		}
		names[fmt.Sprint(kept.Size())] = true
	}
	if len(names) != 1 {
		t.Errorf("the same claims get other names: %v", names)
	}
}

func TestUnmetLawIsTried(t *testing.T) {
	r := check(t, map[string]string{"a.spec": "law grows(x: int):\n check x * x > x\n"})
	if r.OK || !strings.Contains(r.Diagnostics[0].Counterexample, "grows(") {
		t.Fatal("no counterexample")
	}
}

// The profile has to name the line that takes the time, even when the loop it
// is in was rewritten.
func TestPerfFindsTheSlowLine(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("programs run on ARM64 only")
	}
	dir := write(t, map[string]string{
		"a.spec": "spec work(n: int) -> r: int:\n require 0 <= n <= 1000\n check r == 0\n",
		"a.impl": `fn work(n: i64) -> i64 implements work {
    let mut xs: [float] = []
    for i in range(4096) invariant len(xs) == i {
        xs.push(1.5)
    }
    for round in range(n * 100) invariant len(xs) == 4096 {
        for i in range(len(xs)) invariant len(xs) == 4096 {
            xs[i] = xs[i] * 0.5 + 1.0
        }
    }
    return 0
}`,
	})
	r, p, err := Perf(dir, "work", []string{"1000"}, nil)
	if err != nil || p == nil {
		t.Fatal(err, r)
	}
	if h := p.Lines[0]; h.Pos.Line != 8 || h.Share < 0.8 || h.Function != "work" || p.Samples < 100 {
		t.Fatalf("%d samples, most at %+v", p.Samples, h)
	}
}

func TestApprovalKeptElsewhere(t *testing.T) {
	dir := write(t, map[string]string{"a.spec": "spec one() -> int:\n return 1\n", "a.impl": "fn one() -> i64 implements one { return 1 }\n"})
	if err := Approve(dir); err != nil {
		t.Fatal(err)
	}
	kept := filepath.Join(t.TempDir(), "kept")
	if err := os.Rename(filepath.Join(dir, lockFile), kept); err != nil {
		t.Fatal(err)
	}
	if r, err := CheckWith(dir, Options{Approved: kept}); err != nil || !r.OK || !r.Approved {
		t.Errorf("the approved specs are refused: %v %+v", err, r)
	}
	if err := os.WriteFile(filepath.Join(dir, "a.spec"), []byte("spec one() -> n: int:\n check True\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if r, err := CheckWith(dir, Options{Approved: kept}); err != nil || r.OK {
		t.Errorf("other specs pass: %v", err)
	}
	if _, err := CheckWith(dir, Options{Approved: kept + "!"}); err == nil {
		t.Error("an approval that is not there passes")
	}
}

func TestPrivateNames(t *testing.T) {
	inner := map[string]string{
		"own/own.spec": "private const N = 3\nprivate def f(n: int) -> int: return n + N\nprivate type T(n: int)\ndef g(n: int) -> int: return f(n)\n",
		"own/own.impl": "private struct T { n: i64 }\nprivate fn h(t: T) -> i64 ensures result == t.n { return t.n }\nfn k(n: i64) -> i64 ensures result == n { return h(T(n)) }\n",
	}
	for use, bad := range map[string]bool{
		"fn a(n: i64) -> i64 ensures result == n { return own.k(n) }":  false,
		"fn a(n: i64) -> i64 ensures own.g(1) == 4 { return 0 }":       false,
		"fn a(n: i64) -> i64 ensures own.f(1) == 4 { return 0 }":       true,
		"fn a(n: i64) -> i64 { return own.h(own.T(n)) }":               true,
		"fn a(t: own.T) -> i64 { return 0 }":                           true,
		"fn a() -> i64 { return own.N }":                               true,
		"struct T { n: i64 }\nfn a(t: T) -> i64 { return own.k(t.n) }": false,
		"proof fn a(n: int) ensures n + own.N == n + 3 { }":            true,
	} {
		inner["a.impl"] = "use own\n" + use + "\n"
		r := check(t, inner)
		if bad == r.OK || bad && r.Diagnostics[0].Code != "private" {
			t.Errorf("%s: %v", use, r.Diagnostics)
		}
	}
}

func TestUnmetSpecIsRejected(t *testing.T) {
	r := check(t, map[string]string{"a.spec": "law sum(x: int):\n check x + x == 2 * x\n"})
	if r.OK || r.Diagnostics[0].Code != "unimplemented-spec" {
		t.Fatal("accepted")
	}
}

func TestChangedSpecNeedsApproval(t *testing.T) {
	files := load(t, samples[1])
	dir := write(t, files)
	if err := Approve(dir); err != nil {
		t.Fatal(err)
	}
	if r, _ := Check(dir); !r.OK || !r.Approved {
		t.Fatal("an approved spec is refused")
	}
	weaker := strings.Replace(files["search.spec"], "check at == -1 or xs[at] == target", "", 1)
	if err := os.WriteFile(filepath.Join(dir, "search.spec"), []byte(weaker), 0o644); err != nil {
		t.Fatal(err)
	}
	if r, _ := Check(dir); r.OK || r.Diagnostics[0].Code != "unapproved-spec" {
		t.Fatal("a weakened spec is accepted")
	}
}

// Small changes to the code of the examples must be refused, or must leave a
// program that still meets its spec on every input tried. MUTANTS sets
// how many changes are tried for each package.
func TestMutants(t *testing.T) {
	sample := 10
	if n, err := strconv.Atoi(os.Getenv("MUTANTS")); err == nil {
		sample = n
	}
	swaps := [][2]string{
		{" < ", " <= "}, {" <= ", " < "}, {" > ", " >= "}, {" + 1", " + 2"}, {" + 1", ""}, {" - 1", ""}, {" + ", " - "},
		{" == ", " != "}, {"= 0\n", "= 1\n"}, {"= 1\n", "= 0\n"}, {" and ", " or "}, {" or ", " and "}, {"i - 1", "i"}, {"return -1", "return 0"},
		{"return True", "return False"}, {"', ", "' or "}, {"not ", ""}, {"[]", "[0]"},
	}
	for _, dir := range append(examples(t), "../../std/strings", "../../std/strconv", "../../std/map", "../../std/net/http") {
		t.Run(filepath.Base(dir), func(t *testing.T) {
			t.Parallel()
			files := load(t, dir)
			var mutants []map[string]string
			var where []string
			for name, src := range files {
				if !strings.HasSuffix(name, ".impl") {
					continue
				}
				for _, s := range swaps {
					for at := strings.Index(src, s[0]); at >= 0; {
						m := maps.Clone(files)
						m[name] = src[:at] + s[1] + src[at+len(s[0]):]
						mutants = append(mutants, m)
						where = append(where, fmt.Sprintf("%q to %q on line %d", s[0], s[1], 1+strings.Count(src[:at], "\n")))
						next := strings.Index(src[at+1:], s[0])
						if next < 0 {
							break
						}
						at += 1 + next
					}
				}
			}
			order := rand.New(rand.NewSource(1)).Perm(len(mutants))
			order = order[:min(sample, len(order))]
			// The mutants share proofs, because most claims stay as they were.
			proofs := t.TempDir()
			refused := 0
			for _, i := range order {
				if d := write(t, mutants[i]); os.Symlink(proofs, filepath.Join(d, ".attest")) != nil {
					t.Fatal("cannot share proofs")
				} else if r, err := CheckWith(d, Options{First: true}); err != nil {
					t.Fatal(err)
				} else if !r.OK {
					refused++
					continue
				}
				prog, _ := frontend.Load(&frontend.Package{Files: mutants[i]}, std.Module)
				for _, f := range prog.Fns {
					if f.Implements == nil || f.Proof || core.Foreign(f.Pos.File) {
						continue
					}
					if bad, _ := interp.Counterexample(prog, f); bad != "" {
						t.Errorf("proved a wrong program: %s (%s)", bad, where[i])
					}
				}
				t.Logf("still right: %s", where[i])
			}
			t.Logf("%d refused, %d proved and still right, of %d", refused, len(order)-refused, len(mutants))
		})
	}
}

func TestKernelRefusesAlteredProofs(t *testing.T) {
	prog, d := frontend.Load(&frontend.Package{Files: load(t, samples[0])}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	r := rand.New(rand.NewSource(1))
	for _, o := range verify.Obligations(prog, false) {
		wrong := kernel.Sequent{Hyps: o.Sequent.Hyps, Goal: kernel.False()}
		if p := prover.Prove(o.Env, o.Sequent); kernel.Check(o.Env, wrong, p) == nil && reachable(o) {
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
		}
	}
}

func reachable(o *verify.Obligation) bool {
	return prover.Prove(o.Env, kernel.Sequent{Hyps: o.Sequent.Hyps, Goal: kernel.False()}) == nil
}

func TestMachineCodeAgreesWithInterpreter(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("programs run on ARM64 only")
	}
	files := map[string]string{
		"ops.spec": `
spec ops(a: int, b: int) -> int:
    require -1000 <= a <= 1000 and 0 <= b <= 1000
    return (a * b - a + b // 7 + b % 7) * (-1) if a < b and not (a == 3 or b == 5) else a - b
spec even(n: int) -> bool:
    require n >= 0
    return n % 2 == 0
spec kept(n: int, step: int) -> xs: list[int]:
    require 0 <= n <= 1000 and 0 <= step <= 1000
    check len(xs) == 9 and all(xs[i] == (n * 1000 + step * i) * 3000 for i in range(9))
`,
		"ops.impl": `
fn helper(a: i64, b: i64) -> i64
    requires -1000 <= a <= 1000 and 0 <= b <= 1000
    ensures result == a * b - a
{ let size = a * b
return size - a }
fn ops(a: i64, b: i64) -> i64 implements ops {
    if a < b and not (a == 3 or b == 5) {
        let h = helper(a, b)
        return -(h + b // 7 + b % 7)
    }
    return a - b
}
fn even(n: i64) -> bool implements even { return n % 2 == 0 }
struct Mixed { a: u8, b: u32, c: u16, d: i64 }
fn kept(n: i64, step: i64) -> [i64] implements kept {
    let mut xs: [i64] = []
    for i in range(9)
        invariant len(xs) == i and all(xs[k] == (n * 1000 + step * k) * 3000 for k in range(i))
        invariant all(0 <= x < 4294967296 for x in xs)
    {
        assert 0 <= step * i <= 8000
        xs.push((n * 1000 + step * i) * 3000)
    }
    let nothing: [i64] = []
    xs.reserve(20)
    xs.append(nothing)
    let mut mixed: [Mixed] = []
    let mut shorts: [u16] = []
    let mut words: [u32] = []
    for i in range(len(xs))
        invariant len(mixed) == i and len(shorts) == i and len(words) == i
        invariant all(mixed[k].a == xs[k] % 256 and mixed[k].b == xs[k] and mixed[k].c == xs[k] % 65536 and mixed[k].d == xs[k] for k in range(i))
        invariant all(shorts[k] == xs[k] % 65536 and words[k] == xs[k] for k in range(i))
    {
        mixed.push(Mixed(xs[i] % 256, xs[i], xs[i] % 65536, xs[i]))
        shorts.push(xs[i] % 65536)
        words.push(xs[i])
    }
    let mut out: [i64] = []
    for i in range(len(xs))
        invariant len(out) == i and all(out[k] == xs[k] for k in range(i))
    {
        let m = mixed[i].clone()
        let d = m.a + m.b + m.c - m.a - m.c
        out.push(d - shorts[i] + m.c + words[i] - m.d)
    }
    return out
}
`}
	files["floats.spec"] = "spec floats(xs: list[int]) -> out: list[int]:\n check len(out) >= 0\n"
	files["floats.impl"] = floats
	files["crews.spec"] = "spec crews(xs: list[int]) -> out: list[int]:\n check len(out) >= 0\n"
	files["crews.impl"] = crews
	files["mixed.spec"] = "spec mixed(xs: list[int]) -> out: list[int]:\n check len(out) >= 0\n"
	files["mixed.impl"] = mixed
	files["longs.spec"] = "spec longs(xs: list[int]) -> out: list[int]:\n check len(out) >= 0\n"
	files["longs.impl"] = longs
	files["above.spec"] = "spec above(n: int) -> int:\n require n >= 0\n return 0x8000000000000000 + n\n"
	files["above.impl"] = "fn above(n: i64) -> u64 implements above { return 0x8000000000000000 + n }\n"
	sources := []map[string]string{files}
	for _, p := range samples {
		sources = append(sources, load(t, p))
	}
	r := rand.New(rand.NewSource(7))
	defer func(n int) { interp.Budget = n }(interp.Budget)
	interp.Budget *= 100
	for _, s := range sources {
		prog, d := frontend.Load(&frontend.Package{Files: s}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		for _, f := range prog.Fns {
			if f.Implements == nil || f.Proof || core.Foreign(f.Pos.File) {
				continue
			}
			if f.Name == "floats" {
				if list, err := arm64.Listing(prog, f); err != nil || strings.Count(list, "= map") != 8 {
					t.Errorf("%d loops of floats run two rounds at a time, not 8: %v", strings.Count(list, "= map"), err)
				}
			}
			code, err := executable(prog, f, true, Host())
			if errors.Is(err, nil) {
				compare(t, r, prog, f, code)
			} else if f.Name != "find" {
				t.Error(err)
			}
		}
	}
}

func compare(t *testing.T, r *rand.Rand, prog *core.Program, f *core.Fn, exe []byte) {
	path := filepath.Join(t.TempDir(), f.Name)
	if err := os.WriteFile(path, exe, 0o755); err != nil {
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
		out, err := exec.Command(path, text...).Output()
		ok, _ := interp.Admits(prog, f.Implements, args)
		if !ok {
			var exit *exec.ExitError
			if !errors.As(err, &exit) || exit.ExitCode() != arm64.ExitPrecondition {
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
		if got := strings.TrimSpace(string(out)); got != plain {
			t.Fatalf("%s %v: machine code gives %s, interpreter %s", f.Name, text, got, plain)
		}
	}
}

// Programs that read and write bytes, run as machine code on inputs pieced
// together from the literals of their specs.
func TestProgramsAgreeWithSpecs(t *testing.T) {
	if runtime.GOARCH != "arm64" {
		t.Skip("programs run on ARM64 only")
	}
	for dir, name := range map[string]string{"ledger": "ledger", "json": "compact", "words": "words", "rooms": "rooms", "shop": "shop"} {
		t.Run(dir, func(t *testing.T) {
			t.Parallel()
			prog, d := frontend.Load(&frontend.Package{Files: load(t, "../../examples/"+dir)}, std.Module)
			if d != nil {
				t.Fatal(d)
			}
			f := prog.Fn(name)
			code, err := executable(prog, f, true, Host())
			if err != nil {
				t.Fatal(err)
			}
			path := filepath.Join(t.TempDir(), name)
			if err := os.WriteFile(path, code, 0o755); err != nil {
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
	if runtime.GOARCH != "arm64" {
		t.Skip("programs run on ARM64 only")
	}
	dir := write(t, map[string]string{
		"a.spec": "spec same(n: int) -> int:\n require n >= 0\n return n\n",
		"a.impl": "fn same(n: i64) -> i64 implements same decreases n { if n == 0 { return 0 }\nlet m = same(n - 1)\nreturn m + 1 }",
	})
	exe := filepath.Join(dir, "same")
	if r, err := Build(dir, "same", exe, false, Host()); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	if out, err := exec.Command(exe, "10000").Output(); err != nil || string(out) != "10000\n" {
		t.Fatalf("got %q, %v", out, err)
	}
	var exit *exec.ExitError
	if _, err := exec.Command(exe, "100000000").Output(); !errors.As(err, &exit) || exit.ExitCode() != arm64.ExitNoStack {
		t.Fatalf("got %v", err)
	}
}
