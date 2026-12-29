package toolchain

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// Loops over lists of numbers and floats run several rounds in one register, and give what
// they give one round at a time, for any length. Each has the step that it becomes.
//
// [spec: building/optimizations-keep-the-meaning]
func TestLoopsOverWords(t *testing.T) {
	t.Parallel()
	const word = "0x10000000000000000"
	loops := []struct{ name, takes, code, step string }{
		{"added", "a: List[u64]", "mut s: u64 = 5\n    for x in a:\n        s = (s + x) % " + word + "\n    out.push(s % 1000003)", "weave"},
		{"less", "a: List[u64]", "mut s: u64 = 5\n    for x in a:\n        s = (s - x) % " + word + "\n    out.push(s % 1000003)", "weave"},
		{"every", "a: List[u64]", "mut s: u64 = 0xffffffffffffffff\n    for x in a:\n        s = s & (x | 5)\n    out.push(s % 1000003)", "weave"},
		{"either", "a: List[u64], b: List[u64]", "mut s: u64 = 5\n    mut z: u64 = 0\n    for i in range(len(a)):\n        s = s ^ a[i]\n        z = z | b[i] >> 7\n    out.push(s % 1000003 ^ z % 1000003)", "weave"},
		{"largest", "n: List[int]", "mut m = -4000000000000000000\n    for x in n:\n        if x > m:\n            m = x\n    out.push(m)", "weave"},
		{"smallest", "a: List[u64]", "mut m: u64 = 0xffffffffffffffff\n    for x in a:\n        if x < m:\n            m = x\n    out.push(m % 1000003)", "weave"},
		{"equals", "a: List[u64], b: List[u64]", "mut s = 0\n    for i in range(len(a)):\n        if a[i] == b[i]:\n            s += 1\n    out.push(s)", "weave"},
		{"above", "n: List[int]", "mut s = 0\n    for x in n:\n        if x > 3:\n            s += x\n    out.push(s % 1000003)", ""},
		{"ones", "a: List[u64], b: List[u64]", "mut s = 0\n    for i in range(len(a)):\n        s += bits.countOnes64(a[i] & b[i])\n    out.push(s)", "weave"},
		{"places", "a: List[u64]", "mut s: u64 = 0\n    for i, x in a:\n        s = (s + x * i) % " + word + "\n    out.push(s % 1000003)", "weave"},
		{"joint", "a: List[u64], b: List[u64], mut to: List[u64]", "for i in range(len(a)):\n        to[i] = a[i] & b[i]", "map"},
		{"rounds", "mut to: List[u64]", "for i in range(len(to)):\n        to[i] = i", "map"},
		{"inPlace", "b: List[u64], mut to: List[u64]", "for i in range(len(b)):\n        to[i] = (to[i] * b[i] + i) % " + word, "map"},
		{"halves", "c: List[u32], mut few: List[u32]", "for i in range(len(c)):\n        few[i] = (few[i] * c[i] + 7) % " + word + " & 0xffffffff", "map"},
		{"halfOfAll", "a: List[u64], mut few: List[u32]", "for i in range(len(a)):\n        few[i] = a[i] >> 32", "map"},
		{"scaled", "p: List[f64], mut q: List[f64]", "for i in range(len(p)):\n        q[i] = q[i] + p[i] * 0.3", "map"},
		{"chosen", "p: List[f64], mut q: List[f64]", "for i in range(len(p)):\n        q[i] = p[i] if p[i] < q[i] else -q[i]", "map"},
		{"asBits", "p: List[f64], q: List[f64]", "mut s: u64 = 9\n    for i in range(len(p)):\n        s = (s - f64.bits((p[i] - p[i]) / (q[i] - q[i]))) % " + word + "\n    out.push(s % 1000003)", "weave"},
		{"inTurn", "p: List[f64], q: List[f64]", "mut s = 0.1\n    for i in range(len(p)):\n        s += p[i] / (q[i] * q[i] + 1.5)\n    out.push(f64.bits(s) % 1000003)", "weave"},
	}
	var code strings.Builder
	code.WriteString("use std::math::bits\n\nimpl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n")
	made := map[string]string{
		"a": "[wordOf(x, 11) for x in xs]", "b": "[wordOf(x, 3) for x in xs]", "c": "[wordOf(x, 5) & 0xffffffff for x in xs]", "n": "[x * 7 - 40 for x in xs]",
		"p": "[f64(x) / 7.0 for x in xs]", "to": "[wordOf(x, 8) for x in xs]", "few": "[wordOf(x, 2) & 0xffffffff for x in xs]", "q": "[f64(x * x) / 3.0 for x in xs]",
	}
	for i, l := range loops {
		var gives []string
		for _, p := range strings.Split(l.takes, ", ") {
			name, of, _ := strings.Cut(strings.TrimPrefix(p, "mut "), ": ")
			change := ""
			if strings.HasPrefix(p, "mut ") {
				change = "mut "
			}
			fmt.Fprintf(&code, "    %s%s%d: %s = %s\n", change, name, i, of, made[name])
			gives = append(gives, fmt.Sprintf("%s%s%d", change, name, i))
		}
		fmt.Fprintf(&code, "    %s(%s, mut out)\n", l.name, strings.Join(gives, ", "))
		for _, g := range gives {
			if name, changed := strings.CutPrefix(g, "mut "); changed {
				see := "x % 1000003"
				if strings.HasPrefix(name, "q") {
					see = "f64.bits(x) % 1000003"
				}
				fmt.Fprintf(&code, "    for x in %s:\n        out.push(%s)\n", name, see)
			}
		}
	}
	code.WriteString("    return out\n\nfn wordOf(x: int, by: int) -> u64:\n    n = x & 0xffff\n    if n % 5 == 0:\n        return 0xffffffffffffffff\n    return n * by * 0x9e3779b97f4a7c15 % " + word + "\n")
	for _, l := range loops {
		fmt.Fprintf(&code, "\nfn %s(%s, mut out: List[int]):\n    %s\n", l.name, l.takes, l.code)
	}
	r := rand.New(rand.NewSource(1))
	var inputs [][]int64
	for n := range 36 {
		xs := make([]int64, n)
		for i := range xs {
			xs[i] = r.Int63n(200) - 60
		}
		inputs = append(inputs, xs)
	}
	c, err := compared(code.String(), inputs)
	if err != nil {
		t.Fatalf("%v\n%s", err, code.String())
	}
	target := tested(t)
	n, xs, wrong, err := c.differs(t.TempDir(), target, nil)
	if err != nil || wrong != "" || n != len(inputs) {
		t.Errorf("%d inputs of %d ran: %v; for %v %s", n, len(inputs), err, xs, wrong)
	}
	// The step stands in the function that has the loop, wherever that was put.
	list, err := native.Listing(c.prog, c.f, limits(target))
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]int{}
	for _, l := range loops {
		want[l.step]++
	}
	for _, step := range []string{"weave", "map"} {
		if got := strings.Count(list, "= "+step+" "); got < want[step] {
			t.Errorf("%d loops become a %q, not %d", got, step, want[step])
		}
	}
}

// What a function requires bounds its numbers, and a product of two halves takes one
// multiplication. With numbers one beside those that fit, the results stay the same.
func TestRequiredBounds(t *testing.T) {
	t.Parallel()
	var code strings.Builder
	code.WriteString("impl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n    mut to: List[u64] = [0 for _ in xs]\n")
	mosts := []string{"1000", "65520", "65535", "65536", "4294967200", "4294967295", "4294967296", "1099511627776"}
	for i, most := range mosts {
		for _, less := range []int{0, 1, 7} {
			fmt.Fprintf(&code, "    fill%d(mut to, %s - %d)\n    for x in to:\n        out.push(x %% 1000003)\n", i, most, less)
		}
	}
	code.WriteString("    for by in [4294967295, 4294967296, 1099511627779, 9223372036854775807]:\n        out.push(times(to, by) % 1000003)\n")
	code.WriteString("    return out\n")
	for i, most := range mosts {
		fmt.Fprintf(&code, `
fn fill%d(mut to: List[u64], from: int):
    require len(to) <= 100 and 0 <= from <= %s
    for i in range(len(to)):
        to[i] = (to[i] + (i + from) * (i + from + 1)) %% 0x10000000000000000
`, i, most)
	}
	// A test with numbers so large that their sum has no room says nothing.
	code.WriteString(`
fn times(xs: List[u64], m: int) -> u64:
    if m < 0 or m - 4611686018427387909 >= 4611686018427387909:
        return 1
    by: u64 = m
    mut sum: u64 = 0
    for x in xs:
        sum = (sum + x % 0x100000000 * by) % 0x10000000000000000
    return sum
`)
	inputs := [][]int64{nil}
	for n := range 20 {
		inputs = append(inputs, make([]int64, n+1))
	}
	c, err := compared(code.String(), inputs)
	if err != nil {
		t.Fatal(err)
	}
	if n, xs, wrong, err := c.differs(t.TempDir(), tested(t), nil); err != nil || wrong != "" || n != len(inputs) {
		t.Errorf("%d inputs of %d ran: %v; for %v %s", n, len(inputs), err, xs, wrong)
	}
}

// A search that reads bytes behind the round that it is in needs no look at the page if all
// of them are in the list. Some of that is known from what a function requires, a test ahead
// of the loop, or the list that a part was taken of.
func TestSearchesKnowTheirLists(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, code string }{
		{"what is required", `
fn same(s: bytes, part: bytes, at: int) -> int:
    require 0 <= at <= len(s) - len(part)
    mut k = 0
    while k < len(part) and s[at + k] == part[k]:
        decreases len(part) - k
        k += 1
    return k

impl f(xs: bytes, ys: bytes) -> int:
    return same(xs, ys, 3) if len(xs) - len(ys) >= 3 else 0`},
		{"a test ahead of the loop", `
impl f(xs: bytes, ys: bytes) -> int:
    if len(ys) + 3 > len(xs):
        return 0
    mut k = 0
    while k < len(ys) and xs[3 + k] == ys[k]:
        decreases len(ys) - k
        k += 1
    return k`},
		{"a part of a list", `
impl f(xs: bytes, ys: bytes) -> int:
    at = len(ys)
    if at > len(xs):
        return 0
    ends: view bytes = xs[at:]
    mut k = 0
    while k < len(ends) and (xs[k] ^ 1 | ends[k] ^ 2) != 0:
        decreases len(ends) - k
        k += 1
    return k`},
		{"the shorter of two", `
impl f(xs: bytes, ys: bytes) -> int:
    n = len(xs) if len(xs) < len(ys) else len(ys)
    mut k = 0
    while k < n and xs[k] == ys[k]:
        decreases n - k
        k += 1
    return k`},
	} {
		files := map[string]string{"a.sa": c.code + "\n", "spec.sa": "fn f(xs: bytes, ys: bytes) -> int:\n    ensure result == result\n"}
		prog, d := frontend.Load(&frontend.Package{Files: files, Shown: true}, std.Module)
		if d != nil {
			t.Errorf("%s: %v", c.name, d)
			continue
		}
		list, err := native.Listing(prog, prog.Fn("f"), limits(tested(t)))
		if err != nil {
			t.Fatal(err)
		}
		found := false
		for line := range strings.Lines(list) {
			found = found || strings.Contains(line, "= scan ") && strings.Contains(line, " <<2")
		}
		if !found {
			t.Errorf("%s: it is not known that all bytes are there\n%s", c.name, list)
		}
	}
}

// Where a recursive function begins with a test that ends it, the function that calls it
// again asks for that itself. What it changes stays as it is then.
func TestEndsOfARecursion(t *testing.T) {
	t.Parallel()
	c, err := compared(`impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    for x in xs:
        some = joined(x & 7, mut out)
        out.push(some)
        none = joined(0, mut out)
        out.push(none)
        out.push(pairs(x & 15))
    return out

fn joined(depth: int, mut seen: List[int]) -> int:
    decreases depth
    if depth <= 0:
        return -3
    left = joined(depth - 1, mut seen)
    if depth & 1 == 1:
        seen.push(left)
    right = joined(depth - 2, mut seen)
    seen.push(right * depth)
    return left + right

fn pairs(n: int) -> int:
    decreases n
    if n < 2:
        return n
    return pairs(n - 1) + pairs(n - 2)
`, [][]int64{nil, {0}, {1}, {2}, {3, 7}, {15, 6, 5}, {14, 4}})
	if err != nil {
		t.Fatal(err)
	}
	target := tested(t)
	if n, xs, wrong, err := c.differs(t.TempDir(), target, nil); err != nil || wrong != "" || n != 7 {
		t.Errorf("%d inputs of 7 ran: %v; for %v %s", n, err, xs, wrong)
	}
	list, err := native.Listing(c.prog, c.f, limits(target))
	if err != nil {
		t.Fatal(err)
	}
	_, body, _ := strings.Cut(list, "\npairs:")
	body, _, _ = strings.Cut(body, "\n\n")
	if tests, calls := strings.Count(body, "\n  if "), strings.Count(body, `call "pairs"`); tests != 3 || calls != 2 {
		t.Errorf("%d calls stand behind %d tests, not 2 behind 3:\n%s", calls, tests, body)
	}
}

// Which of two numbers is the smaller one cannot be guessed, so that is a choice also where
// another test ahead of it leads to the same place. Whether they are the same can be.
func TestChoices(t *testing.T) {
	t.Parallel()
	for _, c := range []struct {
		test string
		want int
	}{{"to[at] < to[at + 1]", 1}, {"to[at] == to[at + 1]", 0}} {
		code := fmt.Sprintf(`
impl f(xs: List[int]) -> List[int]:
    mut to = xs.clone()
    mut root = 0
    while root < len(to) // 2:
        decreases len(to) - root
        invariant 0 <= root
        mut at = 2 * root + 1
        if at + 1 < len(to) and %s:
            at += 1
        to[root] = to[at] ^ root
        root = at
    return to
`, c.test)
		var inputs [][]int64
		for n := range 40 {
			var xs []int64
			for i := range n {
				xs = append(xs, int64(i*i*7%11))
			}
			inputs = append(inputs, xs)
		}
		p, err := compared(code, inputs)
		if err != nil {
			t.Fatal(err)
		}
		list, err := native.Listing(p.prog, p.prog.Fn("f"), limits(tested(t)))
		if err != nil {
			t.Fatal(err)
		}
		_, list, _ = strings.Cut(list, "\nf:")
		if got := strings.Count(list, "= select "); got != c.want {
			t.Errorf("%s: %d choices and not %d\n%s", c.test, got, c.want, list)
		}
		if n, xs, wrong, err := p.differs(t.TempDir(), tested(t), nil); err != nil || wrong != "" || n != len(inputs) {
			t.Errorf("%d inputs of %d ran: %v; for %v %s", n, len(inputs), err, xs, wrong)
		}
	}
}

// The blocks of a loop stand one behind the other, also if one of them is seldom reached and
// leads back into it. Else each round jumps to a place far away and back.
func TestLoopsStayTogether(t *testing.T) {
	t.Parallel()
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": "fn f(n: int) -> out: List[int]:\n    ensure len(out) >= 0\n", "a.sa": `
impl f(n: int) -> List[int]:
    mut out: List[int] = []
    for i in range(n):
        if i % 7 == 0:
            out.push(n)
        out.push(i ^ n)
    for i in range(n):
        if i % 3 == 0:
            out.push(i)
        out.push(i * i % 1000)
    return out
`}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	list, err := native.Listing(prog, prog.Fn("f"), limits(tested(t)))
	if err != nil {
		t.Fatal(err)
	}
	_, list, _ = strings.Cut(list, "\nf:")
	begins, was := 0, 0
	for line := range strings.Lines(list) {
		var block, depth int
		if n, _ := fmt.Sscanf(line, " b%d (depth %d)", &block, &depth); n == 2 {
			if depth > was {
				begins++
			}
			was = depth
		}
	}
	if begins != 2 {
		t.Errorf("two loops stand in %d places\n%s", begins, list)
	}
}
