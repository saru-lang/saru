package toolchain

import (
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// Promises and proofs can speak of what a fn gives that has only ensure lines,
// though nothing says what that is. Its impl must not make use of that.
func TestFunctionsWithoutABody(t *testing.T) {
	t.Parallel()
	const spec = `
fn weight(c: int) -> int:
    ensure 0 <= result < 10

fn total(s: bytes, n: int) -> int:
    decreases n
    return 0 if n <= 0 or n > len(s) else total(s, n - 1) + weight(s[n - 1])

law small(s: bytes, n: int):
    require 0 <= n and all(0 <= c < 256 for c in s)
    ensure 0 <= total(s, n) <= 10 * n
`
	const impl = `
fn weights() -> view List[int]:
    ensure len(result) == 4 and all(0 <= w < 10 for w in result)
    return [3, 1, 4, 1]
impl weight(c: int) -> int:
    return weights()[0 if c < 0 else c % 4]
impl total(s: bytes, n: int) -> int:
    if n <= 0 or n > len(s):
        return 0
    mut sum = 0
    for i in range(n):
        invariant sum == total(s, i) and 0 <= sum <= 10 * i
        proof:
            small(s, i + 1)
        sum += weight(s[i])
    return sum
proof small(s: bytes, n: int):
    decreases n
    if n > 0:
        small(s, n - 1)
`
	for _, c := range []struct{ name, spec, impl, code string }{
		{"right", spec, impl, ""},
		{"another value", spec, strings.Replace(impl, "sum += weight(s[i])", "sum += weight(s[i] + 1)", 1), "unproved"},
		{"a broken promise", spec, strings.Replace(impl, "[3, 1, 4, 1]", "[3, 1, 14, 1]", 1), "unproved"},
		{"an impl that rests on itself", `
fn odd(c: int) -> int:
    ensure result < result
`, `
impl odd(c: int) -> int:
    proof:
        assert odd(c) == odd(c)
    return c
`, "unproved"},
		{"in a roundabout way", `
fn odd(c: int) -> int:
    ensure result < result
fn twice(c: int) -> int:
    return odd(c) + odd(c)
`, `
lemma all_(c: int):
    ensure twice(c) == twice(c)
    pass
impl odd(c: int) -> int:
    proof:
        all_(c)
    return c
`, "unproved"},
		{"in the code for any type", `
fn odd(c: int) -> int:
    ensure result < result
`, `
fn same[T](x: T, c: int) -> int:
    ensure result == c and result < result
    proof:
        assert odd(c) == odd(c)
    return c
impl odd(c: int) -> int:
    return same(true, c)
`, "unproved"},
		{"two that rest on each other", `
fn odd(c: int) -> int:
    ensure result < result
fn even(c: int) -> int:
    ensure result < result
`, `
impl odd(c: int) -> int:
    proof:
        assert even(c) == even(c)
    return c
impl even(c: int) -> int:
    proof:
        assert odd(c) == odd(c)
    return c
`, "unproved"},
		{"a number that code cannot have", `
fn odd(c: int) -> int:
    ensure c < 0x8000000000000000
law wrong():
    ensure false
`, `
impl odd(c: int) -> int:
    return c
proof wrong():
    assert odd(0x8000000000000000) == odd(0x8000000000000000)
`, "unproved"},
		{"a list", `
fn first(s: bytes) -> int:
    ensure result < 256
law byte(s: bytes):
    require all(0 <= c < 256 for c in s) and len(s) < 1000
    ensure first(s) < 256
`, `
impl first(s: bytes) -> int:
    if len(s) > 0:
        return s[0]
    return 0
proof byte(s: bytes):
    pass
`, ""},
		{"a list that code cannot have", `
fn first(s: bytes) -> int:
    ensure s == [] or s[0] < 256
law wrong():
    ensure false
`, `
impl first(s: bytes) -> int:
    return 0
proof wrong():
    assert first([300]) == first([300])
`, "unproved"},
		{"a record with a list in it", `
type Word(text: bytes, at: int)
fn weigh(w: Word) -> int:
    ensure 0 <= result < 100
law light(a: Word, b: Word):
    require 0 <= a.at < 10 and all(0 <= c < 256 for c in a.text) and len(a.text) < 1000 and a == b
    ensure weigh(a) == weigh(b) and weigh(a) < 100
`, `
impl weigh(w: Word) -> int:
    return len(w.text) % 100
proof light(a: Word, b: Word):
    pass
`, ""},
		{"an f64", `
use std::math
fn wave(x: f64) -> f64:
    ensure result == math.sin(x)
`, `
use std::math
impl wave(x: f64) -> f64:
    return math.sin(x)
`, ""},
		{"another f64", `
use std::math
fn wave(x: f64) -> f64:
    ensure result == math.sin(x)
`, `
use std::math
impl wave(x: f64) -> f64:
    return math.cos(x)
`, "unproved"},
		{"code for any type", `
fn first[T](xs: List[T], x: T) -> int:
    ensure 0 <= result <= len(xs)
law fits(xs: List[int]):
    require len(xs) < 1000 and all(0 <= x < 1000 for x in xs)
    ensure first(xs, 0) <= 1000
`, `
impl first[T](xs: List[T], x: T) -> int:
    return 0
proof fits(xs: List[int]):
    pass
`, ""},
		{"a type that is not known", `
fn first[T](xs: List[T], x: T) -> int:
    ensure 0 <= result <= len(xs)
law same[T](xs: List[T], x: T):
    ensure first(xs, x) == first(xs, x)
`, `
impl first[T](xs: List[T], x: T) -> int:
    return 0
proof same[T](xs: List[T], x: T):
    pass
`, "type"},
		{"a number that code keeps in fewer bytes", `
type Mark(code: int):
    invariant 0 <= self.code < 1000
fn weigh(m: Mark) -> int:
    ensure 0 <= result < 10
law light(a: Mark, b: Mark):
    require 0 <= a.code < 1000 and a == b
    ensure weigh(a) == weigh(b) and weigh(a) < 10
`, `
impl Mark:
    code: u32
impl weigh(m: Mark) -> int:
    return m.code % 10
proof light(a: Mark, b: Mark):
    pass
`, ""},
		{"a type that stands for another", `
type Mark(code: int)
fn weigh(m: Mark) -> int:
    ensure 0 <= result < 10
law light(a: Mark):
    ensure weigh(a) == weigh(a)
`, `
impl Mark:
    low: u32
    high: u32
    represents Mark(self.low + self.high)
impl weigh(m: Mark) -> int:
    return m.low % 10
proof light(a: Mark):
    pass
`, "type"},
		{"a map", `
fn some(m: Map[int, int]) -> int:
    ensure result >= 0
law same(m: Map[int, int]):
    ensure some(m) == some(m)
`, `
impl some(m: Map[int, int]) -> int:
    return 0
proof same(m: Map[int, int]):
    pass
`, "type"},
		{"chance", `
use std::random::seeded
fn odd(c: int) -> int:
    ensure result >= 0
law same(c: int):
    ensure odd(c) == odd(c)
`, `
use std::random::seeded
impl odd(c: int) -> int:
    mut r = seeded.Generator.random()
    x = r.below(5)
    return x
proof same(c: int):
    pass
`, "effect"},
		{"chance that no promise speaks of", `
use std::random::seeded
fn odd(c: int) -> int:
    ensure result >= 0
`, `
use std::random::seeded
impl odd(c: int) -> int:
    mut r = seeded.Generator.random()
    x = r.below(5)
    return x
`, ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			files := map[string]string{"spec.sa": c.spec, "a.sa": c.impl}
			r := check(t, files)
			if c.code == "" {
				for _, d := range r.Diagnostics {
					t.Error(d)
				}
			} else if !slices.ContainsFunc(r.Diagnostics, func(d *core.Diagnostic) bool { return d.Code == c.code }) {
				t.Fatal(r.Diagnostics)
			}
		})
	}
}

// An ensure only adds to what is known of a function, and opaque hides how it says
// its answer.
func TestEnsureHidesNothing(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, before, ensure, code string }{
		{"no ensure", "fn", "", ""},
		{"an ensure", "fn", "    ensure result > 0\n", ""},
		{"opaque", "opaque fn", "    ensure result > 0\n", "unproved"},
	} {
		t.Run(c.name, func(t *testing.T) {
			r := check(t, map[string]string{"a.sa": c.before + ` g(n: int) -> int:
` + c.ensure + `    return n + 1 if 0 <= n <= 1000 else 1

fn f() -> int:
    ensure result == 4
    x = g(3)
    assert x == 4
    return x
`})
			if c.code == "" && len(r.Diagnostics) > 0 || c.code != "" && (len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != c.code) {
				t.Error(r.Diagnostics)
			}
		})
	}
}

// What a helper is said to give is shown whether code, a proof or nothing uses it.
func TestWrongEnsureOfAHelper(t *testing.T) {
	t.Parallel()
	for _, use := range []string{"", "lemma wrong():\n    ensure g(7) < 5\n    pass\n", "fn f() -> int:\n    return g(7)\n"} {
		r := check(t, map[string]string{"a.sa": `fn g(n: int) -> int:
    require 0 <= n <= 1000
    ensure result > 0 and result < 5
    return n + 1

` + use})
		if len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != "unproved" || r.Diagnostics[0].Pos.Line > 4 {
			t.Error(use, r.Diagnostics)
		}
	}
}

// Whether require or ensure stands first changes nothing.
func TestRequireAndEnsureInAnyOrder(t *testing.T) {
	t.Parallel()
	const require, ensure = "    require 0 < n\n", "    ensure result >= 1\n"
	for _, lines := range []string{require + ensure, ensure + require} {
		spec := "fn g(n: int) -> int:\n" + lines + "    return n\nlaw all_(n: int):\n    ensure g(n) >= 1\n"
		r := check(t, map[string]string{"spec.sa": spec, "a.sa": "impl g(n: int) -> int:\n    return n\nproof all_(n: int):\n    pass\n"})
		if len(r.Diagnostics) != 1 || r.Diagnostics[0].Code != "unproved" {
			t.Error(lines, r.Diagnostics)
		}
	}
}

func TestOpaqueNeedsABody(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": "opaque fn g(n: int) -> int:\n    ensure result == n\n"})
	if len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != "syntax" {
		t.Error(r.Diagnostics)
	}
}
