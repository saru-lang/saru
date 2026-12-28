package toolchain

import (
	"strings"
	"testing"
)

const summing = `fn total(values: List[int], n: int, step: fn(int) -> int) -> int:
    decreases n
    if n <= 0 or n > len(values):
        return 0
    return total(values, n - 1, step) + step(values[n - 1])
fn through(k: int, values: List[int]) -> int:
    return total(values, len(values), fn(v) = v + k)
`

const followedBy = `fn followed(values: List[int], f: fn(int) -> int, g: fn(int) -> int) -> int:
    return total(values, len(values), fn(v) = g(f(v)))
`

const onwards = `type Way = Start | Right(before: Way, at: int)
fn onward(w: Way, v: int) -> int:
    return v if w is Start else v + 1
fn along(w: Way, values: List[int]) -> int:
    return total(values, len(values), fn(v) = onward(w, v))
`

const towers = `fn each(n: int, f: fn(int) -> fn(int) -> int) -> int:
    decreases n
    if n <= 0:
        return 0
    return each(n - 1, f) + f(n)(n)
`

// What a nameless function reads can be written in it or stand in a variable, and claims take
// both for the same function, without an induction.
func TestFunctionsWithTheSameRest(t *testing.T) {
	for _, c := range []struct{ name, spec, law, code, says string }{
		{"a number for a variable", summing, "(values: List[int]):\n    ensure through(3, values) == total(values, len(values), fn(v) = v + 3)", "", ""},
		{"a sum for a variable", summing, "(values: List[int], k: int):\n    ensure through(k + 1, values) == total(values, len(values), fn(v) = v + (k + 1))", "", ""},
		{"another name for what is given", summing, "(values: List[int], k: int):\n    ensure through(k, values) == total(values, len(values), fn(w) = w + k)", "", ""},
		{"a value that is made", summing + onwards, "(values: List[int], w: Way, k: int):\n    ensure along(Right(w, k), values) == total(values, len(values), fn(v) = onward(Right(w, k), v))", "", ""},
		{"an element of a list", summing, "(values: List[int], ks: List[int]):\n    require len(ks) > 0\n    ensure through(ks[0], values) == total(values, len(values), fn(v) = v + ks[0])", "", ""},
		{"one within another", towers, "(n: int, k: int, j: int):\n    require j == k * 2\n    ensure each(n, fn(a) = fn(b) = a * 3 + b + k * 2) == each(n, fn(a) = fn(b) = a * 3 + b + j)", "", ""},
		{"one that calls the one which it is given", summing + followedBy, "(values: List[int], k: int):\n    ensure followed(values, fn(v) = v * k, fn(v) = v + 1) == total(values, len(values), fn(v) = v * k + 1)", "", ""},
		{"one that calls two in the wrong order", summing + followedBy, "(values: List[int], k: int):\n    ensure followed(values, fn(v) = v * k, fn(v) = v + 1) == total(values, len(values), fn(v) = (v + 1) * k)", "unproved", ""},
		{"a name for all that hides another", summing, "(values: List[int], k: int):\n    ensure total(values, len(values), fn(v) = 1 if all(v > k for v in values) else v) == total(values, len(values), fn(w) = 1 if all(w > k for v in values) else w)", "unproved", ""},
		{"another number", summing, "(values: List[int]):\n    ensure through(3, values) == total(values, len(values), fn(v) = v + 4)", "unproved", ""},
		{"a part that is what is given", summing, "(values: List[int], k: int):\n    ensure through(k, values) == total(values, len(values), fn(v) = v + v)", "unproved", ""},
		{"parts that change places", summing, "(values: List[int], a: int, b: int):\n    ensure total(values, len(values), fn(v) = v * a + b) == total(values, len(values), fn(v) = v * b + a)", "unproved", ""},
		{"a part of the inner one that reads what the outer is given", towers, "(n: int, k: int):\n    ensure each(n, fn(a) = fn(b) = a * 3 + b) == each(n, fn(a) = fn(b) = k * 3 + b)", "unproved", ""},
		{"a name that is given twice", towers, "(n: int):\n    ensure each(n, fn(a) = fn(b) = a + 1) == each(n, fn(a) = fn(a) = a + 2)", "unproved", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			settles(t, map[string]string{"spec.sa": c.spec + "law here" + c.law + "\n", "a.sa": "proof here" + c.law[:strings.Index(c.law, "\n")] + "\n    pass\n"}, c.code, c.says)
		})
	}
}

// A function holds what a variable had when it was made, and what its body needs is asked for the
// body as it is written.
func TestWhatFunctionsHold(t *testing.T) {
	const taken = "fn twice(f: fn(int) -> int, x: int) -> r: int:\n    ensure r == f(x)\n"
	// The two differ in what they read, and do the same.
	const kept = "type Kept(f: fn(int) -> int)\n"
	const apart = "    k = 1\n    j = 3\n    f: fn(int) -> int = fn(v) = v % 10 + k % 2\n    g: fn(int) -> int = fn(v) = v % 10 + j % 2\n"
	const impl = "impl twice(move f: fn(int) -> int, x: int) -> int:\n    return f(x)\n"
	for _, c := range []struct{ name, spec, impl, code, says string }{
		{"a variable before it changes", "fn go(n: int) -> r: int:\n    require 0 <= n < 99\n    ensure r == 2 * n + 2\n", "impl go(n: int) -> int:\n    mut k = n\n    f: fn(int) -> int = fn(x) = x % 100 + k % 100\n    k += 1\n    g: fn(int) -> int = fn(x) = x % 100 + k % 100\n    return f(1) + g(0)\n", "", ""},
		{"a variable after it changes", "fn go(n: int) -> r: bool:\n    require 0 <= n < 99\n    ensure r\n", "impl go(n: int) -> bool:\n    mut k = n\n    f: fn(int) -> int = fn(x) = x % 100 + k % 100\n    k += 1\n    g: fn(int) -> int = fn(x) = x % 100 + k % 100\n    return twice(f, 0) == twice(g, 0)\n", "unproved", ""},
		{"two that a program compares", "fn go(n: int) -> r: bool:\n    ensure r\n", kept + "impl go(n: int) -> bool:\n" + apart + "    return f == g\n", "type", "functions cannot be compared"},
		{"two in a record that a program compares", "fn go(n: int) -> r: bool:\n    ensure r\n", kept + "impl go(n: int) -> bool:\n" + apart + "    return Kept(f) == Kept(g)\n", "type", "functions cannot be compared"},
		{"a hash of one", "fn go(n: int) -> r: bool:\n    ensure r\n", kept + "impl go(n: int) -> bool:\n" + apart + "    return hash(Kept(f)) == hash(Kept(g))\n", "type", "functions cannot be compared"},
		{"two that code for any type compares", "fn go(n: int) -> r: bool:\n    ensure r\n", kept + "fn same[T](a: T, b: T) -> bool:\n    return a == b\nimpl go(n: int) -> bool:\n" + apart + "    return same(Kept(f), Kept(g))\n", "type", "functions cannot be compared"},
		{"an index with no bound", "fn go(xs: List[int]) -> r: int:\n    ensure true\n", "impl go(xs: List[int]) -> int:\n    ys = [x for x in xs]\n    return twice(fn(x) = x % 10 + ys[3] % 10, 0)\n", "unproved", "index"},
		{"what the list reads and what the call does", "fn go(xs: List[int], k: int) -> r: bool:\n    ensure r\n", "fn both(xs: List[int], f: fn(int) -> int) -> int:\n    ys = xs.map(f)\n    return f(1) % 5 + len(ys) % 5\n\nimpl go(xs: List[int], k: int) -> bool:\n    return both(xs, fn(v) = v % 7 + k % 9) == both(xs, fn(w) = w % 7 + k % 9)\n", "", ""},
		{"a quotient of nothing", "fn go(n: int) -> r: int:\n    ensure true\n", "impl go(n: int) -> int:\n    return twice(fn(x) = x % 10 + 100 // n, 0)\n", "unproved", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			settles(t, map[string]string{"spec.sa": taken + c.spec, "a.sa": impl + c.impl}, c.code, c.says)
		})
	}
}
