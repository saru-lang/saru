package toolchain

import (
	"math/big"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/std"
)

const moments = `use std::cmp
use std::ops

const most = 0x7fffffffffffffff
const million = 1000000

type Length(nanos: int) implements cmp.Ordered, ops.Minus, ops.Negative, ops.Plus, ops.Quotient, ops.Rest, ops.Times:
    fn plus(self, b: Length) -> Length:
        require -most <= self.nanos + b.nanos <= most
        return Length(self.nanos + b.nanos)

    fn minus(self, b: Length) -> Length:
        require -most <= self.nanos - b.nanos <= most
        return Length(self.nanos - b.nanos)

    fn times(self, n: int) -> Length:
        require -most <= self.nanos * n <= most
        return Length(self.nanos * n)

    fn quotient(self, n: int) -> Length:
        require 0 < n
        return Length(self.nanos // n)

    fn quotient(self, b: Length) -> int:
        require 0 < b.nanos
        return self.nanos // b.nanos

    fn rest(self, b: Length) -> Length:
        require 0 < b.nanos
        return Length(self.nanos % b.nanos)

    fn negative(self) -> Length:
        require -most <= self.nanos
        return Length(-self.nanos)

    fn before(self, b: Length) -> bool:
        return self.nanos < b.nanos

type Time(nanos: int) implements ops.Minus, ops.Plus:
    fn plus(self, d: Length) -> Time:
        require -most <= self.nanos + d.nanos <= most
        return Time(self.nanos + d.nanos)

    fn minus(self, d: Length) -> Time:
        require -most <= self.nanos - d.nanos <= most
        return Time(self.nanos - d.nanos)

    fn minus(self, b: Time) -> Length:
        require -most <= self.nanos - b.nanos <= most
        return Length(self.nanos - b.nanos)

fn seconds(n: int) -> Length:
    require -million <= n <= million
    return Length(n * 1000000000)
`

const momentsImpl = `impl Length:
    proof oneWay(self, b: Length):
        pass

    proof leadsOn(self, b: Length, c: Length):
        pass

    proof decides(self, b: Length):
        pass
`

// sameInBoth proves a package and compares what fn gives as machine code with what the
// interpreter says.
func sameInBoth(t *testing.T, code, spec, fn string, inputs ...[]int64) {
	t.Helper()
	files := map[string]string{"a.sa": code, "spec.sa": spec}
	for _, d := range check(t, files).Diagnostics {
		t.Error(d, d.Goal)
	}
	prog, d := frontend.Load(&frontend.Package{Files: files, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	exe := program(t, code, spec, fn)
	for _, in := range inputs {
		var args []string
		var values []*interp.Value
		for _, n := range in {
			args, values = append(args, strconv.FormatInt(n, 10)), append(values, &interp.Value{Kind: core.Int, I: big.NewInt(n)})
		}
		want, err := interp.Run(prog, prog.Fn(fn), values)
		if err != nil {
			t.Fatal(err)
		}
		says := want.String()
		if len(want.Parts) > 0 {
			var parts []string
			for _, p := range want.Parts {
				parts = append(parts, p.String())
			}
			says = strings.Join(parts, " ")
		}
		if got, err := output(t, exe, args...); err != nil || strings.TrimSpace(got) != says {
			t.Errorf("%s%v gives %q, %v, and the interpreter %q", fn, in, got, err, says)
		}
	}
}

// Operators of one's own types mean the same in promises and in code, whether it
// is interpreted or compiled.
//
// [spec: operators/same-in-promises-and-code]
func TestOperatorsOfOwnTypes(t *testing.T) {
	t.Parallel()
	const spec = moments + `
fn soon(now: Time) -> Time:
    require 0 <= now.nanos <= 1 << 62
    ensure result == now + 5 * seconds(1) and result - now == seconds(5)

fn late(a: Time, b: Time) -> bool:
    require 0 <= a.nanos and 0 <= b.nanos
    return a - b > 30 * seconds(1)

law thereAndBack(a: Time, d: Length):
    ensure a + d - d == a and a + d - a == d and d + d == 2 * d and d + d == d * 2

fn every(n: int, m: int) -> List[int]:
    require 0 <= n <= 1000 and 0 <= m <= 1000
    ensure len(result) == 12
`
	const code = momentsImpl + `
impl soon(now: Time) -> Time:
    return now + 5 * seconds(1)

proof thereAndBack(a: Time, d: Length):
    pass

impl every(n: int, m: int) -> List[int]:
    zero = Time(0)
    a = zero + seconds(n)
    mut b = zero
    b += seconds(m)
    x = seconds(n)
    y = seconds(m)
    third = x // 3
    into = x // y if m > 0 and y >= seconds(1) else 0
    left = x % (y + seconds(1))
    s = soon(b)
    later = b - a
    return [
        1 if late(a, b) else 0, a.nanos, s.nanos, third.nanos, into, left.nanos, later.nanos,
        1 if x < y else 0, 1 if x <= y else 0, 1 if x > y else 0, 1 if x >= y else 0,
        1 if n > m and a - b > 2 * seconds(1) and -x < y else 0
    ]
`
	sameInBoth(t, code, spec, "every", []int64{0, 0}, []int64{100, 7}, []int64{7, 100}, []int64{31, 1}, []int64{32, 1}, []int64{9, 9})
}

// Generic code adds values of any type whose interface asks for plus, and knows
// the laws that the interface states.
func TestOperatorsOfAnyType(t *testing.T) {
	t.Parallel()
	const spec = `interface Amount:
    fn plus(self, b: Self) -> Self

    law anyOrder(self, b: Self):
        ensure self + b == b + self

type Cents(n: int) implements Amount:
    fn plus(self, b: Cents) -> Cents:
        return Cents((self.n % 1000 + b.n % 1000) % 1000)

type Pair[T](a: T, b: T)

fn joined[T: Amount](p: Pair[T]) -> T:
    return p.a + p.b

law turned[T: Amount](a: T, b: T):
    ensure joined(Pair(a, b)) == joined(Pair(b, a))

fn go(n: int) -> int:
    require 0 <= n < 100
    ensure result == n + 3
`
	const code = `impl Cents:
    proof anyOrder(self, b: Cents):
        pass

proof turned[T: Amount](a: T, b: T):
    a.anyOrder(b)

impl go(n: int) -> int:
    return joined(Pair(Cents(n), Cents(3))).n
`
	sameInBoth(t, code, spec, "go", []int64{3}, []int64{99})
}

// Values that own memory are lent to an operator, and what it gives is freed.
func TestOperatorsOfLargeValues(t *testing.T) {
	t.Parallel()
	const spec = `use std::math::big

fn go(n: int) -> bytes:
    require 0 <= n <= 100
    ensure result == big.format(((n + 1) * 7 - n) // 3, 10)
`
	const code = `use std::math::big

impl go(n: int) -> bytes:
    one = big.Int.from(1)
    a = big.Int.from(n)
    mut b = a + one
    b = b * big.Int.from(7)
    b -= a
    if b > a and not b <= a:
        b = b // (one + one + one)
    return big.format(b, 10)
`
	program(t, code, spec, "go")
	for _, d := range check(t, map[string]string{"a.sa": code, "spec.sa": spec}).Diagnostics {
		t.Error(d, d.Goal)
	}
}

// What cannot be meant is refused with a message that says why.
//
// [spec: operators/refused-with-the-reason]
func TestOperatorsThatAreRefused(t *testing.T) {
	t.Parallel()
	const uses = "use std::cmp\nuse std::ops\n"
	const odd = uses + `type Odd = int implements ops.Plus:
    fn plus(self, b: Odd) -> Odd:
        ensure result == self - b
`
	const oddImpl = `impl Odd:
    n: int
    represents self.n
    invariant -100 < self.n < 100
    impl plus(self, b: Odd) -> Odd:
        return Odd(0)
`
	const ordered = "impl Low:\n    n: int\n    represents self.n\n    impl before(self, b: Low) -> bool:\n        return b.n < self.n\n    proof oneWay(self, b: Low):\n        pass\n    proof leadsOn(self, b: Low, c: Low):\n        pass\n    proof decides(self, b: Low):\n        pass\n"
	for _, c := range []struct{ name, spec, impl, code, says string }{
		{"two times", moments, momentsImpl + "fn go(a: Time, b: Time) -> Time:\n    return a + b\n", "type", "expected Length, found Time; to the right of Time, + takes Length"},
		{"two times in a promise", moments + "law go(a: Time, b: Time):\n    ensure a + b == b\n", momentsImpl, "type", "to the right of Time, + takes Length"},
		{"none of several", moments, momentsImpl + "fn go(a: Time) -> Time:\n    return a - 1\n", "type", "found int; to the right of Time, - takes Time or Length"},
		{"a number on the left of -", moments, momentsImpl + "fn go(a: Length) -> Length:\n    return 1 - a\n", "type", "expected int, found Length"},
		{"a number for which there is none", moments, momentsImpl + "fn go(a: Time) -> Time:\n    return 2 * a\n", "type", "Time has no *; its type gets one with implements ops.Times, of std::ops, and fn times(self, b: ...) -> ..."},
		{"a type without an order", moments, momentsImpl + "fn go(a: Time, b: Time) -> bool:\n    return a <= b\n", "type", "Time has no order for <=; its type gets one with implements cmp.Ordered"},
		{"a method alone", "type P(n: int):\n    fn plus(self, b: P) -> P:\n        return b\n", "fn go(a: P) -> P:\n    return a + a\n", "type", "P has no +"},
		{"what it requires", moments, momentsImpl + "fn go(a: Time, d: Length) -> Time:\n    return a + d\n", "unproved", "precondition"},
		{"an overflow", uses + "type P(n: int) implements ops.Plus:\n    fn plus(self, b: P) -> P:\n        return P(self.n + b.n)\nfn go(a: P) -> P:\n    return a + a\n", "", "unproved", "fits in int"},
		{"itself", uses + "type P(n: int) implements ops.Plus:\n    fn plus(self, b: P) -> P:\n        return self + b\n", "", "termination", "can call itself"},
		{"itself with a measure", uses + "type P(n: int) implements ops.Plus:\n    fn plus(self, b: P) -> P:\n        decreases self.n\n        return self + b\n", "", "unproved", ""},
		{"a circle of two", uses + "type P(n: int) implements ops.Minus, ops.Plus:\n    fn plus(self, b: P) -> P:\n        return self - b\n    fn minus(self, b: P) -> P:\n        return self + b\n", "", "termination", "can call itself"},
		{"a law that needs itself", uses + "type P(n: int) implements ops.Plus:\n    fn plus(self, b: P) -> P:\n        ensure result + b == result\n        return P(0)\n", "", "termination", ""},
		{"a changed operand", uses + "type P(n: int) implements ops.Plus:\n    fn plus(mut self, b: P) -> P:\n        ensure result == b\n", "impl P:\n    impl plus(mut self, b: P) -> P:\n        self.n = 0\n        return b\n", "signature", "only reads what it is given"},
		{"a taken operand", uses + "type P(xs: List[int]) implements ops.Plus:\n    fn plus(self, b: P) -> P:\n        return b\n", "impl P:\n    impl plus(self, take b: P) -> P:\n        return b\n", "signature", "only reads what it is given"},
		{"a taken operand of an interface", "interface Sum:\n    fn plus(self, take b: Self) -> Self\ntype P(xs: List[int]) implements Sum:\n    fn plus(self, b: P) -> P:\n        return b\n", "impl P:\n    impl plus(self, take b: P) -> P:\n        return b\nfn go(a: P) -> P:\n    b = a.clone()\n    return a + b\n", "type", "P has no +"},
		{"a taken operand beside an interface", "interface Sum:\n    fn plus(self, b: Self) -> Self\ntype Q(xs: List[int])\ntype P(xs: List[int]) implements Sum:\n    fn plus(self, b: P) -> P:\n        return b\n    fn plus(self, q: Q) -> P:\n        return P(q.xs)\n", "impl P:\n    impl plus(self, b: P) -> P:\n        return b.clone()\n    impl plus(self, take q: Q) -> P:\n        return P(q.xs.clone())\nfn go(a: P, q: Q) -> P:\n    return a + q\n", "signature", "only reads what it is given"},
		{"two that are alike for one type", uses + "type Bag[T](xs: List[T]) implements ops.Plus:\n    fn plus(self, x: T) -> Bag[T]:\n        return Bag(self.xs + [x])\n    fn plus(self, n: int) -> Bag[T]:\n        return Bag(self.xs[n:])\nfn more[T](b: Bag[T], x: T) -> Bag[T]:\n    return b + x\nfn go(n: int) -> int:\n    return len(more(Bag([1]), n).xs)\n", "impl Bag[T]:\n    impl plus(self, x: T) -> Bag[T]:\n        mut out = self.xs.clone()\n        out.push(x.clone())\n        return Bag(out)\n    impl plus(self, n: int) -> Bag[T]:\n        out = self.xs[n:].clone()\n        return Bag(out)\n", "type", "more than one +"},
		{"one that does not say what it gives", uses + "type P(n: int) implements ops.Plus:\n    fn plus(self, b: P) -> P:\n        ensure result.n >= b.n\n", "impl P:\n    impl plus(self, b: P) -> P:\n        return b\n", "type", "says what it gives"},
		{"another meaning than in promises", odd, oddImpl, "unproved", ""},
		{"another order than in promises", uses + "type Low = int implements cmp.Ordered:\n    fn before(self, b: Low) -> bool:\n        ensure result == (b < self)\n", ordered, "unproved", ""},
		{"two for one type", uses + "type P(n: int) implements ops.Plus:\n    fn plus(self, b: P) -> P:\n        return b\n    fn plus(self, c: P) -> P:\n        return c\n", "", "duplicate", "declared twice"},
		{"no method", uses + "type P(n: int) implements ops.Plus\n", "", "missing-method", "needs fn plus"},
		{"any type that has one", uses, "fn go[T: ops.Plus](a: T) -> T:\n    return a + a\n", "type", "leaves types open"},
		{"the order of any type", uses, "fn go[T: cmp.Ordered](a: T, b: T) -> bool:\n    return a < b\n", "type", "write a.before(b)"},
		{"a number ahead of any type", "interface Sized:\n    fn times(self, n: int) -> Self\n", "fn go[T: Sized](a: T) -> T:\n    return 2 * a\n", "type", "a number stands to the right of a T"},
		{"a law where types are open", "interface Odd[B]:\n    law same(self):\n        ensure true\n", "", "syntax", "leaves types open"},
		{"one that uses the system", uses + "type P(n: int) implements ops.Plus:\n    fn plus(self, b: P) -> P:\n        return b\n", "use std::log\nimpl P:\n    impl plus(self, b: P) -> P:\n        log.print(\"added\")\n        return b\n", "effect", "it only computes"},
		{"an operator on bits", moments, momentsImpl + "fn go(a: Length) -> Length:\n    return a & a\n", "type", "expected int, found Length"},
	} {
		t.Run(c.name, func(t *testing.T) { settles(t, map[string]string{"spec.sa": c.spec, "a.sa": c.impl}, c.code, c.says) })
	}
}

// What others can use of a type includes its operators, although the interfaces
// do not say what these take.
func TestDocListsOperators(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"spec.sa": strings.ReplaceAll(moments, "\ntype ", "\npub type "), "a.sa": momentsImpl})
	r, err := Doc(dir, "")
	if err != nil || len(r.Diagnostics) > 0 {
		t.Fatal(err, r)
	}
	i := slices.IndexFunc(r.Exports, func(e frontend.Export) bool { return e.Name == "Time" })
	out := r.Exports[i].Text + r.Exports[i-1].Text
	for _, want := range []string{"fn minus(self, d: Length) -> Time:", "fn minus(self, b: Time) -> Length:", "require 0 < b.nanos"} {
		if !strings.Contains(out, want) {
			t.Errorf("%s is missing in\n%s", want, out)
		}
	}
}
