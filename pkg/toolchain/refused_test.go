package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/verify"
)

// The text behind the last digit is an element that is not there, and what is compared with
// itself has the key of what is compared with nothing. The kernel computes only the second.
func TestTermsOfOneKeyAreComputedApart(t *testing.T) {
	t.Parallel()
	const spec = `type Decimal(isNegative: bool, digits: bytes, power: int)

fn canonicalText(d: Decimal) -> bytes:
    exponent = d.power + len(d.digits) - 1
    minus: bytes = "-" if d.isNegative else ""
    if d.power <= 0 and exponent >= -6:
        return minus + plainText(d.digits, len(d.digits) + d.power)
    return minus
        + pointAfterFirst(d.digits)
        + ("E-" if exponent < 0 else "E+")
        + abs(exponent).decimal()

fn plainText(digits: bytes, point: int) -> bytes:
    if point <= 0:
        return "0." + zeros(-point) + digits
    if point >= len(digits):
        return digits + zeros(point - len(digits))
    return digits[:point] + "." + digits[point:]

fn zeros(n: int) -> bytes:
    decreases n
    return "" if n <= 0 else zeros(n - 1) + "0"

fn pointAfterFirst(digits: bytes) -> bytes:
    return digits if len(digits) <= 1 else digits[:1] + "." + digits[1:]

fn abs(n: int) -> int:
    return -n if n < 0 else n

fn decimal(s: bytes) -> Decimal:
    plain = s[1:] if s.startsWith("-") else s
    mantissa = plain
    exponent = int.parse(plain[len(mantissa) + 1:].trimPrefix("+"))
    point = mantissa.find(".")
    places = 0 if point is None else len(mantissa) - point.value - 1
    digits = mantissa if point is None else mantissa[:point.value] + mantissa[point.value + 1:]
    return Decimal(s.startsWith("-"), significant(digits), exponentOr(exponent) - places)

fn significant(digits: bytes) -> bytes:
    decreases len(digits)
    return significant(digits[1:]) if len(digits) > 1 and digits[0] == '0' else digits

fn exponentOr(exponent: Result[int, int.Problem]) -> int:
    return exponent.value if exponent is Ok else 0

law l():
    ensure canonicalText(decimal("1.50")) == "1.50" and canonicalText(decimal("-007")) == "-7"
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": "proof l():\n    pass\n"}); !r.OK {
		t.Errorf("%v", r.Diagnostics)
	}
}

// A proof that the kernel refuses is a fault of the prover. The check goes on, says so, and keeps
// nothing of that proof. This is not parallel, since it changes a variable of verify.
func TestAProofThatTheKernelRefuses(t *testing.T) {
	const code = `fn double(n: int) -> int:
    require 0 <= n < 1000
    ensure result == n + n
    return 2 * n

fn triple(n: int) -> int:
    require 0 <= n < 1000
    ensure result == n + n + n
    return 3 * n

fn wrong(n: int) -> int:
    require 0 <= n < 1000
    ensure result == n + 1
    return n
`
	for name, spoil := range map[string]func(*kernel.Step) *kernel.Step{
		"a wrong step":   func(*kernel.Step) *kernel.Step { return &kernel.Step{Rule: kernel.Contradiction, Hyps: []int{0, 0}} },
		"half of a step": func(p *kernel.Step) *kernel.Step { return &kernel.Step{Rule: p.Rule} },
	} {
		t.Run(name, func(t *testing.T) {
			t.Setenv("SARU_CACHE", t.TempDir())
			dir := write(t, map[string]string{"a.sa": code})
			spoiled := false
			verify.Spoil = func(claim string, proof *kernel.Step) *kernel.Step {
				if strings.Contains(claim, "3 * n") || strings.Contains(claim, "(n + n) + n") {
					spoiled = true
					return spoil(proof)
				}
				return proof
			}
			r, err := Check(dir)
			verify.Spoil = nil
			if err != nil || !spoiled {
				t.Fatalf("the check ends with %v, spoiled: %t", err, spoiled)
			}
			said := map[string]string{}
			for _, d := range r.Diagnostics {
				said[d.Function] = d.Code
			}
			if r.OK || len(r.Diagnostics) != 2 || said["triple"] != verify.Fault || said["wrong"] != "unproved" || r.Proved == 0 {
				t.Errorf("%d proved, and it says %v", r.Proved, r.Diagnostics)
			}
			// Nothing of it was kept, and nothing is wrong any more.
			if r, err = Check(dir); err != nil || len(r.Diagnostics) != 1 || r.Diagnostics[0].Function != "wrong" || r.Proved == r.Reused {
				t.Errorf("%v: %d proved, %d of them kept, and it says %v", err, r.Proved, r.Reused, r.Diagnostics)
			}
		})
	}
}

// A function that may take more than the limits is searched with both. A proof that the kernel
// refuses in the second search is as much a fault as one in the first. This is not parallel,
// since it changes a variable of verify.
func TestAProofThatTheKernelRefusesInASecondSearch(t *testing.T) {
	const code = `fn triple(n: int) -> int:
    require 0 <= n < 1000
    ensure result == n + n + n
    return 3 * n
`
	for _, search := range []int{1, 2} {
		t.Setenv("SARU_CACHE", t.TempDir())
		dir := write(t, map[string]string{"a.sa": code})
		found := map[string]int{}
		verify.Spoil = func(claim string, proof *kernel.Step) *kernel.Step {
			if found[claim]++; found[claim] == search && strings.Contains(claim, "3 * n") {
				return &kernel.Step{Rule: proof.Rule}
			}
			return proof
		}
		r, err := CheckWith(dir, Options{Allowed: map[string]int{"triple": 20 * verify.FunctionLimit}})
		verify.Spoil = nil
		if err != nil {
			t.Fatal(err)
		}
		if r.OK || len(r.Diagnostics) != 1 || r.Diagnostics[0].Code != verify.Fault || len(r.Over) > 0 {
			t.Errorf("spoiled in search %d, it says %v, over %v", search, r.Diagnostics, r.Over)
		}
	}
}
