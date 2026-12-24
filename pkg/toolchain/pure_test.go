package toolchain

import (
	"strings"
	"testing"
)

// Promises and proofs can speak of what a pure fn gives, though nothing says
// what that is. Its impl must not make use of that.
func TestPureFunctions(t *testing.T) {
	const spec = `
pure fn weight(c: int) -> int:
    ensure 0 <= result < 10

fn total(s: Bytes, n: int) -> int:
    decreases n
    return 0 if n <= 0 or n > len(s) else total(s, n - 1) + weight(s[n - 1])

law small(s: Bytes, n: int):
    require 0 <= n and all(0 <= c < 256 for c in s)
    ensure 0 <= total(s, n) <= 10 * n
`
	const impl = `
fn weights() -> view List[int]:
    ensure len(result) == 4 and all(0 <= w < 10 for w in result)
    return [3, 1, 4, 1]
impl weight(c: int) -> int:
    return weights()[0 if c < 0 else c % 4]
impl total(s: Bytes, n: int) -> int:
    if n <= 0 or n > len(s):
        return 0
    mut sum = 0
    for i in range(n):
        invariant sum == total(s, i) and 0 <= sum <= 10 * i
        proof:
            small(s, i + 1)
        sum += weight(s[i])
    return sum
proof small(s: Bytes, n: int):
    decreases n
    if n > 0:
        small(s, n - 1)
`
	for _, c := range []struct{ name, spec, impl, code string }{
		{"right", spec, impl, ""},
		{"another value", spec, strings.Replace(impl, "sum += weight(s[i])", "sum += weight(s[i] + 1)", 1), "unproved"},
		{"a broken promise", spec, strings.Replace(impl, "[3, 1, 4, 1]", "[3, 1, 14, 1]", 1), "unproved"},
		{"an impl that rests on itself", `
pure fn odd(c: int) -> int:
    ensure result < result
`, `
impl odd(c: int) -> int:
    proof:
        assert odd(c) == odd(c)
    return c
`, "unproved"},
		{"in a roundabout way", `
pure fn odd(c: int) -> int:
    ensure result < result
fn twice(c: int) -> int:
    return odd(c) + odd(c)
`, `
proof all_(c: int):
    ensure twice(c) == twice(c)
    pass
impl odd(c: int) -> int:
    proof:
        all_(c)
    return c
`, "unproved"},
		{"in the code for any type", `
pure fn odd(c: int) -> int:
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
pure fn odd(c: int) -> int:
    ensure result < result
pure fn even(c: int) -> int:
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
pure fn odd(c: int) -> int:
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
pure fn first(s: Bytes) -> int:
    ensure result < 256
law byte(s: Bytes):
    require all(0 <= c < 256 for c in s) and len(s) < 1000
    ensure first(s) < 256
`, `
impl first(s: Bytes) -> int:
    if len(s) > 0:
        return s[0]
    return 0
proof byte(s: Bytes):
    pass
`, ""},
		{"a list that code cannot have", `
pure fn first(s: Bytes) -> int:
    ensure s == [] or s[0] < 256
law wrong():
    ensure false
`, `
impl first(s: Bytes) -> int:
    return 0
proof wrong():
    assert first([300]) == first([300])
`, "unproved"},
		{"lists of lists", "pure fn odd(c: List[Bytes]) -> int:\n    ensure result >= 0\n", "impl odd(c: List[Bytes]) -> int:\n    return 0\n", "type"},
		{"chance", "use std.math.rand\npure fn odd(c: int) -> int:\n    ensure result >= 0\n", `use std.math.rand
impl odd(c: int) -> int:
    mut r = rand.Rand.unknown()
    x = r.below(5)
    return x
`, "effect"},
		{"no result", "pure fn odd(mut c: List[int]):\n    ensure len(c) == 0\n", "", "syntax"},
		{"a body", "pure fn odd(c: int) -> int:\n    return c\n", "", "syntax"},
		{"no promise", "", "pure fn odd(c: int) -> int:\n    return c\n", "syntax"},
	} {
		t.Run(c.name, func(t *testing.T) {
			files := map[string]string{"spec.sa": c.spec, "a.sa": c.impl}
			r := check(t, files)
			if c.code == "" {
				for _, d := range r.Diagnostics {
					t.Error(d)
				}
			} else if len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != c.code {
				t.Fatal(r.Diagnostics)
			}
		})
	}
}
