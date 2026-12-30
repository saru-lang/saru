package toolchain

import (
	"strings"
	"testing"
)

// A list that moves from one field of an element to the other lies where it lay
// before. What was stored in it just ahead of the move is read there after it.
//
// [spec: building/optimizations-keep-the-meaning]
func TestListsThatMoveBetweenFields(t *testing.T) {
	t.Parallel()
	runsAlike(t, `fn run(n: int) -> bytes:
    require n == 7
    ensure true
`, `type Pair(one: List[int], two: List[int])

fn first(mut ps: List[Pair], k: int, a: int) -> int:
    require 0 <= k < len(ps) and len(ps[k].one) == 2 and 0 <= a < 100 and all(0 <= x < 100 for x in ps[k].one)
    ensure 0 <= result < 1000000
    ps[k].one[1] = a
    y = ps[k].one[0]
    ps[k].one[0] = y + 100
    ps[k].two = ps[k].one.replace([])
    return y * 1000 + ps[k].two[0]

fn chosen(mut ps: List[Pair], k: int, i: int, a: int) -> int:
    require 0 <= k < len(ps) and len(ps[k].one) == 2 and 0 <= i < 2 and 0 <= a < 100 and all(0 <= x < 100 for x in ps[k].one)
    ensure 0 <= result < 1000000
    ps[k].one[1] = a
    y = ps[k].one[i]
    ps[k].one[0] = y + 100
    ps[k].two = ps[k].one.replace([])
    return y * 1000 + ps[k].two[i]

impl run(n: int) -> bytes:
    mut ps = [Pair([5, 6], []), Pair([8, 9], [])]
    a = first(mut ps, n % 2, n)
    mut qs = [Pair([5, 6], []), Pair([8, 9], [])]
    qs[n % 2].one = [n, n]
    b = chosen(mut qs, n % 2, n // 8, n)
    return f"{a} {b}"
`, "8108 7107")
}

// What a value was before match move is its case with its parts as they were then, and not as they
// are after a change.
//
// [spec: proving/parts-of-what-moved]
func TestPartsAreAsTheyWere(t *testing.T) {
	t.Parallel()
	text := ruleFile(t, "apart.sa")
	for _, c := range []struct{ was, now string }{
		{"assert tree == Fork(out[:len(out) - 1], name)", "assert tree == Fork(out, name)"},
		{"withPart(Fork(out[:len(out) - 1], name), 0, Blank)", "withPart(Fork(out, name), 0, Blank)"},
		{"partAt(tree, i) == Some(known[i])", "partAt(tree, i) == Some(out[i])"},
		{"withPart(tree, i, new) == Some(Fork(out, name))", "withPart(tree, i, new) == Some(Fork(known, name))"},
		{"return weightOf(Fork(kids, name))", "return weightOf(Fork([], name))"},
		{"case other: return weightOf(other)", "case _: return weightOf(Blank)"},
	} {
		t.Run(c.now, func(t *testing.T) {
			t.Parallel()
			if !strings.Contains(text, c.was) {
				t.Fatalf("there is no %q", c.was)
			}
			if r := check(t, map[string]string{"a.sa": strings.Replace(text, c.was, c.now, 1)}); r.OK || len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != "unproved" {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}
