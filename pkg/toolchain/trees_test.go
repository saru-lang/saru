package toolchain

import (
	"strings"
	"testing"
)

// Parts of a type's own kind are copied, compared, moved, changed and freed
// with the value, and equal values are one key.
func TestTreesInMemory(t *testing.T) {
	t.Parallel()
	files := load(t, "testdata/trees")
	exe := program(t, files["trees.sa"], files["spec.sa"], "f")
	for n, want := range map[string]string{
		"0": "7 1 0 7 994 7 1 12 3", "5": "982 1 0 982 994 954 1 12 3", "18": "642 1 0 642 994 642 1 12 3", "40": "539 1 0 539 994 507 1 12 3",
	} {
		if got, err := output(t, exe, n); err != nil || strings.TrimSpace(got) != want {
			t.Errorf("%s: got %q, not %q: %v", n, got, want, err)
		}
	}
}

// A value finds what was stored under an equal one, whatever its case and
// whatever lies in its parts.
func TestKeysWithCases(t *testing.T) {
	t.Parallel()
	exe := program(t, `use std::map
use std::strconv

fn key(n: int) -> Key:
    ensure true
    k = n & 1023
    if k % 5 == 0:
        return Number(k)
    if k % 5 == 1:
        return Name(strconv.formatInt(k, 10))
    if k % 5 == 2:
        return Pair(strconv.formatInt(k, 2), strconv.formatInt(k, 10))
    if k % 5 == 3:
        return Several([Number(k), Name("x"), Number(1)])
    return Nested(Several([Nested(Number(k))]))

impl f(n: int) -> int:
    mut seen = map.Map[Key, int].new()
    for i in range(1000):
        invariant true
        seen.put(key(i), i)
    mut good = 0
    for i in range(1000):
        invariant 0 <= good <= i
        if seen.get(key(i), -1) == i:
            good += 1
    if seen.len() != 1000:
        return -1
    return good
`, `type Key = Number(n: int) | Name(s: bytes) | Pair(a: bytes, b: bytes) | Several(parts: List[Key]) | Nested(of: Key)

fn f(n: int) -> int:
    ensure true
`, "f")
	if got, err := output(t, exe, "1"); err != nil || strings.TrimSpace(got) != "1000" {
		t.Errorf("%q of 1000 keys are found: %v", got, err)
	}
}

func TestTypesWithoutValues(t *testing.T) {
	t.Parallel()
	for _, types := range []string{"type A(of: A)", "type A = B(x: A) | C(y: A, n: int)", "type A(b: B)\n\ntype B(a: A)"} {
		r := check(t, map[string]string{"spec.sa": types + "\n\nfn f(n: int) -> int:\n    ensure true\n", "a.sa": "impl f(n: int) -> int:\n    return n\n"})
		if r.OK {
			t.Errorf("%q is accepted", types)
		} else {
			t.Log(r.Diagnostics[0])
		}
	}
}
