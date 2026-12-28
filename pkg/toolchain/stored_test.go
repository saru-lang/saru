package toolchain

import (
	"strings"
	"testing"
)

const small = `
type Small(n: int) implements Clone:
    invariant 0 <= self.n < 100

    fn next(self) -> Small:
        require self.n < 99
        return Small(self.n + 1)

fn small(k: int) -> Small:
    require 0 <= k < 100
    return Small(k)

fn number(s: Small) -> int:
    ensure 0 <= result < 100 and result == s.n
`

const digits = `
impl Small:
    tens: int
    ones: int

    represents Small(self.tens * 10 + self.ones)
    invariant 0 <= self.tens < 10
    invariant 0 <= self.ones < 10

    impl next(self) -> Small:
        if self.ones == 9:
            return Small(self.tens + 1, 0)
        return Small(self.tens, self.ones + 1)

    fn of(k: int) -> Small:
        require 0 <= k < 100
        ensure result.n == k
        return Small(k // 10, k % 10)

    fn number(self) -> int:
        ensure result == self.n
        return self.tens * 10 + self.ones

impl small(k: int) -> Small:
    return Small.of(k)

impl number(s: Small) -> int:
    n = s.number()
    assert n < 100
    return n
`

// What a type in spec.sa says always holds is proved of what the struct stands
// for, whatever its fields are.
func TestAlwaysHoldsHoweverItIsStored(t *testing.T) {
	t.Parallel()
	for _, d := range check(t, map[string]string{"spec.sa": small, "x.sa": digits}).Diagnostics {
		t.Errorf("%s\n goal %s", d, d.Goal)
	}
	loose := strings.NewReplacer("self.tens < 10\n", "self.tens < 11\n", "if self.ones == 9:", "if self.tens == 10:\n            return self\n        if self.ones == 9:").Replace(digits)
	r := check(t, map[string]string{
		"spec.sa": strings.Replace(small, "        require self.n < 99\n        return Small(self.n + 1)", "        ensure true", 1),
		"x.sa":    loose,
	})
	if len(r.Diagnostics) == 0 {
		t.Fatal("a value of 100 or more was let through")
	}
	for _, d := range r.Diagnostics {
		if !strings.Contains(d.Message, "what always holds of Small") {
			t.Errorf("%s\n goal %s", d, d.Goal)
		}
	}
}

const carried = `
type Small(n: int) implements Clone:
    invariant 0 <= self.n < 100

    fn next(self) -> Option[Small]:
        return Some(Small(self.n + 1)) if self.n < 99 else None

fn small(k: int) -> Option[Small]:
    return Some(Small(k)) if 0 <= k < 100 else None

fn both(a: Small, b: Small) -> Result[Small, int]:
    ensure result is Err or result.value.n == a.n + b.n

fn twice(k: int) -> int:
    return 2 * k if 0 <= k < 50 else 0

fn asked(a: Option[Small]) -> int:
    match a:
        case Some(x):
            return x.n
        case None:
            return 0
`

const carriedCode = `
impl Small:
    tens: int
    ones: int

    represents Small(self.tens * 10 + self.ones)
    invariant 0 <= self.tens < 10
    invariant 0 <= self.ones < 10

    fn of(k: int) -> Small:
        require 0 <= k < 100
        ensure result.n == k
        return Small(k // 10, k % 10)

    fn number(self) -> int:
        ensure result == self.n
        return self.tens * 10 + self.ones

    impl next(self) -> Option[Small]:
        if self.ones < 9:
            return Some(Small(self.tens, self.ones + 1))
        if self.tens < 9:
            return Some(Small(self.tens + 1, 0))
        return None

impl small(k: int) -> Option[Small]:
    if 0 <= k and k < 100:
        return Some(Small.of(k))
    return None

impl both(a: Small, b: Small) -> Result[Small, int]:
    s = a.number() + b.number()
    if s < 100:
        return Ok(Small.of(s))
    return Err(s)

impl twice(k: int) -> int:
    match small(k):
        case Some(x):
            match both(x, x):
                case Ok(y):
                    n = y.number()
                    return n if k < 50 else 0
                case Err(_):
                    return 2 * k if k < 50 else 0
        case None:
            return 0

impl asked(a: Option[Small]) -> int:
    match a:
        case Some(x):
            return x.number()
        case None:
            return 0
`

// A promise can speak of an Option, a Result or the like that holds such a
// value, and then speaks of what the value stands for.
func TestStoredValuesInOthers(t *testing.T) {
	t.Parallel()
	for _, d := range check(t, map[string]string{"spec.sa": carried, "x.sa": carriedCode}).Diagnostics {
		t.Errorf("%s\n goal %s", d, d.Goal)
	}
	for _, c := range []struct{ right, wrong, found string }{
		{"return Some(Small.of(k))", "return Some(Small.of(k // 2))", "small"},
		{"return Some(Small(self.tens + 1, 0))", "return Some(Small(self.tens, 0))", "Small~.next"},
		{"return Ok(Small.of(s))", "return Ok(a.clone())", "both"},
	} {
		r := check(t, map[string]string{"spec.sa": carried, "x.sa": strings.Replace(carriedCode, c.right, c.wrong, 1)})
		if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c.found) {
			t.Errorf("%s: %v", c.wrong, r.Diagnostics)
		}
	}
	exe := program(t, carriedCode, carried, "twice")
	for in, want := range map[string]string{"21": "42", "-1": "0", "49": "98", "50": "0", "100": "0"} {
		if out, err := output(t, exe, in); err != nil || strings.TrimSpace(out) != want {
			t.Errorf("%s gives %q, %v", in, out, err)
		}
	}
}
