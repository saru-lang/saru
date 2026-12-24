package toolchain

import (
	"strings"
	"testing"
)

const small = `
type Small(n: int):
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
struct Small:
    private tens: int
    private ones: int

    self = Small(self.tens * 10 + self.ones)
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
