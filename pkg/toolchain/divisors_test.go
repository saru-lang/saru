package toolchain

import "testing"

// What holds for every number that something is divided by is known of one.
func TestEveryDivisor(t *testing.T) {
	t.Parallel()
	spec := `law one(n: int, d: int):
    require 2 <= d < n and all(n % e != 0 for e in range(2, n))
    ensure n % d != 0

law moved(n: int, d: int):
    require 2 <= d < n and all(n % (e + 1) != 0 for e in range(1, n - 1))
    ensure n % d != 0

law share(n: int, d: int):
    require 2 <= d < n and all(n // e > 7 for e in range(2, n))
    ensure n // d > 7
`
	proofs := `proof one(n: int, d: int):
    pass

proof moved(n: int, d: int):
    pass

proof share(n: int, d: int):
    pass
`
	if d := check(t, map[string]string{"spec.sa": spec, "a.sa": proofs}).Diagnostics; len(d) > 0 {
		t.Fatal(d)
	}
}

// Rests by the same unknown number are the same if the numbers differ by a multiple of it.
func TestRestsByTheSameNumber(t *testing.T) {
	t.Parallel()
	for claim, holds := range map[string]bool{
		"-n % by == (by - n % by) % by":     true,
		"(n + by) % by == n % by":           true,
		"(n - by) % by == n % by":           true,
		"(n % by + m) % by == (n + m) % by": true,
		"(n + m * by) % by == n % by":       true,
		"((n + m) % by - m) % by == n % by": true,
		"-n % by == by - n % by":            false,
		"(n + m) % by == n % by + m % by":   false,
		"(n + by) % m == n % m":             false,
		"(n % m) % by == n % by":            false,
		"-n % by == n % by":                 false,
		"(n + by + 1) % by == n % by + 1":   false,
	} {
		t.Run(claim, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": "lemma holds(n: int, m: int, by: int):\n    require 0 < by and 0 < m\n    ensure " + claim + "\n    pass\n"})
			if r.OK != holds {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}
