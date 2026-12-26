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
