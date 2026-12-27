package toolchain

import (
	"slices"
	"testing"
)

// A check of one function says what it took at its word, be it called there, found by the
// search or promised by what the claim speaks of.
func TestCheckOfOneFunctionNamesWhatItRestsOn(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"a.sa": `
fn left(n: int) -> int:
    ensure result >= 0
    decreases n
    return 0 if n <= 0 else left(n - 1)

lemma wrong(n: int):
    ensure n * n == 2
    pass

lemma found(n: int):
    ensure left(n) == 1
    pass

lemma called(n: int):
    ensure n * n == 2
    wrong(n)

lemma searched(n: int):
    ensure left(n + 5) == 1
    pass

lemma promised(n: int):
    ensure left(n) >= 0
    pass

lemma alone(n: int):
    ensure n + 1 > n
    pass
`})
	for only, want := range map[string][]string{
		"called": {"wrong"}, "searched": {"found"}, "promised": {"left"}, "alone": nil,
	} {
		for range 2 {
			r, err := CheckWith(dir, Options{Only: only})
			if err != nil {
				t.Fatal(err)
			}
			if !r.OK || !slices.Equal(r.Trusted, want) {
				t.Errorf("%s: %v, not %v, and %v", only, r.Trusted, want, r.Diagnostics)
			}
		}
	}
	if r, err := Check(dir); err != nil || r.OK || len(r.Trusted) > 0 {
		t.Errorf("all of it: %+v, %v", r, err)
	}
}
