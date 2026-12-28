package toolchain

import "testing"

// Where parts of two lists are equal, so are their elements, and the claim says which of them
// is asked for.
func TestElementsOfEqualParts(t *testing.T) {
	t.Parallel()
	const within = "0 <= k < i <= len(xs) and i <= len(ys)"
	for _, c := range []struct {
		require, ensure string
		holds           bool
	}{
		{within + " and xs[:i] == ys[:i]", "xs[k] == ys[k]", true},
		{within + " and xs[:i] == ys[:i]", "xs[i - 1] == ys[i - 1]", true},
		{within + " and xs[:i] == ys[:i] and 0 <= m < len(xs[k])", "len(ys[k]) > m and xs[k][m] == ys[k][m]", true},
		{within + " and i <= m <= len(xs) and m <= len(ys) and xs[:m] == ys[:m]", "xs[k] == ys[k]", true},
		{within + " and 0 <= m <= k and xs[:i][m:] == ys[:i][m:]", "xs[k] == ys[k]", true},
		{within + " and k < m <= i and xs[:i][:m] == ys[:i][:m]", "xs[k] == ys[k]", true},
		{"0 <= i <= k < len(xs) and 0 <= m <= len(ys) and xs[i:] == ys[m:]", "ys[m + k - i] == xs[k]", true},
		{"0 <= i <= k < m <= len(xs) and m - i <= len(ys) and xs[i:m] == ys[:m - i]", "xs[k] == ys[k - i]", true},
		{"0 <= i < len(xs) and i < len(ys) and xs[:i] == ys[:i] and xs[i] == ys[i]", "xs[:i + 1] == ys[:i + 1]", true},
		{within + " and xs[k] != ys[k]", "xs[:i] != ys[:i]", true},
		{"0 <= i < len(xs) and i < len(ys) and xs[:i] == ys[:i]", "xs[i] == ys[i]", false},
		{within + " and i < len(ys) and xs[:i] == ys[1:i + 1]", "xs[k] == ys[k]", false},
		{"0 <= i <= k < len(xs) and 0 <= m <= len(ys) and xs[i:] == ys[m:]", "xs[k] == ys[k]", false},
		{within + " and xs[:i] == ys[:i]", "xs == ys", false},
	} {
		t.Run(c.require+" gives "+c.ensure, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": "lemma holds(xs: List[bytes], ys: List[bytes], i: int, k: int, m: int):\n    require " + c.require + "\n    ensure " + c.ensure + "\n    pass\n"})
			if r.OK != c.holds {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}

func TestLoopOverTwoListsSaysWhatIsEqual(t *testing.T) {
	settles(t, map[string]string{"a.sa": `fn sameStart(xs: bytes, ys: bytes) -> int:
    ensure 0 <= result <= len(xs) and result <= len(ys) and xs[:result] == ys[:result]
    mut i = 0
    while i < len(xs) and i < len(ys) and xs[i] == ys[i]:
        invariant 0 <= i <= len(xs) and i <= len(ys) and xs[:i] == ys[:i]
        decreases len(xs) - i
        i += 1
    return i
`}, "", "")
}
