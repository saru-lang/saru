package toolchain

import "testing"

// The bounds of a part of a list stop at its ends.
func TestPartsBeyondTheEnds(t *testing.T) {
	t.Parallel()
	spec := `law beyond(s: Bytes, i: int, j: int):
    require len(s) <= i <= j
    ensure len(s[i:j]) == 0

law empty(s: Bytes, i: int, j: int):
    require len(s) <= i <= j
    ensure s[i:j] == ""

law below(s: Bytes, i: int, j: int):
    require i <= 0 and 0 <= j <= len(s)
    ensure s[i:j] == s[0:j]

law backwards(s: Bytes, i: int, j: int):
    require j <= i
    ensure s[i:j] == ""

law long(s: Bytes, i: int, j: int):
    require 0 <= i <= len(s) <= j
    ensure s[i:j] == s[i:]

law short(s: Bytes, i: int, j: int):
    ensure len(s[i:j]) <= len(s)

law at(s: Bytes, i: int, j: int, k: int):
    require 0 <= i and 0 <= k < len(s[i:j])
    ensure s[i:j][k] == s[i + k]
`
	proofs := `proof beyond(s: Bytes, i: int, j: int):
    pass

proof empty(s: Bytes, i: int, j: int):
    pass

proof below(s: Bytes, i: int, j: int):
    pass

proof backwards(s: Bytes, i: int, j: int):
    pass

proof long(s: Bytes, i: int, j: int):
    pass

proof short(s: Bytes, i: int, j: int):
    pass

proof at(s: Bytes, i: int, j: int, k: int):
    pass
`
	for _, d := range check(t, map[string]string{"spec.sa": spec, "a.sa": proofs}).Diagnostics {
		t.Error(d)
	}
	if check(t, map[string]string{"spec.sa": "law wrong(s: Bytes, i: int):\n    ensure len(s[i:len(s)]) == len(s) - i\n", "a.sa": "proof wrong(s: Bytes, i: int):\n    pass\n"}).OK {
		t.Error("a part before the start counts")
	}
}
