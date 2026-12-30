package toolchain

import (
	"math"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
)

// The cases of a type share the words that it takes. What is the length of a list in one of them
// is any number in another one.
func TestCasesShareWords(t *testing.T) {
	t.Parallel()
	const code = `type T = Word(s: List[u8]) | Pair(a: int, b: int)

fn scaled(t: T, s: bytes, deep: int) -> int:
    decreases deep
    if deep > 0:
        return scaled(t, s, deep - 1)
    mut n = 0
    match t:
        case Word(w):
            if len(w) > 0 and w[0] == 'a':
                n = 1
        case Pair(a, b):
            if b < 1000:
                for i in range(0, len(s)):
                    n += s[i] * b
            n += a
    return n

fn leading(t: T, s: bytes, deep: int) -> int:
    decreases deep
    if deep > 0:
        return leading(t, s, deep - 1)
    mut i = 0
    match t:
        case Word(w):
            if len(w) > 0 and w[0] == 'a':
                i = 1
        case Pair(a, b):
            mut j = a
            while j < b and i < len(s) and s[i] == 'a':
                decreases len(s) - i
                i += 1
                j += 1
    return i

impl f(xs: List[int]) -> List[int]:
    s: bytes = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab"
    if len(xs) == 2:
        return [scaled(Pair(xs[0], xs[1]), s, 2), leading(Pair(xs[0], xs[1]), s, 2)]
    return [scaled(Word([97, 98]), s, 2), leading(Word([97, 98]), s, 2)]
`
	inputs := [][]int64{{}, {7, 3}, {7, -3}, {-5, math.MaxInt64}, {-1<<62 - 1, 1<<62 + 1}, {-9e18, 9e18}, {9e18, -9e18}, {math.MinInt64, 0}}
	for _, without := range [][]string{nil, ir.Passes} {
		if ran, at, wrong, err := differs(t.TempDir(), code, tested(t), without, inputs); err != nil || wrong != "" || ran < len(inputs)-1 {
			t.Fatalf("without %v, %v: %s, %v, %d ran", without, at, wrong, err, ran)
		}
	}
}
