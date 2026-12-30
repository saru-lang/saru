package toolchain

import (
	"fmt"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
)

// nestedMatch writes a match on two values within the case _ of another one, and so on. Each level
// looks at its own number, and owned says to have lists that the cases use and give away.
func nestedMatch(levels int) string {
	var b strings.Builder
	line := func(depth int, s string, a ...any) {
		b.WriteString(strings.Repeat("    ", depth) + fmt.Sprintf(s, a...) + "\n")
	}
	line(0, "type Kind = Red | Green | Blue(n: int)")
	line(0, "")
	line(0, "fn kindOf(x: int) -> Kind:")
	line(1, "k = x & 3")
	line(1, "return Red if k == 0 else Green if k == 1 else Blue(k)")
	line(0, "")
	line(0, "fn deep(xs: List[int], mut out: List[int]) -> int:")
	line(1, "mut n = 1")
	line(1, "kept = [x * 2 for x in xs]")
	line(1, "other = [x + 1 for x in xs]")
	for i := range levels {
		if i%2 == 0 { // values that stand in the match belong to nobody else
			line(1+2*i, "match (kindOf(xs[%d]), kindOf(xs[%d])):", 2*i, 2*i+1)
		} else {
			line(1+2*i, "a%d = kindOf(xs[%d])", i, 2*i)
			line(1+2*i, "b%d = kindOf(xs[%d])", i, 2*i+1)
			line(1+2*i, "match (a%d, b%d):", i, i)
		}
		line(2+2*i, "case (Red, Green):")
		line(3+2*i, "n += %d", i+2)
		if i%3 == 1 {
			line(3+2*i, "return n")
		}
		line(2+2*i, "case (Blue(x), Red):")
		line(3+2*i, "n += x * %d", i+3)
		if i%3 == 2 {
			line(3+2*i, "out.push(len(kept))")
		}
		line(2+2*i, "case _:")
		line(3+2*i, "n = n * 3 + %d", i)
	}
	line(1+2*levels, "take(kept, mut out)")
	line(1, "out.push(len(other))")
	line(1, "return n")
	line(0, "")
	line(0, "fn take(move xs: List[int], mut out: List[int]):")
	line(1, "for x in xs:")
	line(2, "out.push(x)")
	line(0, "")
	line(0, "impl f(xs: List[int]) -> List[int]:")
	line(1, "mut out: List[int] = []")
	line(1, "for shift in range(4):")
	line(2, "ys = [(xs[(i + shift) %% len(xs)] if len(xs) > 0 else i) for i in range(%d)]", 2*levels)
	line(2, "n = deep(ys, mut out)")
	line(2, "out.push(n)")
	line(1, "return out")
	return b.String()
}

// The arm of case _ is there once, however many ways come to it. Made for each of them, the code
// of this would have some three to the power of twelve arms.
func TestArmsAreMadeOnce(t *testing.T) {
	t.Parallel()
	inputs := [][]int64{{}, {0, 1, 2, 3}, {0, 0, 1}, {2, 0, 3, 3, 1}, {1, 1, 1, 1, 0, 0, 1}, {3, 2, 1, 0, 2, 0, 0, 1, 1}}
	for _, levels := range []int{1, 3, 12} {
		for _, without := range [][]string{nil, ir.Passes} {
			if ran, at, wrong, err := differs(t.TempDir(), nestedMatch(levels), tested(t), without, inputs); err != nil || wrong != "" || ran < len(inputs) {
				t.Fatalf("%d levels, without %v, %v: %s, %v, %d ran", levels, without, at, wrong, err, ran)
			}
		}
	}
}

// Proofs go through it once too, or through as many ways as they take apart elsewhere, and know on
// each what led there.
func TestArmsAreProvedOnce(t *testing.T) {
	t.Parallel()
	var b strings.Builder
	line := func(depth int, s string, a ...any) {
		b.WriteString(strings.Repeat("    ", depth) + fmt.Sprintf(s, a...) + "\n")
	}
	const levels = 10
	line(0, "type Kind = Red | Green | Blue(n: int)")
	line(0, "")
	line(0, "fn kindOf(x: int) -> Kind:")
	line(1, "return Red if x == 0 else Green if x == 1 else Blue(x)")
	line(0, "")
	line(0, "fn least(xs: List[int]) -> int:")
	line(1, "require len(xs) == %d", 2*levels)
	line(1, "ensure 1 <= result <= %d", 1+levels)
	line(1, "mut n = 1")
	for i := range levels {
		line(1+2*i, "match (kindOf(xs[%d]), kindOf(xs[%d])):", 2*i, 2*i+1)
		line(2+2*i, "case (Red, Green): n += 0")
		line(2+2*i, "case (Blue(x), Red): n += 1 if x > 5 else 0")
		line(2+2*i, "case _:")
		line(3+2*i, "n += 1")
	}
	line(1, "return n")
	line(0, "")
	line(0, "fn why(a: Kind, b: Option[int]) -> int:")
	line(1, "ensure result == (1 if a is Red and b is Some else 2 if b is Some and a is Blue else 3)")
	line(1, "match (a, b):")
	line(2, "case (Red, Some(_)): return 1")
	line(2, "case (Blue(_), Some(_)): return 2")
	line(2, "case _:")
	line(3, "match a:")
	line(4, "case Green: return 3")
	line(4, "case _:")
	line(5, "assert b is None")
	line(5, "return 3")
	if r := check(t, map[string]string{"a.sa": b.String()}); len(r.Diagnostics) > 0 {
		t.Errorf("%v", r.Diagnostics)
	}
	wrong := strings.Replace(b.String(), "assert b is None", "assert b is Some", 1)
	if r := check(t, map[string]string{"a.sa": wrong}); len(r.Diagnostics) == 0 {
		t.Error("what no way to the case shows is taken for proved")
	}
}
