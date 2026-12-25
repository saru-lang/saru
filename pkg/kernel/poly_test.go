package kernel

import (
	"fmt"
	"testing"
)

// A square of a long sum has a part for each pair, and the sum less its square
// written out by hand is nothing.
func TestLongSumsMultiply(t *testing.T) {
	const n = 60
	var xs []*Term
	for i := range n {
		xs = append(xs, Var(fmt.Sprintf("x%d", i), Int))
	}
	sum := xs[0]
	for _, x := range xs[1:] {
		sum = Add(sum, x)
	}
	square := Mul(sum, sum)
	if got := len(square.Poly().Parts); got != n*(n+1)/2 {
		t.Fatalf("%d parts", got)
	}
	var written []*Term
	for i, x := range xs {
		written = append(written, Mul(x, x))
		for _, y := range xs[i+1:] {
			written = append(written, Mul(Num(2), Mul(x, y)))
		}
	}
	if d := Sub(square, Add(written...)).Poly(); len(d.Parts) != 0 || d.Const.Sign() != 0 {
		t.Fatalf("left %v", d.Parts)
	}
}
