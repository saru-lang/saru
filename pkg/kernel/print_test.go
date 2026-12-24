package kernel

import "testing"

func TestPrints(t *testing.T) {
	x := Var("x", Int)
	seen := map[[32]byte]string{}
	for _, f := range []*Term{x, Var("y", Int), Var("x", Bool), Num(1), Num(256), Le(x, Num(1)), Le(Num(1), x), Eq(x, Num(1)), Not(Le(x, Num(1))), Not(Eq(x, Num(1)))} {
		before := f.Print()
		if old, ok := seen[before]; ok {
			t.Errorf("%s and %s have the same print", f, old)
		}
		seen[before] = f.String()
		if f.Settle(); f.Print() != before {
			t.Errorf("settling changes the print of %s", f)
		}
	}
}
