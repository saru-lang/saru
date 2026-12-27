package frontend

import (
	"slices"
	"testing"
)

// The tree of a file is the same in another order and layout, and another one
// when a word of it means something else.
func TestTreeTellsWhatAFileMeans(t *testing.T) {
	t.Parallel()
	tree := func(src string) []string {
		o, d := Sketch("spec.sa", src)
		if d != nil {
			t.Fatal(d)
		}
		return o.Tree()
	}
	const f, g = "fn f(x: int) -> int:\n    return x + 1\n", "fn g(x: int) -> int:\n    return x\n"
	want := tree(f + g)
	if got := tree(g + "\n" + "fn f(x: int)->int :\n    return (x +\n        1)\n"); !slices.Equal(got, want) {
		t.Errorf("another order and layout gives\n%q\nnot\n%q", got, want)
	}
	for _, other := range []string{"fn f(x: int) -> int:\n    return x + 2\n", "fn f(x: int) -> int:\n    return x - 1\n", "fn f(y: int) -> int:\n    return y + 1\n", "fn f(x: int) -> bool:\n    return x + 1\n", ""} {
		if slices.Equal(tree(other+g), want) {
			t.Errorf("%q means the same as %q", other, f)
		}
	}
}
