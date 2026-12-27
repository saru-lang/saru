package prover

import (
	"fmt"
	"testing"

	"github.com/saru-lang/saru/pkg/kernel"
)

// A case that nothing asks for is left out, but only where nothing could ask for it.
func TestFactsNoProofNeeds(t *testing.T) {
	full := func(name string) *kernel.Term { return kernel.Field(kernel.Var(name, "Table"), 0, 1, kernel.Bool) }
	n := kernel.Var("n", kernel.Int)
	small := kernel.Le(n, kernel.Num(9))
	told := []*kernel.Term{kernel.Implies(full("a"), small), kernel.Implies(full("b"), small)}
	size := func(of kernel.Sort) *kernel.Term {
		return kernel.Le(kernel.App("size", kernel.Int, kernel.Var("x", of)), n)
	}
	env := &kernel.Env{Data: map[kernel.Sort]*kernel.Data{
		"Table": {Name: "Table", Variants: []kernel.Variant{{Fields: []kernel.Sort{kernel.Int, kernel.Bool}}}},
		"Box":   {Name: "Box", Variants: []kernel.Variant{{Fields: []kernel.Sort{kernel.ListOf("Table")}}}},
	}}
	for name, c := range map[string]struct {
		more *kernel.Term
		want string
	}{
		"nothing else speaks of it":  {small, "map[0:true 1:true]"},
		"it is said to hold":         {full("a"), "map[]"},
		"it is a case of another":    {kernel.Or(full("b"), small), "map[]"},
		"it is said not to hold":     {kernel.Not(full("a")), "map[0:true 1:true]"},
		"it is compared":             {kernel.Eq(full("a"), full("b")), "map[]"},
		"a def may look at it":       {size("Table"), "map[]"},
		"a def may look into a box":  {size("Box"), "map[]"},
		"a def is about other types": {size("Other"), "map[0:true 1:true]"},
	} {
		if got := fmt.Sprint(moot(env, append(told[:2:2], c.more))); got != c.want {
			t.Errorf("%s: %s, not %s", name, got, c.want)
		}
	}
}
