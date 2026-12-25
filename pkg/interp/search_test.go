package interp

import (
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// Most cases of a type for expressions hold several others, so that values
// made of any case at random grow without an end.
func TestSamplerEndsForBranchingTypes(t *testing.T) {
	prog := &core.Program{}
	prog.Index()
	self := &core.Type{Kind: core.Named, Name: "Expr"}
	other := &core.Type{Kind: core.Named, Name: "Pair"}
	three := []core.Param{{Name: "a", Type: self}, {Name: "b", Type: self}, {Name: "c", Type: other}}
	prog.AddType(&core.TypeDecl{Name: "Pair", Logic: []core.Variant{{Name: "Pair", Fields: three[:2]}}})
	prog.AddType(&core.TypeDecl{Name: "Expr", Logic: []core.Variant{
		{Name: "If", Fields: three}, {Name: "Between", Fields: three}, {Name: "Add", Fields: three[:2]},
		{Name: "Number", Fields: []core.Param{{Name: "n", Type: &core.Type{Kind: core.Int}}}},
	}})
	g := NewSampler(prog, 1)
	seen := map[string]bool{}
	for size := range 200 {
		seen[g.value(self, size%4).Name] = true
	}
	if len(seen) != 4 {
		t.Errorf("only these cases were made: %v", seen)
	}
}
