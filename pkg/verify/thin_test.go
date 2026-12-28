package verify

import (
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

func named(name string) *core.Type { return &core.Type{Kind: core.Named, Name: name} }

func listOf(t *core.Type) *core.Type { return &core.Type{Kind: core.List, Elem: t} }

func hasOnly(t *core.Type) []core.Variant {
	return []core.Variant{{Fields: []core.Param{{Name: "s", Type: t}}}}
}

// Which types are one to proofs is found for any types, also for those that the checker refuses.
func TestThinTypes(t *testing.T) {
	field := func(of *core.Type) *core.Expr {
		self := &core.Expr{Kind: core.Var, Name: "self", Type: named("Row")}
		return &core.Expr{Kind: core.Field, Name: "s", Args: []*core.Expr{self}, Type: of}
	}
	share := func(name string, of *core.Type) *core.TypeDecl {
		return &core.TypeDecl{Name: name, Struct: true, Shared: true, Logic: hasOnly(of)}
	}
	// cases makes a type that holds what each case has, and stands for another one part by part.
	cases := func(name, of string, holds ...*core.Type) *core.TypeDecl {
		self := &core.Expr{Kind: core.Var, Name: "self"}
		d := &core.TypeDecl{Name: name, Logic: []core.Variant{{Name: "No"}, {Name: "Yes"}}}
		for _, h := range holds {
			d.Logic[1].Fields = append(d.Logic[1].Fields, core.Param{Type: h})
		}
		if of != "" {
			d.Model = &core.Expr{Kind: core.Call, Name: core.Meaning + name, Args: []*core.Expr{self}, Type: named(of)}
		}
		return d
	}
	kept := func(name string, of, means *core.Type) *core.TypeDecl {
		model := field(means)
		model.Args[0].Type = named(name)
		return &core.TypeDecl{Name: name, Struct: true, Logic: hasOnly(of), Model: model}
	}
	always := func(d *core.TypeDecl) *core.TypeDecl {
		d.Always = []*core.Expr{{Kind: core.Truth, Name: "True"}}
		return d
	}
	numbers := listOf(&core.Type{Kind: core.Int})
	for name, c := range map[string]struct {
		types []*core.TypeDecl
		want  string
	}{
		"a list in a field": {[]*core.TypeDecl{kept("Row", numbers, numbers)}, "Row"},
		"through a Shared":  {[]*core.TypeDecl{share("Shared", numbers), kept("Row", named("Shared"), numbers)}, "Row Shared"},
		"it holds itself": {[]*core.TypeDecl{
			share("Shared", listOf(named("Value~"))), kept("Items", named("Shared"), listOf(named("Value"))),
			cases("Value~", "Value", named("Items")), cases("Value", "", listOf(named("Value")))}, "Items Shared Value~"},
		"nothing but itself":                  {[]*core.TypeDecl{share("A", named("A")), kept("Row", numbers, numbers)}, "Row"},
		"nothing but each other":              {[]*core.TypeDecl{share("A", named("B")), share("B", named("A")), kept("Row", numbers, numbers)}, "Row"},
		"a list of itself":                    {[]*core.TypeDecl{share("A", listOf(named("A"))), kept("Row", numbers, numbers)}, "Row"},
		"one that holds a circle":             {[]*core.TypeDecl{share("C", named("A")), share("A", named("B")), share("B", named("A")), kept("Row", numbers, numbers)}, "Row"},
		"a number":                            {[]*core.TypeDecl{kept("Count", &core.Type{Kind: core.Int}, &core.Type{Kind: core.Int})}, ""},
		"any type at all":                     {[]*core.TypeDecl{{Name: "T", Opaque: true}, share("Shared", named("T")), kept("Row", numbers, numbers)}, "Row"},
		"with an invariant":                   {[]*core.TypeDecl{always(kept("Row", numbers, numbers))}, ""},
		"a second field":                      {[]*core.TypeDecl{{Name: "Row", Struct: true, Model: field(numbers), Logic: []core.Variant{{Fields: append(hasOnly(numbers)[0].Fields, hasOnly(numbers)[0].Fields...)}}}}, ""},
		"with a drop":                         {[]*core.TypeDecl{{Name: "Row", Struct: true, Model: field(numbers), Logic: hasOnly(numbers), Drop: "Row.drop"}}, ""},
		"it stands for more":                  {[]*core.TypeDecl{{Name: "Row", Struct: true, Logic: hasOnly(numbers), Model: &core.Expr{Kind: core.Concat, Type: numbers, Args: []*core.Expr{field(numbers), field(numbers)}}}}, ""},
		"it stands for another":               {[]*core.TypeDecl{kept("Row", numbers, listOf(numbers))}, ""},
		"two that hold each other":            {[]*core.TypeDecl{cases("A~", "A", named("B~")), cases("B~", "B", named("A~")), cases("A", "", named("B")), cases("B", "", named("A"))}, "A~ B~"},
		"and one has an invariant":            {[]*core.TypeDecl{always(cases("A~", "A", named("B~"))), cases("B~", "B", named("A~")), cases("A", "", named("B")), cases("B", "", named("A"))}, ""},
		"what it stands for has an invariant": {[]*core.TypeDecl{cases("A~", "A", numbers), always(cases("A", "", numbers))}, ""},
		"another number of parts":             {[]*core.TypeDecl{cases("A~", "A", numbers, numbers), cases("A", "", numbers)}, ""},
		"other parts":                         {[]*core.TypeDecl{cases("A~", "A", numbers), cases("A", "", listOf(numbers))}, ""},
	} {
		t.Run(name, func(t *testing.T) {
			prog := &core.Program{}
			prog.Index()
			for _, d := range c.types {
				prog.AddType(d)
			}
			got := ""
			if s := sameIn(prog, func(*core.TypeDecl) bool { return false }); s != nil {
				got = strings.Join(slices.Sorted(maps.Keys(mapsOf(s.thin, s.model))), " ")
			}
			if got != c.want {
				t.Errorf("got %q and not %q", got, c.want)
			}
		})
	}
}

func mapsOf(of ...map[string]*core.Type) map[string]*core.Type {
	out := map[string]*core.Type{}
	for _, m := range of {
		maps.Copy(out, m)
	}
	return out
}

// Whatever is on the way from a value to what is deep in it counts for its size.
func TestMeasuredTypes(t *testing.T) {
	size := &core.Expr{Kind: core.Size, Args: []*core.Expr{{Kind: core.Var, Name: "x", Type: listOf(named("Outer"))}}}
	prog := &core.Program{Defs: []*core.Def{{Name: "deep", Body: size}, {Name: "ends", Decreases: []*core.Expr{{Kind: core.Size, Args: []*core.Expr{{Kind: core.Var, Name: "y", Type: named("Other")}}}}}}}
	prog.Index()
	for name, of := range map[string]*core.Type{"Outer": named("Shared"), "Shared": listOf(named("Outer")), "Other": listOf(named("Shared"))} {
		prog.AddType(&core.TypeDecl{Name: name, Struct: true, Logic: hasOnly(of)})
	}
	if got := slices.Sorted(maps.Keys(measured(prog))); !slices.Equal(got, []string{"Outer", "Shared"}) {
		t.Errorf("got %v", got)
	}
}
