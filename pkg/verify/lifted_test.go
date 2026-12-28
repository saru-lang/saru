package verify

import (
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

const liftedCode = `fn run(f: fn(int) -> int, x: int) -> int:
    return f(x)
fn here(a: int, b: int, x: int) -> int:
    return run(fn(v) = v * (a + 1) + b, x) + run(fn(v) = v * a + (b + 1), x)
`

// Whatever takes a function apart in another way than its body says is found out.
func TestWrongPartsOfFunctions(t *testing.T) {
	given := &core.Expr{Kind: core.Var, Name: "v", Type: &core.Type{Kind: core.Int}}
	for _, c := range []struct {
		name   string
		change func(l *lifted)
	}{
		{"", func(l *lifted) {}},
		{"parts in another order", func(l *lifted) { slices.Reverse(l.parts) }},
		{"a part that is missing", func(l *lifted) { l.parts[1] = l.parts[0] }},
		{"a part that depends on what is given", func(l *lifted) {
			l.parts[0] = given
		}},
		{"another rest", func(l *lifted) { l.rest = l.rest.Args[0] }},
	} {
		prog, d := frontend.Load(&frontend.Package{Shown: true, Files: map[string]string{"spec.sa": liftedCode}}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		g := declared(prog, true, nil)
		var of []*core.Def
		for _, d := range prog.Defs {
			if at := isNameless(prog, d); at != nil && strings.HasPrefix(at.Name, "fn(v)") {
				of = append(of, d)
			}
		}
		if len(of) != 2 || g.oneOf(of[0]) || !g.oneOf(of[1]) {
			t.Fatal("these are two functions with one rest")
		}
		for _, d := range of {
			l := *g.same.lifted[d.Params[0].Type.Name]
			l.parts = slices.Clone(l.parts)
			c.change(&l)
			g.same.lifted[d.Params[0].Type.Name] = &l
			if found := fails(func() { g.defs([]*core.Def{d}) }); found != (c.name != "") {
				t.Errorf("%s: found is %v for %s", c.name, found, d.Name)
			}
		}
	}
}

// What stands for a def because of the functions in it may itself have an earlier one that does the
// same. The jq evaluator jiku has such defs.
func TestOneDefForAll(t *testing.T) {
	g := &gen{same: &sameness{other: map[string]string{"third": "second", "second": "first", "first": "first"}}}
	for _, name := range []string{"first", "second", "third"} {
		if of := g.named(name); of != "first" {
			t.Errorf("%s is %s", name, of)
		}
	}
	if of := g.named("another"); of != "another" {
		t.Errorf("another is %s", of)
	}
}

func fails(do func()) (failed bool) {
	defer func() { failed = recover() != nil }()
	do()
	return
}
