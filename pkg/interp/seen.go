package interp

import (
	"path"

	"github.com/saru-lang/saru/pkg/core"
)

// homeOf is the module whose code f is.
func homeOf(f *core.Fn) string { return path.Dir(f.Pos.File) }

// seen gives v, of the type t, as a module in the directory home knows it: a value whose fields
// it cannot all name, such as a Map with its table, as what that stands for.
func seen(prog *core.Program, home string, v *Value, t *core.Type) *Value {
	for t.Kind == core.Lent {
		t = t.Elem
	}
	part := func(i int) *core.Type { return t.Elem }
	switch {
	case v.Kind == core.List && t.IsSeq():
	case v.Kind == core.Named && t.Kind == core.Named:
		d := prog.Type(t.Name)
		if d.Closed(home) {
			if stands, err := modelled(nil, prog, v, t); err == nil {
				return stands
			}
			return v
		}
		cases := d.Machine
		if cases == nil {
			cases = d.Logic
		}
		if v.Variant >= len(cases) || len(cases[v.Variant].Fields) != len(v.Parts) {
			return v
		}
		part = func(i int) *core.Type { return cases[v.Variant].Fields[i].Type }
	default:
		return v
	}
	out := *v
	out.Parts = make([]*Value, len(v.Parts))
	for i, p := range v.Parts {
		out.Parts[i] = seen(prog, home, p, part(i))
	}
	return &out
}
