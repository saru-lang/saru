package frontend

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// A def such as
//
//	fn areFiles(effects: List[Effect]) -> bool:
//	    return all(a is File for a in effects)
//
// holds of two lists joined if it holds of both, and one with any holds if it does of one of
// them. That is a lemma of the def, which proofs use on their own, as they do with those of a
// sum or a list made with for. Without it, each list that is joined to others doubles the cases
// that a proof goes through.
//
// The same goes for one that gives such a sum or such a list: of two lists joined it gives
// what it gives of both, added up or joined.
func (c *checker) joins(d *core.Def) {
	b := d.Body
	if b == nil || len(d.Decreases) > 0 {
		return
	}
	list, join := (*core.Expr)(nil), core.And
	var single func(x *core.Expr) *core.Expr // what it gives of a list with x alone
	switch b.Kind {
	case core.All, core.Any:
		if len(b.Args) == 2 && !names(b.Args[1], b.Args[0].Name) {
			list = b.Args[0]
			single = func(x *core.Expr) *core.Expr { return replaced(b.Args[1], at(b.Name, x)) }
		}
		if b.Kind == core.Any {
			join = core.Or
		}
	case core.Call:
		list, join, single = c.wholeOf(b)
	}
	arg := slices.IndexFunc(d.Params, func(p core.Param) bool {
		return list != nil && list.Kind == core.Var && p.Name == list.Name && p.Type.IsSeq()
	})
	if arg < 0 {
		return
	}
	xs := d.Params[arg]
	of := func(list *core.Expr) *core.Expr {
		out := built(core.Call, b, d.Result)
		out.Name = d.Name
		for i, p := range d.Params {
			if i == arg {
				out.Args = append(out.Args, list)
			} else {
				out.Args = append(out.Args, variable(b, p.Name, p.Type))
			}
		}
		return out
	}
	both := func(x, y *core.Expr) *core.Expr { return built(join, b, d.Result, x, y) }
	add := func(name string, form core.Kind, extra core.Param, whole, says *core.Expr) {
		f := &core.Fn{Pos: b.Pos, Name: d.Name + " " + name, Proof: true, Group: -1, Result: nothing, Locals: map[string]core.Param{},
			Ensures: []*core.Expr{built(core.Eq, b, boolean, of(whole), says)}}
		for _, p := range append(d.Params[:len(d.Params):len(d.Params)], extra) {
			p.Mode = core.Own
			f.Params = append(f.Params, p)
		}
		d.Lemmas = append(d.Lemmas, &core.Lemma{Fn: f, Arg: arg, Form: form, Tells: true})
		c.prog.Lemma(f)
	}
	first := variable(b, xs.Name, xs.Type)
	more, one := core.Param{Name: "more'0", Type: xs.Type}, core.Param{Name: "x'0", Type: xs.Type.Elem}
	second, x := variable(b, more.Name, more.Type), variable(b, one.Name, one.Type)
	add("joined", core.Concat, more, built(core.Concat, b, xs.Type, first, second), both(of(first), of(second)))
	add("longer", core.ListOf, one, built(core.Concat, b, xs.Type, first, built(core.ListOf, b, xs.Type, x)), both(of(first), single(x)))
}

// wholeOf gives the list that a call goes through from its first element to its last, for a
// sum or a list made with for, what joins two of what it gives, and what it gives of one
// element.
func (c *checker) wholeOf(e *core.Expr) (list *core.Expr, joined core.Kind, single func(*core.Expr) *core.Expr) {
	d, w := c.prog.Def(e.Name), c.writers[e.Name]
	if w == nil || e.Args[0].Kind != core.Len {
		return nil, 0, nil
	}
	i := slices.IndexFunc(d.Lemmas, func(l *core.Lemma) bool { return l.Form == core.Add })
	if i < 0 {
		return nil, 0, nil
	}
	at := d.Lemmas[i].Arg
	list = e.Args[at]
	if list.Kind != core.Var || e.Args[0].Args[0].Kind != core.Var || e.Args[0].Args[0].Name != list.Name {
		return nil, 0, nil
	}
	for k, a := range e.Args[1:] {
		if k+1 != at && names(a, list.Name) {
			return nil, 0, nil
		}
	}
	by := map[string]*core.Expr{}
	for k, p := range d.Params {
		by[p.Name] = e.Args[k]
	}
	element := func(of, x *core.Expr) *core.Expr {
		read := built(core.Index, of, x.Type, variable(of, d.Params[at].Name, list.Type), variable(of, round, integer))
		return replaced(instead(of, render(read), x), by)
	}
	join, none := core.Concat, built(core.ListOf, e, d.Result)
	if w.sum {
		join, none = core.Add, whole(e, 0)
	}
	return list, join, func(x *core.Expr) *core.Expr {
		out := element(w.body, x)
		if !w.sum {
			out = built(core.ListOf, e, d.Result, out)
		}
		if w.cond == nil {
			return out
		}
		return built(core.Cond, e, d.Result, element(w.cond, x), out, none)
	}
}
