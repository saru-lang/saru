package interp

import (
	"fmt"
	"path"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Outside is a place where a promise reads a list outside of its range, or calls what does.
// Nothing is known of what it finds there, so no code can be shown to give the same.
type Outside struct {
	Pos      core.Pos `json:"position"`
	Function string   `json:"function"`
	// For is an input that leads there, where it reads the element Index of a list of the
	// length Length. That is in another function, Called, if a call at Pos leads to it.
	For    string `json:"for"`
	Index  string `json:"index"`
	Length int    `json:"length"`
	Called string `json:"called,omitempty"`
}

const (
	// outsideTries is how many inputs a promise is tried with, and outsidePatience how
	// many steps these may take together.
	outsideTries    = 400
	outsidePatience = 200000
)

// Promise is something that spec.sa says for all inputs that meet its require.
type Promise struct {
	Name     string
	Params   []core.Param
	Requires []*core.Expr
	Said     []*core.Expr
}

// Of gives what a spec says of the inputs alone. What it says of the result is for the
// code to settle, also that it is in range.
func Of(s *core.Spec) Promise {
	p := Promise{s.Name, s.Params, s.Requires, nil}
	if s.Returns != nil {
		p.Said = []*core.Expr{s.Returns}
	}
	for _, e := range s.Checks {
		old := false
		each(e, func(e *core.Expr) { old = old || e.Kind == core.Old })
		if !old && !e.Reads(s.Result.Name) {
			p.Said = append(p.Said, e)
		}
	}
	return p
}

// ReadsOutside looks through promises for inputs that make them read a list outside of its
// range.
func ReadsOutside(prog *core.Program, promises []Promise) (out []Outside) {
	var g *Sampler
	for _, p := range promises {
		own, reads := map[*core.Expr]bool{}, false
		for _, e := range p.Said {
			each(e, func(e *core.Expr) {
				own[e] = true
				reads = reads || e.Kind == core.Index || e.Kind == core.Set || e.Kind == core.Call
			})
		}
		if !reads {
			continue
		}
		if g == nil {
			g = NewSampler(prog, 1)
		}
		out = append(out, g.outside(p, own)...)
	}
	return out
}

func each(e *core.Expr, visit func(*core.Expr)) {
	if e == nil {
		return
	}
	visit(e)
	for _, a := range e.Args {
		each(a, visit)
	}
	for _, a := range e.Arms {
		each(a.Result, visit)
	}
}

// outside tries one promise. Inputs begin small, so the first one that is found is easy
// to read.
func (g *Sampler) outside(p Promise, own map[*core.Expr]bool) (out []Outside) {
	if slices.ContainsFunc(p.Params, func(q core.Param) bool { return g.ends(q.Type.Logic()) == endless }) {
		return nil
	}
	met := map[*core.Expr]bool{}
	left := &purse{left: outsidePatience}
	for i := 0; i < outsideTries && left.left > 0; i++ {
		args := make([]*Value, len(p.Params))
		g.wild = false
		meets := true
		for k, q := range p.Params {
			args[k] = g.value(q.Type.Logic(), i*sizes/outsideTries)
			meets = meets && sound(left, g.prog, args[k], q.Type.Logic())
		}
		if !meets {
			continue
		}
		at := bind(p.Params, args)
		if failed, err := holds(left, g.prog, p.Requires, at); failed != nil || err != nil {
			continue
		}
		for _, e := range p.Said {
			r := reading(left, g.prog, e, at, own)
			if r == nil || met[r.at] {
				continue
			}
			met[r.at] = true
			shown := make([]string, len(args))
			for k, a := range args {
				shown[k] = p.Params[k].Name + " = " + seen(g.prog, path.Dir(p.Said[0].Pos.File), a, p.Params[k].Type).String()
			}
			o := Outside{Pos: r.at.Pos, Function: p.Name, For: brief(strings.Join(shown, ", ")), Index: r.index, Length: r.length}
			if r.at.Kind == core.Call {
				o.Called = r.at.Name
			}
			out = append(out, o)
		}
	}
	return out
}

// read is a place in a promise that leads outside of a list.
type read struct {
	at     *core.Expr
	index  string
	length int
}

// reading works out e, and gives the read that ends that, if one does: one in e itself,
// or the call in it that led there.
func reading(left *purse, prog *core.Program, e *core.Expr, at scope, own map[*core.Expr]bool) (out *read) {
	m := left.machine(prog, Budget)
	m.own = own
	defer left.pay(m)
	defer func() {
		switch r := recover().(type) {
		case nil, unknown:
		case fault:
			if r.read == nil {
				return
			}
			if at := r.read; own[at] {
				out = &read{at, r.index.String(), r.length}
			} else if r.under != nil {
				out = &read{r.under, r.index.String(), r.length}
			}
		case error:
			if r != errBudget {
				panic(r)
			}
		default:
			panic(r)
		}
	}()
	m.eval(e, at)
	return nil
}

func (m *machine) outOfRange(e *core.Expr, i *Value, n int) {
	panic(fault{msg: fmt.Sprintf("the spec reads index %s of a list of length %d at %s", i, n, e.Pos), index: i, length: n, read: e, under: m.under})
}
