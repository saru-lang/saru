package interp

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

var mostByte = big.NewInt(255)

// strict looks at a promise as code would compute it, word for word. A promise counts with
// numbers of any size and cuts a list at places that it has not, and code does neither.
type strict struct {
	prog *core.Program
	own  map[*core.Expr]bool // what is looked at, without what it calls
	at   map[*core.Expr]site
	spec *core.Spec
	more []*core.Expr // what the spec would require beside what it does
	met  []mishap
	// any gives an answer of a function of which nothing is promised.
	any func(*core.Def) *Value
}

// mishap is a place in a promise where code would go wrong.
type mishap struct {
	at  *core.Expr
	why string
	// lost says that no code can make up for it, since the promise has no value then, or one
	// that code cannot have.
	lost bool
	// whole says that it is about the answer and not about one step to it.
	whole bool
	// within is the place in what is called there where it does go wrong, or none.
	within core.Pos
	// byte says that it is about a number that has to be a byte.
	byte bool
	// unmet is what is false of what is called or made there, and in has what its names are.
	unmet *core.Expr
	in    *names
}

func (s *strict) note(e *core.Expr, format string, args ...any) {
	if s != nil && s.own[e] {
		s.met = append(s.met, mishap{at: e, why: fmt.Sprintf(format, args...)})
	}
}

// lost ends the run, as nothing is known of what comes of it.
func (s *strict) lost(e *core.Expr, format string, args ...any) {
	if s != nil && s.own[e] {
		s.met = append(s.met, mishap{at: e, why: fmt.Sprintf(format, args...), lost: true})
		panic(fault{msg: "no value"})
	}
}

// required gives what a function asks of whoever calls it.
func (s *strict) required(d *core.Def) []*core.Expr {
	switch f := s.prog.Fn(d.Name); {
	case d.Name == s.spec.Name:
		return slices.Concat(s.spec.Requires, s.more)
	case d.Gathers:
		return nil
	case s.prog.Spec(d.Name) != nil:
		return s.prog.Spec(d.Name).Requires
	case d.Requires != nil:
		return d.Requires
	case f != nil && f.Implements != nil:
		return f.Implements.Requires
	case f != nil:
		return f.Requires // of a method
	}
	return nil
}

// calls looks whether what a function requires is true of what it is given. Without that
// nothing is known of its answer if its promise judges it, or rests on the require.
func (s *strict) calls(m *machine, e *core.Expr, d *core.Def, at scope) {
	if s == nil || !s.own[e] {
		return
	}
	for _, p := range d.Params {
		if v := at[p.Name]; v.Kind == core.Int && p.Type.Kind == core.Int && !v.I.IsInt64() {
			return // which was noted where the number is made
		}
	}
	for _, r := range s.required(d) {
		if x, in := m.falseIn(r, at, given(d, e, s.at[e].names), 0); x != nil {
			s.met = append(s.met, mishap{at: e, unmet: x, in: in, lost: d.Body == nil || d.Requires != nil || d.Name == s.spec.Name && len(s.more) > 0})
			return
		}
	}
}

// given says what the parameters are in a call.
func given(d *core.Def, e *core.Expr, in *names) *names {
	out := &names{}
	for i, p := range d.Params {
		out = out.with(p.Name, e.Args[i], in)
	}
	return out
}

// deepest is how far into functions that say whether something is so one looks for what is not.
const deepest = 4

// refuses says that what a function requires is false of what it is given.
func refuses(prog *core.Program, f *core.Fn, args []*Value) bool {
	p := &purse{}
	if f.Implements == nil {
		failed, err := holds(p, prog, f.Requires, bind(f.Params, args))
		return err == nil && failed != nil
	}
	meant := make([]*Value, len(args))
	for i, q := range f.Params {
		if q.Ghost {
			return false
		}
		var err error
		if meant[i], err = modelled(p, prog, args[i], q.Type); err != nil {
			return false
		}
	}
	ok, err := admits(p, prog, f.Implements, meant)
	return err == nil && !ok
}

// falseIn gives the first part of a claim that is false, or nil, and what the names in it are.
func (m *machine) falseIn(e *core.Expr, at scope, in *names, deep int) (*core.Expr, *names) {
	if e.Kind == core.And {
		if x, of := m.falseIn(e.Args[0], at, in, deep); x != nil {
			return x, of
		}
		return m.falseIn(e.Args[1], at, in, deep)
	}
	if m.eval(e, at).B {
		return nil, nil
	}
	if e.Kind == core.Call && deep < deepest {
		if d := m.prog.Def(e.Name); tellsWhether(d) {
			own := scope{}
			for i, p := range d.Params {
				own[p.Name] = m.eval(e.Args[i], at)
			}
			return m.falseIn(d.Body, own, given(d, e, in), deep+1)
		}
	}
	return e, in
}

// tellsWhether says that a function gives no more than that some claims are true together.
func tellsWhether(d *core.Def) bool {
	return d.Body != nil && (d.Body.Kind == core.And || d.Body.Kind == core.Call || ordered(d.Body))
}

// gives looks at a value that was made.
func (s *strict) gives(m *machine, e *core.Expr, args []*Value, v *Value) {
	if s == nil || !s.own[e] {
		return
	}
	switch e.Kind {
	case core.Add, core.Sub, core.Mul, core.Neg, core.Shl:
		if v.Kind == core.Int && !v.I.IsInt64() {
			s.note(e, "is %s, which no int of code can be", v.I)
		}
	case core.ListOf:
		if e.Type.Elem != nil && e.Type.Elem.Octet {
			for i, a := range args {
				if a.I.Sign() < 0 || a.I.Cmp(mostByte) > 0 {
					s.met = append(s.met, mishap{at: e.Args[i], why: fmt.Sprintf("is %s, which is no byte", a.I), byte: true})
				}
			}
		}
	case core.Make:
		d := s.prog.Type(e.Type.Name)
		if d == nil || d.Model != nil {
			return
		}
		for _, x := range d.Always {
			if x, in := m.falseIn(x, scope{"self": v}, (&names{}).with("self", e, s.at[e].names), 0); x != nil {
				s.met = append(s.met, mishap{at: e, unmet: x, in: in, lost: true})
				return
			}
		}
	}
}

// step is something on the way to a place in a promise: a condition, or a name that stands for
// each of many.
type step struct {
	when *core.Expr // or nil
	each *core.Expr // the All or Any that binds it
	in   *names
}

// site is how a promise comes to a place in it.
type site struct {
	names *names
	way   []step
}

// names has what the names at a place stand for, the last one first.
type names struct {
	up   *names
	name string
	is   *core.Expr // or nil for one that stands for each of many
	in   *names     // where is stands
}

func (n *names) with(name string, is *core.Expr, in *names) *names {
	return &names{up: n, name: name, is: is, in: in}
}

func not(e *core.Expr) *core.Expr {
	if e.Kind == core.Not {
		return e.Args[0]
	}
	return &core.Expr{Kind: core.Not, Pos: e.Pos, Type: e.Type, Args: []*core.Expr{e}}
}

// sites finds the way to each place in a promise.
func sites(prog *core.Program, e *core.Expr, at site, out map[*core.Expr]site) {
	if out[e].names != nil || e == nil {
		return
	}
	out[e] = at
	under := func(a *core.Expr, when *core.Expr) {
		to := at
		if when != nil {
			to.way = append(slices.Clip(at.way), step{when: when, in: at.names})
		}
		sites(prog, a, to, out)
	}
	switch e.Kind {
	case core.And:
		under(e.Args[0], nil)
		under(e.Args[1], e.Args[0])
	case core.Or:
		under(e.Args[0], nil)
		under(e.Args[1], not(e.Args[0]))
	case core.Cond:
		under(e.Args[0], nil)
		under(e.Args[1], e.Args[0])
		under(e.Args[2], not(e.Args[0]))
	case core.LetIn:
		under(e.Args[0], nil)
		sites(prog, e.Args[1], site{at.names.with(e.Name, e.Args[0], at.names), at.way}, out)
	case core.Case:
		of := e.Args[0]
		under(of, nil)
		d := prog.Type(of.Type.Name)
		for _, a := range e.Arms {
			is := &core.Expr{Kind: core.Is, Pos: a.Pos, Name: a.Name, Variant: a.Variant, Type: &core.Type{Kind: core.Bool}, Args: []*core.Expr{of}}
			to := site{at.names, append(slices.Clip(at.way), step{when: is, in: at.names})}
			for i, n := range a.Binds {
				if n != "_" && d != nil {
					f := d.Logic[a.Variant].Fields[i]
					to.names = to.names.with(n, &core.Expr{Kind: core.Field, Pos: a.Pos, Name: f.Name, Variant: a.Variant, Index: i, Type: f.Type, Args: []*core.Expr{of}}, at.names)
				}
			}
			sites(prog, a.Result, to, out)
		}
	case core.All, core.Any:
		for _, a := range e.Args[:len(e.Args)-1] {
			under(a, nil)
		}
		sites(prog, e.Args[len(e.Args)-1], site{at.names.with(e.Name, nil, nil), append(slices.Clip(at.way), step{each: e, in: at.names})}, out)
	default:
		for _, a := range e.Args {
			under(a, nil)
		}
	}
}

// longest is how many parts a claim may have to be written as a require.
const longest = 60

// tooLong ends the writing of what nobody would read, or what no words are there for.
type tooLong struct{}

// written gives an expression in terms of the parameters alone, or nil if that is too long.
func written(e *core.Expr, in *names) (out *core.Expr) {
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(tooLong); !ok {
				panic(r)
			}
			out = nil
		}
	}()
	left := longest
	return (&rewriter{left: &left}).put(e, in)
}

type rewriter struct {
	left  *int
	bound []string
}

func (w *rewriter) put(e *core.Expr, in *names) *core.Expr {
	if *w.left--; *w.left < 0 {
		panic(tooLong{})
	}
	switch e.Kind {
	case core.Var, core.Old:
		for n := in; n != nil; n = n.up {
			if n.name != e.Name || e.Kind == core.Old {
				continue
			}
			if n.is == nil {
				return e
			}
			return w.put(n.is, n.in)
		}
		if slices.Contains(w.bound, e.Name) {
			panic(tooLong{}) // two of the same name
		}
		x := *e
		x.Kind = core.Var
		return &x
	case core.LetIn:
		return w.put(e.Args[1], in.with(e.Name, e.Args[0], in))
	case core.Case:
		panic(tooLong{})
	}
	x := *e
	x.Args = make([]*core.Expr, len(e.Args))
	for i, a := range e.Args {
		if (e.Kind == core.All || e.Kind == core.Any) && i == len(e.Args)-1 {
			x.Args[i] = (&rewriter{w.left, append(slices.Clip(w.bound), e.Name)}).put(a, in.with(e.Name, nil, nil))
			continue
		}
		x.Args[i] = w.put(a, in)
	}
	if of := x.Args; e.Kind == core.Field && of[0].Kind == core.Make && of[0].Variant == e.Variant {
		return of[0].Args[e.Index]
	}
	return &x
}
