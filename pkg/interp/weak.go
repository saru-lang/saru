package interp

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Weakness says why no proof can show a claim: what a function that it speaks of promises
// leaves open an answer for which it does not hold.
type Weakness struct {
	Of    *core.Fn // the function that promises too little
	Gives string   // a call of it with an answer that it may give
	Then  string   // what is wrong then
}

// Weak looks for one in what f claims. A proof knows of a call only what the function
// promises, so here a call gives anything that is promised, and not only what its code does.
func Weak(prog *core.Program, f *core.Fn) *Weakness {
	if f.Proof && f.Implements == nil || f.Extern || f.Instance || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Ghost }) {
		return nil
	}
	g := NewSampler(prog, 1)
	if slices.ContainsFunc(f.Params, func(p core.Param) bool { return g.ends(p.Type) == endless }) {
		return nil
	}
	p := &purse{left: patience}
	for i := 0; i < randomTries && p.left > 0; i++ {
		args := g.Args(f, i*sizes/randomTries, false)
		p.free = &answers{prog: prog, g: g, at: f, purse: p, given: map[string]*Value{}}
		_, why := trial(p, prog, f, args)
		// With one answer that the code does not give, it is known whose promise it is.
		if why == "" || why == Endless || len(p.free.told) != 1 || !p.free.agree(p) {
			continue
		}
		shown := make([]string, len(args))
		for i, a := range args {
			shown[i] = seen(prog, homeOf(f), a, f.Params[i].Type).String()
		}
		w := p.free.told[0]
		w.Then = brief(why)
		if len(args) > 0 {
			call := core.PlainName(f.Name) + "(" + strings.Join(shown, ", ") + ")"
			if f.Implements != nil && f.Implements.Law {
				call = "for " + call
			}
			w.Then = brief(call + " " + why)
		}
		return &w
	}
	return nil
}

// answers gives what functions may answer by their promises.
type answers struct {
	prog  *core.Program
	g     *Sampler
	at    *core.Fn          // the function whose claims are tried
	purse *purse            // what all this takes is paid from it
	given map[string]*Value // by function and arguments, since the same call gives the same
	told  []Weakness        // the answers that the code does not give
	calls []called          // those that were made, with what they gave
}

// called is a call with the values of its arguments before and after it.
type called struct {
	f             *core.Fn
	before, after []*Value
	gave          *Value
}

// agree says that every call keeps its promises, also those that speak of the function that
// gave another answer than its code does. Else no such functions exist.
func (a *answers) agree(p *purse) bool {
	for i := 0; i < len(a.calls); i++ { // to judge one may take more of them
		c := a.calls[i]
		meant := make([]*Value, len(c.before))
		for i, q := range c.f.Params {
			if q.Ghost {
				return false
			}
			var err error
			if meant[i], err = modelled(p, a.prog, c.before[i], q.Type); err != nil {
				return false
			}
		}
		if why, err := outcome(p, a.prog, c.f, c.before, meant, c.after, c.gave); why != "" || err != nil || p.left <= 0 {
			return false
		}
	}
	return true
}

// guesses is how many values are tried to find one that a promise allows.
const guesses = 12

// free says that promises tell all that proofs know of a function, and that these can be tried.
func (a *answers) free(f *core.Fn) bool {
	s := f.Implements
	if f.Proof || f.Extern || f.Constant || f.Instance || core.Foreign(f.Pos.File) || s != nil && s.Returns != nil {
		return false
	}
	if changed := changes(f); f.Result.Kind == core.Unit && changed < 0 || a.prog.Meaning(f.Result) != nil || slices.ContainsFunc(f.Params, func(p core.Param) bool {
		return p.Ghost || p.Mode == core.MutRef && changed < 0 || a.prog.Meaning(p.Type) != nil
	}) {
		return false
	}
	return !slices.ContainsFunc(a.prog.Specs, func(l *core.Spec) bool { return l.About == f.Name || s != nil && l.About == s.Name })
}

// changes finds the parameter that a function changes, if it does no more than that and changes
// one alone. It gives -1 for any other function.
func changes(f *core.Fn) int {
	is := func(p core.Param) bool { return p.Mode == core.MutRef }
	at := slices.IndexFunc(f.Params, is)
	if at < 0 || f.Result.Kind != core.Unit || slices.ContainsFunc(f.Params[at+1:], is) {
		return -1
	}
	return at
}

// change lets a call leave anything in the parameter at i that its function promises, as answer
// does for what others give. Code runs and leaves what it does, so that is known here.
func (a *answers) change(f *core.Fn, args []*Value, i int, run func() *Value) *Value {
	before, shown := make([]*Value, len(args)), make([]string, len(args))
	for k, x := range args {
		before[k], shown[k] = x.copy(), x.String()
	}
	in := "(" + strings.Join(shown, ", ") + ")"
	call := f.Name + in
	out := run()
	if v := a.given[call]; v != nil {
		*args[i] = *v.copy()
		return out
	}
	real := args[i].copy()
	for range guesses {
		if len(a.told) > 0 || a.g.r.Intn(3) == 0 {
			break
		}
		x := a.near(real, before[i], f.Params[i].Type)
		if x.equal(real) || !a.leaves(f, before, i, x, out) {
			continue
		}
		*args[i] = *x.copy()
		a.told = append(a.told, Weakness{Of: f, Gives: core.PlainName(f.Name) + in + " may leave " + brief(x.String()) + " in " + f.Params[i].Name})
		break
	}
	a.given[call] = args[i].copy()
	after := make([]*Value, len(args))
	for k, x := range args {
		after[k] = x.copy()
	}
	a.calls = append(a.calls, called{f, before, after, out})
	return out
}

// near gives a value that a promise may allow in the place of the one that code leaves: what was
// there before, the same list with another element, or any.
func (a *answers) near(real, before *Value, t *core.Type) *Value {
	switch n := a.g.r.Intn(3); {
	case n == 0:
		return before.copy()
	case n == 1 && t.IsSeq() && len(real.Parts) > 0:
		x := real.copy()
		x.Parts[a.g.r.Intn(len(x.Parts))] = a.g.value(t.Elem, 1+a.g.r.Intn(sizes))
		return x
	}
	return a.g.value(t, 1+a.g.r.Intn(sizes))
}

// leaves says that a function may leave x in the parameter at i by what it promises.
func (a *answers) leaves(f *core.Fn, before []*Value, i int, x, out *Value) bool {
	p := &purse{left: Budget}
	defer func() { a.purse.left -= Budget - p.left }()
	meant, after := make([]*Value, len(before)), slices.Clone(before)
	after[i] = x
	for k, q := range f.Params {
		var err error
		if meant[k], err = modelled(p, a.prog, before[k], q.Type); err != nil {
			return false
		}
	}
	why, err := outcome(p, a.prog, f, before, meant, after, out)
	return why == "" && err == nil && sound(p, a.prog, x, f.Params[i].Type) && p.left > 0
}

// answer gives one for a call, where code gives real, or nil if nobody knows that.
func (a *answers) answer(f *core.Fn, args []*Value, real func() *Value) *Value {
	shown := make([]string, len(args))
	for i, x := range args {
		shown[i] = x.String()
	}
	in := "(" + strings.Join(shown, ", ") + ")"
	call := f.Name + in
	if v := a.given[call]; v != nil {
		return v
	}
	v := real()
	for range guesses {
		if len(a.told) > 0 || a.g.r.Intn(3) == 0 {
			break
		}
		x := a.g.value(f.Result, 1+a.g.r.Intn(sizes))
		if v != nil && x.equal(v) || !a.allows(f, args, x) {
			continue
		}
		v = x
		a.told = append(a.told, Weakness{Of: f, Gives: core.PlainName(f.Name) + in + " may give " + brief(x.String())})
		break
	}
	a.given[call] = v
	if v != nil {
		a.calls = append(a.calls, called{f, args, args, v})
	}
	return v
}

// allows says that a function may answer x by what it promises.
func (a *answers) allows(f *core.Fn, args []*Value, x *Value) bool {
	p := &purse{left: Budget} // where each function gives what it does
	defer func() { a.purse.left -= Budget - p.left }()
	if !sound(p, a.prog, x, f.Result) {
		return false
	}
	at := bind(f.Params, args)
	for i, q := range f.Params {
		at["old "+q.Name] = args[i]
	}
	at["result"], at[core.EffectsName] = x, &Value{Kind: core.List}
	if why, err := complaint(holds(p, a.prog, f.Ensures, at)); why != "" || err != nil {
		return false
	}
	if f.Implements == nil {
		return true
	}
	why, err := judge(p, a.prog, f.Implements, args, x)
	return why == "" && err == nil
}

// promised gives an answer of a function that promises only judge, or nil if none is found.
func (m *machine) promised(d *core.Def, args []*Value) *Value {
	i := slices.IndexFunc(m.prog.Fns, func(f *core.Fn) bool { return f.Implements != nil && f.Implements.Name == d.Name })
	if i < 0 || !m.free.free(m.prog.Fns[i]) {
		return nil
	}
	f := m.prog.Fns[i]
	return m.free.answer(f, args, func() *Value {
		p := &purse{left: Budget}
		out, _, err := run(p, m.prog, f, args)
		m.free.purse.left -= Budget - p.left
		if err != nil || !m.free.allows(f, args, out) {
			return nil
		}
		return out
	})
}
