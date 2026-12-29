package verify

import (
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/kernel"
)

// gathered writes the call of a function that the compiler made for a sum or a list with for the
// way it stands in a program, such as sum(x for x in xs[:n] if x > 0).
func (e *writer) gathered(t *kernel.Term) (string, bool) {
	d, sums := e.Defs[t.Name], strings.HasPrefix(t.Name, "sum(")
	if d == nil || d.Body == nil || d.Body.Op != kernel.OpIte || !sums && !strings.HasPrefix(t.Name, "[") || len(t.Args) != len(d.Params) {
		return "", false
	}
	rounds, low, ends := d.Params[0], kernel.Num(0), d.Body.Args[0]
	if ends.Op != kernel.OpLe || ends.Args[0].Key() != rounds.Key() {
		return "", false
	}
	if ends.Args[1].Op == kernel.OpVar {
		low = ends.Args[1]
	}
	item, when := d.Body.Args[2], (*kernel.Term)(nil)
	if item.Op == kernel.OpIte && item.Args[2].Op == kernel.OpApp && item.Args[2].Name == t.Name {
		item, when = item.Args[1], item.Args[0]
	}
	before, item := added(item, t.Name, sums)
	if item == nil {
		return "", false
	}
	if sums && when == nil && item.Op == kernel.OpIte && item.Args[2].Op == kernel.OpNum && item.Args[2].Num.Sign() == 0 {
		item, when = item.Args[1], item.Args[0]
	}
	if when == nil {
		when = kernel.True()
	}
	round, own := before.Args[0], "each'"+strconv.Itoa(len(e.binds))
	reads := func(x *kernel.Term) bool { return item.Free()[x.Name] || when.Free()[x.Name] }
	var over *kernel.Term
	each := kernel.Var(own, kernel.Int)
	for _, p := range d.Params[1:] {
		if p.Sort.Elem() == "" {
			continue
		}
		x := kernel.At(p, round)
		one := kernel.Var(own, x.Sort)
		if a, b := instead(item, x, one), instead(when, x, one); (contains(item, x) || contains(when, x)) && !a.Free()[rounds.Name] && !b.Free()[rounds.Name] {
			over, each, item, when = p, one, a, b
			break
		}
	}
	if over == nil {
		if item, when = instead(item, round, each), instead(when, round, each); reads(rounds) {
			return "", false
		}
	}
	in := map[string]*kernel.Term{}
	for i, p := range d.Params {
		in[p.Name] = t.Args[i]
	}
	from, to := low.Subst(in), t.Args[0]
	source := ""
	switch starts := from.Op == kernel.OpNum && from.Num.Sign() == 0; {
	case over != nil:
		list := over.Subst(in)
		if source = e.show(list); !starts || to.Key() != kernel.Len(list).Key() {
			source += e.bounds(kernel.Slice(list, from, to))
		}
	case starts:
		source = "range(" + e.alone(to) + ")"
	default:
		source = "range(" + e.alone(from) + ", " + e.alone(to) + ")"
	}
	name := e.letter()
	if over != nil {
		name = e.nameOf([]string{"x", "y", "z"})
	}
	e.names[own], e.binds = name, append(e.binds, name)
	defer func() { e.binds = e.binds[:len(e.binds)-1]; delete(e.names, own) }()
	text := e.alone(item.Subst(in)) + " for " + name + " in " + source
	if when.Op != kernel.OpTrue {
		text += " if " + e.alone(when.Subst(in))
	}
	if sums {
		return "sum(" + text + ")", true
	}
	return "[" + text + "]", true
}

// added gives the call for the rounds ahead of the last one, and what that one adds, or nil.
func added(t *kernel.Term, name string, sums bool) (before, item *kernel.Term) {
	op := kernel.OpPush
	if sums {
		op = kernel.OpAdd
	}
	if t.Op != op || len(t.Args) != 2 {
		return nil, nil
	}
	for i, x := range t.Args {
		if x.Op == kernel.OpApp && x.Name == name && len(x.Args) > 0 {
			return x, t.Args[1-i]
		}
	}
	return nil, nil
}

// instead puts by where t has part.
func instead(t, part, by *kernel.Term) *kernel.Term {
	key, been := part.Key(), map[*kernel.Term]*kernel.Term{}
	var in func(t *kernel.Term) *kernel.Term
	in = func(t *kernel.Term) *kernel.Term {
		if t.Key() == key {
			return by
		}
		if x := been[t]; x != nil {
			return x
		}
		out := t
		if args := slices.Clone(t.Args); len(args) > 0 {
			for i, a := range args {
				args[i] = in(a)
			}
			c := kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Args: args, Variant: t.Variant, Index: t.Index}
			out = &c
		}
		been[t] = out
		return out
	}
	return in(t)
}

// takesSelf says that a function is a method, also of a type that is a list to proofs, such as bytes.
func (e *writer) takesSelf(name string) bool {
	d := e.Defs[name]
	return d != nil && len(d.Params) > 0 && d.Params[0].Name == "self"
}

// method writes the call of a method behind its value.
func (e *writer) method(t *kernel.Term) (string, bool) {
	whole := untyped(t.Name)
	at := strings.LastIndexByte(whole, '.')
	if at < 0 {
		return "", false
	}
	of, name := whole[:at], whole[at+1:]
	if len(t.Args) == 0 || of == "f64" || strings.ContainsAny(of+name, "[]()") || untypedAll(string(t.Args[0].Sort)) != of && !e.takesSelf(t.Name) {
		return "", false
	}
	args := make([]string, len(t.Args)-1)
	for i, a := range t.Args[1:] {
		args[i] = e.alone(a)
	}
	self := e.show(t.Args[0])
	if t.Args[0].Op == kernel.OpMul {
		self = "(" + self + ")"
	}
	return self + "." + name + "(" + strings.Join(args, ", ") + ")", true
}
