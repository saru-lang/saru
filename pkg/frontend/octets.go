package frontend

import (
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Promises have one kind of whole number, and the kernel one sort for bytes and
// a List[int]. The checker still tells these two apart, as code does: an element
// of bytes is an int with the mark Octet, and a list of those is bytes.
//
// So a type parameter can stand for an int with the mark. That matters only where
// the declaration has a list of the parameter, and anywhere else the mark goes, or
// there would be an Option[int] of two kinds.

// octetName is how the name of an instance has an int with the mark.
const octetName = "u8'"

// unmarked gives the type arguments of a declaration that speaks of types.
func (c *checker) unmarked(key any, mod *module, params []typeParam, types []*core.Type, args []*core.Type) []*core.Type {
	if !slices.ContainsFunc(args, func(a *core.Type) bool { return a.Octet }) {
		return args
	}
	out := slices.Clone(args)
	for i, a := range args {
		if a.Octet && i < len(params) && !c.lists(key, mod, params, types, i) {
			out[i] = integer
		}
	}
	return out
}

// unmarkedOf does it for a declared type.
func (c *checker) unmarkedOf(e *typeEntry, args []*core.Type) []*core.Type {
	var types []*core.Type
	mod := (*module)(nil)
	for _, d := range c.declarations(e) {
		types, mod = append(types, d.types()...), d.mod
	}
	return c.unmarked(e, mod, e.params, types, args)
}

// parameter is a type parameter of a declaration.
type parameter struct {
	of any
	at int
}

// lists says that one of types has a list of the type parameter at, if need be
// within another type.
func (c *checker) lists(key any, mod *module, params []typeParam, types []*core.Type, at int) bool {
	k := parameter{key, at}
	is, known := c.listing[k]
	if !known {
		here := c.here
		c.here = core.Pos{} // nothing written here is looked up
		is = c.listsIn(mod, params, types, at, map[parameter]bool{})
		c.here = here
		c.listing[k] = is
	}
	return is
}

func (c *checker) listsIn(mod *module, params []typeParam, types []*core.Type, at int, seen map[parameter]bool) bool {
	is := func(t *core.Type) bool { return t.Kind == core.Named && t.Name == params[at].name }
	var in func(t *core.Type) bool
	in = func(t *core.Type) bool {
		if t == nil || is(t) {
			return false
		}
		if t.IsSeq() && is(t.Elem) || in(t.Elem) || slices.ContainsFunc(t.Args, in) {
			return true
		}
		i := slices.IndexFunc(t.Args, is)
		if t.Kind != core.Named || t.Name == functionWord || i < 0 {
			return false
		}
		var e *typeEntry
		c.in(context{mod, nil}, func() { e = c.types[c.absolute(t.Name)] })
		for ; e != nil && i < len(t.Args); i++ {
			if k := (parameter{e, i}); is(t.Args[i]) && !seen[k] {
				seen[k] = true
				for _, d := range c.declarations(e) {
					if c.listsIn(d.mod, e.params, d.types(), i, seen) {
						return true
					}
				}
			}
		}
		return false
	}
	if slices.ContainsFunc(types, in) {
		return true
	}
	return slices.ContainsFunc(params, func(q typeParam) bool {
		return q.sig != nil && (slices.ContainsFunc(q.sig.takes, in) || in(q.sig.gives))
	})
}

// declarations gives what is written of a type: what it is, and how it is stored.
func (c *checker) declarations(e *typeEntry) (out []*typeDecl) {
	name := strings.TrimSuffix(e.name, stored)
	for _, w := range []*typeEntry{c.types[name], c.types[name+stored]} {
		if w == nil {
			continue
		}
		for _, d := range []*typeDecl{w.logic, w.machine} {
			if d != nil {
				out = append(out, d)
			}
		}
	}
	return out
}

// types gives the types that a declaration of a type has in it.
func (d *typeDecl) types() (out []*core.Type) {
	for _, v := range slices.Concat(d.Logic, d.Machine) {
		for _, f := range v.Fields {
			out = append(out, f.Type)
		}
	}
	if d.alias != nil {
		out = append(out, d.alias)
	}
	return out
}

func typesOf(ps []core.Param, result *core.Type) (out []*core.Type) {
	for _, p := range ps {
		out = append(out, p.Type)
	}
	return append(out, result)
}

// apartFromTexts refuses methods for a List[T] that a list of u8 would have too. That
// is bytes, whose methods are others, and a claim that is proved for every T would
// speak of one and the code run the other.
func (c *checker) apartFromTexts(d *typeDecl) {
	if m := c.mods[mapPath]; m != nil && d.mod.full(d.Name) == m.full("Entry") {
		core.Fail(d.Pos, "type", "an Entry of a Map cannot have these methods, because promises see a list of entries as the Map, which has its own")
	}
	if d.Name != listWord {
		return
	}
	q := d.params[0]
	if q.bound != nil {
		bad := func() (bad *core.Diagnostic) {
			defer core.Catch(&bad)
			c.bounds(d.Pos, d.params, []*core.Type{octet}, context{d.mod, nil})
			return nil
		}()
		if bad != nil {
			return
		}
	}
	core.Fail(d.Pos, "type", "a List[%s] cannot have methods where %s may be u8, because List[u8] is bytes, which have their own", q.name, q.name)
}

// inText and inList are the numbers that a type parameter stands for because of a
// list of it. They count for more than a number by itself, which has the mark
// or not as it happens.
var inText, inList = &core.Type{Kind: core.Int, Octet: true}, &core.Type{Kind: core.Int}

// unifyElement finds what a type parameter is of which t is a list.
func (c *checker) unifyElement(t, found *core.Type, solved map[string]*core.Type, unify func()) {
	name := t.Elem.Name
	number := func() bool { return solved[name] != nil && solved[name].Kind == core.Int }
	if !t.IsSeq() || t.Elem.Kind != core.Named || found.Elem.Kind != core.Int {
		unify()
		return
	}
	if number() && solved[name] != inText && solved[name] != inList {
		solved[name] = nil
	}
	if unify(); number() && solved[name] != inText && solved[name] != inList {
		if solved[name] = inList; found.Elem.Octet {
			solved[name] = inText
		}
	}
}

// handmade says that e is a list written out or made with for. What it is a list of
// is for its place to say, if that is numbers.
func handmade(e *core.Expr) bool {
	switch e.Kind {
	case core.ListOf, core.Each:
		return true
	case core.SliceOf:
		return handmade(e.Args[0])
	case core.Add, core.Concat:
		return handmade(e.Args[0]) && handmade(e.Args[1])
	case core.Cond:
		return handmade(e.Args[1]) && handmade(e.Args[2])
	}
	return false
}

// numbers says that t is a list of whole numbers, or a text.
func numbers(t *core.Type) bool { return t.IsSeq() && t.Elem.Kind == core.Int }

// beside gives the type that a list written out on one side of an operator has
// because of the other side, or nil.
func (c *checker) beside(e, other *core.Expr) *core.Type {
	if t := c.follows(e, other, false); t != nil {
		return t
	}
	if !handmade(e) || handmade(other) {
		return nil
	}
	if c.wording(other, false) {
		if t := c.guess(e, false); t != nil && numbers(t) {
			return text // [c] == "a"
		}
		return nil
	}
	if made := e.Args; (e.Kind == core.Each || e.Kind == core.ListOf) && len(made) > 0 && (c.wording(made[len(made)-1], false) || character(made[len(made)-1])) {
		if t := c.guess(other, false); t != nil && t.IsSeq() && (isBytes(t.Elem) || isString(t.Elem) || isChar(t.Elem)) {
			return t // [".." for ...] + names
		}
	}
	if other.Type != nil { // it was checked ahead
		if numbers(other.Type) {
			return other.Type
		}
		return nil
	}
	if t, bad := c.attempt(duplicate(other), false); bad == nil && numbers(t) {
		return t
	}
	return nil
}

// hasNameless says that a nameless function stands somewhere in e.
func hasNameless(e *core.Expr) (found bool) {
	visit(e, func(x *core.Expr) { found = found || x.Kind == core.Lambda })
	return found
}

// ahead checks an expression of a promise before it is known what is wanted of it. It
// gives nil, and leaves no trace, if that has to be known. A mistake within a nameless
// function is one whatever is wanted.
func (c *checker) ahead(e *core.Expr) (out *core.Expr) {
	save, scope, taken, live := *c, maps.Clone(c.scope), maps.Clone(c.taken), maps.Clone(c.live)
	var bad *core.Diagnostic
	func() {
		defer core.Catch(&bad)
		out = c.raw(duplicate(e))
	}()
	if bad != nil {
		visit(e, func(x *core.Expr) {
			if x.Kind == core.Lambda {
				visit(x.Arms[0].Result, func(x *core.Expr) {
					if x.Pos == bad.Pos {
						panic(bad)
					}
				})
			}
		})
		work := c.queue
		*c = save
		c.scope, c.taken, c.live, c.queue = scope, taken, live, work
		return nil
	}
	return out
}

// taken gives a text for the list of its numbers, or such a list for a text. This
// is what [x for x in xs] means where the other one is asked for, and to the kernel
// both are one list.
func taken(e *core.Expr, as *core.Type) *core.Expr {
	out := *e
	out.Type = as
	return &out
}

// mistaken says what to write where a text stands in the place of a list of numbers,
// or the other way around.
func mistaken(pos core.Pos, want, found *core.Type) {
	if numbers(want) && numbers(found) {
		core.Fail(pos, "type", "expected %s, found %s; [x for x in ...] makes one of the other", want, found)
	}
}
