package frontend

import (
	"fmt"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A value can be there twice only if its type says so, with implements Clone. The compiler
// writes the code, so a type has nothing to add, and a type parameter says it in brackets.
//
// Clone is a word of the language and not looked up like the other interfaces, since what it
// asks for is no method of a program but a property of all that a type holds.
const cloneWord = "Clone"

// noClone keeps the name for the language, so that it means the same wherever it is read.
func (p *parser) noClone(name token) string {
	if name.text == cloneWord && !p.src.std() {
		core.Fail(name.pos, "reserved", "%s is what a type implements whose values can be there twice; use another name", cloneWord)
	}
	return name.text
}

// asksForClone says that an interface has fn clone(self) -> Self, which asks for Clone. Any
// other function of that name would be another one than every value has.
func (p *parser) asksForClone(f *fnDecl) bool {
	if f.Name != twins || len(f.Params) != 1 || f.Params[0].Name != "self" || f.Params[0].Mode == core.MutRef {
		return false
	}
	return f.Result != nil && f.Result.Kind == core.Named && f.Result.Name == selfType && len(f.Body) == 0 && (len(f.Requires)+len(f.Ensures) == 0 || p.src.std())
}

// needsClone requires that a value of type t can be there twice.
func (c *checker) needsClone(pos core.Pos, t *core.Type, why string) { c.asksFor(pos, t, why, "") }

// asksFor requires it for what who says.
func (c *checker) asksFor(pos core.Pos, t *core.Type, why, who string) {
	for of := c.clones(t, map[string]bool{}); of != nil; of = c.clones(t, map[string]bool{}) {
		c.lacksWord(of, func() { core.Fail(pos, "owner", "%s%s", who, c.oneOwner(t, of, why)) })
	}
}

// lacksWord fails because of, a type or a part of one, does not say Clone. Where somebody
// looks for all mistakes, a type of the package is named once and then taken as if it said it,
// so that the other types are found that lack it as well.
func (c *checker) lacksWord(of *core.Type, fails func()) {
	if d := c.ownType(of); d == nil || c.mistakes == nil || c.shadowed {
		fails()
	} else {
		var bad *core.Diagnostic
		func() {
			defer core.Catch(&bad)
			fails()
		}()
		d.clone = &token{text: cloneWord, pos: d.Pos}
		if slices.ContainsFunc(c.mistakes.left, func(o *core.Diagnostic) bool { return o.Pos.File == bad.Pos.File && o.Pos.Line == bad.Pos.Line }) {
			bad.Pos = d.Pos // of two in one line only the first is told
		}
		c.mistakes.passes(bad)
	}
}

// onlyMoves fails if a value of type t cannot be used once more for no other reason than that
// its type does not say Clone, and has no memory. how says what became of the value.
func (c *checker) onlyMoves(pos core.Pos, t *core.Type, how string) bool {
	if c.prog.Owns(t) || !c.owns(t) {
		return false
	}
	for of := c.clones(t, map[string]bool{}); of != nil; of = c.clones(t, map[string]bool{}) {
		c.lacksWord(of, func() { core.Fail(pos, "owner", "%s: %s", how, c.oneOwner(t, of, "copied")) })
	}
	return true
}

// ownType gives the declaration of t if it can be changed by whoever is told about it.
func (c *checker) ownType(t *core.Type) *typeDecl {
	from := c.made[t.Name].of
	if c.prog.Type(t.Name).Opaque || from == nil || from.logic == nil && from.machine == nil {
		return nil
	}
	at := from.logic
	if at == nil {
		at = from.machine
	}
	if at.mod == c.at.mod || at.mod.pkg != nil && !at.mod.std() && at.mod.pkg.Name == "" {
		return at
	}
	return nil
}

// clones gives what stands in the way of a second value of type t, which is t itself or a part
// of it, or nil. A view and what is behind a Shared or an end of a channel are not copied.
func (c *checker) clones(t *core.Type, within map[string]bool) *core.Type {
	switch {
	case t.IsSeq():
		if t.Elem.Kind == core.Lent {
			return nil
		}
		return c.clones(t.Elem, within)
	case t.Kind == core.Lent:
		return c.clones(t.Elem, within)
	case t.Kind != core.Named || within[t.Name]:
		return nil
	}
	within[t.Name] = true
	d, of := c.prog.Type(t.Name), c.made[t.Name].of
	switch {
	case d.Shared:
		return nil
	case d.Mixed:
		return t
	case d.Opaque:
		if c.asksClone(t) {
			return nil
		}
		return t
	case of == nil || of.nameless:
		return nil // a function, whose parts the compiler has chosen
	case !of.saysClone() && !throughout(of):
		if bare(d) {
			return nil
		}
		return t
	}
	stored := d.Machine
	if stored == nil {
		stored = d.Logic
	}
	for _, v := range stored {
		for _, f := range v.Fields {
			if f.Ghost || f.Mode == core.Ref || f.Type.Kind == core.Slice || f.Type.Kind == core.Lent {
				continue
			}
			if in := c.clones(f.Type, within); in != nil {
				return in
			}
		}
	}
	return nil
}

// owns says that a value of type t has one owner at a time, so that it moves where it is not
// copied by name. Others are copied without a word, since they have no memory and their type
// lets them be there twice.
func (c *checker) owns(t *core.Type) bool {
	return c.prog.Owns(t) || t.Kind == core.Named && c.clones(t, map[string]bool{}) != nil
}

// asksClone says of the stand-in of a type parameter that what is checked now asks for Clone. The
// stand-in is the same with and without it, so that nothing is proved twice. Where nothing has
// type parameters, it stands for itself.
func (c *checker) asksClone(t *core.Type) bool {
	by := c.opaque[t.Name]
	if len(c.at.params) == 0 || by != nil && by.clone != nil {
		return true
	}
	return slices.ContainsFunc(c.at.params, func(p typeParam) bool {
		return p.clone != nil && c.at.args[p.name] != nil && c.at.args[p.name].Name == t.Name
	})
}

// standsForAny says that what is checked now is the code as it is written, for any type or for
// none, and not once more for the types that a promise uses it with. What a promise says of
// values that cannot be there twice is no copy.
func (c *checker) standsForAny() bool {
	for _, t := range c.at.args {
		if t.Kind != core.Named || !c.prog.Type(t.Name).Opaque {
			return false
		}
	}
	return true
}

// sameClones requires that code asks for Clone where its promise does, as whoever calls it sees
// the promise alone.
func sameClones(pos core.Pos, name string, code, promise []typeParam) {
	for i, p := range code {
		if i < len(promise) && (p.clone != nil) != (promise[i].clone != nil) {
			who, other := "the promise", "code"
			if p.clone != nil {
				who, other = other, who
			}
			core.Fail(pos, "signature", "%s of %s asks for [%s: %s] and %s does not; both have to say it", who, name, p.name, cloneWord, other)
		}
	}
}

// throughout says of the types of the language itself, such as an Option, a string and several
// values, that these can be there twice if what is in them can.
func throughout(of *typeEntry) bool {
	return owned[of.name] || textTypes[of.name] || strings.HasPrefix(of.name, core.Several)
}

func bare(d *core.TypeDecl) bool {
	for _, v := range d.Machine {
		if len(v.Fields) > 0 {
			return false
		}
	}
	return !d.Struct
}

func (e *typeEntry) saysClone() bool {
	return e.logic != nil && e.logic.clone != nil || e.machine != nil && e.machine.clone != nil
}

// oneOwner says why there is one value of type t only, of which of is the part that decides.
func (c *checker) oneOwner(t, of *core.Type, why string) string {
	d := c.prog.Type(of.Name)
	if d.Opaque && !d.Mixed {
		name, _, _ := strings.Cut(of.Shown(), ":")
		if by := c.opaque[of.Name]; by != nil {
			return fmt.Sprintf("a %[1]s may be of a type that cannot be %[2]s, since %[3]s does not ask for that; write [%[1]s: %[3]s + %[4]s]", name, why, by.name, cloneWord)
		}
		return fmt.Sprintf("a %[1]s may be of a type that cannot be %[2]s; write [%[1]s: %[3]s]", name, why, cloneWord)
	}
	out := fmt.Sprintf("a %s has one owner", of.Shown())
	if by := c.opaque[of.Name]; d.Mixed && by != nil && by.sig != nil {
		out = fmt.Sprintf("a %s owns what it reads, whatever that is, so it has one owner", of.Shown())
	} else if d.Mixed {
		out = fmt.Sprintf("a %s may be of any type that implements it, so it has one owner", of.Shown())
	}
	if !core.Same(t, of) {
		out = fmt.Sprintf("this %s cannot be %s: %s", t.Shown(), why, out)
	}
	if from := c.made[of.Name].of; from == nil || from.logic == nil && from.machine == nil {
		return out
	}
	if at := c.ownType(of); at != nil {
		line := cloneWord
		for _, n := range at.implements {
			line += ", " + n.text
		}
		return out + fmt.Sprintf(", because its type does not say that it can be there twice; if it may, write implements %s behind the type %s at %s", line, at.Name, at.Pos)
	}
	return out + ", and the module that declares it does not let it be there twice; hand this one on, or make another one"
}

// keepsClone requires of a type that says Clone that all its parts can be there twice, whatever
// its type parameters are.
func (c *checker) keepsClone(d *typeDecl, t *core.Type) {
	c.single(d.clone.pos, t, "copied")
	for _, v := range c.prog.Type(t.Name).Machine {
		for _, f := range v.Fields {
			if f.Ghost || f.Mode == core.Ref || f.Type.Kind == core.Slice || f.Type.Kind == core.Lent {
				continue
			}
			for {
				of := c.clones(f.Type, map[string]bool{t.Name: true})
				if of == nil || c.prog.Type(of.Name).Opaque && !c.prog.Type(of.Name).Mixed {
					break
				}
				c.lacksWord(of, func() {
					core.Fail(d.clone.pos, "owner", "a %s cannot be there twice, because its field %s has a %s: %s", d.Name, f.Name, of.Shown(), c.oneOwner(of, of, "copied"))
				})
			}
		}
	}
}

// clonesOf requires of the types that the declaration of that name is given what it asks for
// with Clone.
func (c *checker) clonesOf(pos core.Pos, name string, params []typeParam, args []*core.Type) {
	for i, p := range params {
		if p.clone != nil && i < len(args) {
			c.asksFor(pos, args[i], "copied", fmt.Sprintf("%s takes only a %s that can be copied: ", core.Plain(name), p.name))
		}
	}
}

// unowned fails with what is wrong with an argument if it is about owners. The type of such a
// one is not known either, but to say that would hide the reason.
func (c *checker) unowned(args []*core.Expr) {
	for _, a := range args {
		if a.Kind == core.Lambda {
			continue
		}
		if _, bad := c.attempt(duplicate(a), true); bad != nil && (bad.Code == "owner" || bad.Code == "moved") {
			core.Fail(bad.Pos, bad.Code, "%s", bad.Message)
		}
	}
}
