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

// These are not decided yet. Each says of a kind of type that has no line of its own whether
// its values can be there twice. Nothing else in the compiler depends on the answer, but for
// the copies without a word, which Owns allows of whatever has no memory.
const (
	smallCanClone = true // a type that owns nothing, such as a record of two numbers
	bareCanClone  = true // a type whose cases have no fields
	mixedCanClone = true // an interface that is used as a type
)

// orderedCanClone has the modules whose code copies a T of which only Ordered is asked, since a
// type parameter has one interface. For a type that does not say Clone this is a copy that
// nobody allowed.
var orderedCanClone = []string{sortedPath}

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
func (c *checker) needsClone(pos core.Pos, t *core.Type, why string) {
	if of := c.clones(t, map[string]bool{}); of != nil {
		core.Fail(pos, "owner", "%s", c.oneOwner(t, of, why))
	}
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
		return unless(mixedCanClone, t)
	case d.Opaque:
		return unless(c.asksClone(t), t)
	case of == nil || of.nameless:
		return nil // a function, whose parts the compiler has chosen
	case !of.saysClone() && !throughout(of):
		if bareCanClone && bare(d) || smallCanClone && !c.prog.Owns(t) {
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

// asksClone says of the stand-in of a type parameter that what is checked now asks for Clone. The
// stand-in is the same with and without it, so that nothing is proved twice. Where nothing has
// type parameters, it stands for itself.
func (c *checker) asksClone(t *core.Type) bool {
	by := c.opaque[t.Name]
	if len(c.at.params) == 0 || by != nil && by.clone != nil {
		return true
	}
	if by != nil && by.name == "Ordered" && slices.ContainsFunc(orderedCanClone, c.at.mod.is) {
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

func unless(can bool, t *core.Type) *core.Type {
	if can {
		return nil
	}
	return t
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
			return fmt.Sprintf("a %s may be of a type that cannot be %s, since %s does not ask for that; it does with fn clone(self) -> Self", name, why, by.name)
		}
		return fmt.Sprintf("a %[1]s may be of a type that cannot be %[2]s; write [%[1]s: %[3]s]", name, why, cloneWord)
	}
	out := fmt.Sprintf("a %s has one owner", of.Shown())
	if !core.Same(t, of) {
		out = fmt.Sprintf("this %s cannot be %s: a %s has one owner", t.Shown(), why, of.Shown())
	}
	from := c.made[of.Name].of
	if from == nil || from.logic == nil && from.machine == nil {
		return out
	}
	at := from.logic
	if at == nil {
		at = from.machine
	}
	if at.mod == c.at.mod || at.mod.pkg != nil && !at.mod.std() && at.mod.pkg.Name == "" {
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
			if of := c.clones(f.Type, map[string]bool{t.Name: true}); of != nil && !c.prog.Type(of.Name).Opaque {
				core.Fail(d.clone.pos, "owner", "a %s cannot be there twice, because its field %s has a %s, which has one owner", d.Name, f.Name, of.Shown())
			}
		}
	}
}

// clonesOf requires of the types that a declaration is given what it asks for with Clone.
func (c *checker) clonesOf(pos core.Pos, params []typeParam, args []*core.Type) {
	for i, p := range params {
		if p.clone != nil && i < len(args) {
			c.needsClone(pos, args[i], "copied")
		}
	}
}

// unowned fails with what is wrong with an argument if it is about owners. The type of such a
// one is not known either, but to say that would hide the reason.
func (c *checker) unowned(args []*core.Expr, machine bool) {
	for _, a := range args {
		if a.Kind == core.Lambda {
			continue
		}
		if _, bad := c.attempt(duplicate(a), machine); bad != nil && (bad.Code == "owner" || bad.Code == "moved") {
			core.Fail(bad.Pos, bad.Code, "%s", bad.Message)
		}
	}
}
