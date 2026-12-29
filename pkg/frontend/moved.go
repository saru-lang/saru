package frontend

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A field can move out of a record that a variable owns. The record as a whole is
// gone then, and what is left of it are its other fields, each with an owner of
// its own: c.live has p.a as "p/a" from then on, and "p/" to say that this is so.
// They move, are read and are given up as variables are, and at the same places.

const partOfIt = core.PartOf

// route names a place that lies in a variable, as the fields that lead to it from
// there. It gives "" for what a function does not own, and for what lies elsewhere,
// such as an element or the field of a case.
func (c *checker) route(e *core.Expr) string {
	switch e.Kind {
	case core.Var:
		if b := c.byID(e.Name); b != nil && b.mode == core.Own && !b.ghost && c.owns(b.typ) {
			return b.id
		}
	case core.Field:
		if in := e.Args[0].Type; in == nil || in.Kind != core.Named || !c.record(in) {
			return ""
		}
		if in := c.route(e.Args[0]); in != "" {
			return in + partOfIt + e.Name
		}
	}
	return ""
}

// record says that a value of type t is no more than its fields.
func (c *checker) record(t *core.Type) bool {
	d := c.prog.Type(t.Name)
	return d.Struct && !d.Shared && !d.Opaque && !d.Mixed && len(d.Machine) == 1
}

// entire requires that nothing that a place has was moved away. How says when it
// was, if that is not plain.
func (c *checker) entire(e *core.Expr, how string) {
	var below *core.Expr
	for at := e; ; at = at.Args[0] {
		switch path := c.route(at); {
		case path == "":
		case c.live[path]:
			return
		case !c.live[path+partOfIt]:
			if at.Kind == core.Var {
				if c.onlyMoves(at.Pos, at.Type, asText(at)+" "+how) {
					c.live[path] = true
					return
				}
				core.Fail(at.Pos, "moved", "%s %s", asText(at), how)
			}
		case below == nil:
			core.Fail(at.Pos, "moved", "a part of %s %s, so only its other fields can be used", asText(at), how)
		case c.owns(below.Type):
			if c.onlyMoves(below.Pos, below.Type, asText(below)+" "+how) {
				return
			}
			core.Fail(below.Pos, "moved", "%s %s", asText(below), how)
		default:
			return
		}
		if at.Kind != core.Field && at.Kind != core.Index && at.Kind != core.Shown {
			return
		}
		below = at
	}
}

// movesPart takes a field out of the record that has it.
func (c *checker) movesPart(e *core.Expr) {
	path := c.route(e)
	if path == "" {
		if c.onlyMoves(e.Pos, e.Type, asText(e)+" would be copied here") {
			return
		}
		c.passesBy(func() { c.notMoved(e) })
		return
	}
	switch b := c.byID(core.Root(e).Name); {
	case b.bound:
		c.passesBy(func() { c.notMoved(e) })
		return
	case b.frozen:
		core.Fail(e.Pos, "borrowed", "%s cannot move while a match looks inside %s", asText(e), plain(b.id))
	}
	var in []*core.Expr
	for at := e.Args[0]; ; at = at.Args[0] {
		in = append(in, at)
		d := c.prog.Type(at.Type.Name)
		if d.Drop != "" {
			core.Fail(e.Pos, "moved", "%s cannot leave %s, because a %s does something when it is given up and needs all of its fields for that", asText(e), asText(at), at.Type)
		}
		if at.Kind == core.Var {
			break
		}
	}
	if c.prog.Type(e.Args[0].Type.Name).Machine[0].Fields[e.Index].Mode == core.Ref {
		c.passesBy(func() { c.notMoved(e) })
		return
	}
	for _, at := range slices.Backward(in) {
		of := c.route(at)
		if !c.live[of] {
			continue
		}
		delete(c.live, of)
		c.live[of+partOfIt] = true
		for _, f := range c.ownFields(at.Type) {
			c.live[of+partOfIt+f.Name] = true
		}
	}
	e.Move = true
	delete(c.live, path)
}

// ownFields lists those fields of a record that own memory.
func (c *checker) ownFields(t *core.Type) (out []core.Param) {
	for _, f := range c.prog.Type(t.Name).Machine[0].Fields {
		if !f.Ghost && f.Mode != core.Ref && c.owns(f.Type) {
			out = append(out, f)
		}
	}
	return out
}

// left takes a variable, or a part of one, off the list of those that are there. It
// gives those parts that have to be given up.
func (c *checker) left(name string) (out []string) {
	if c.live[name] {
		delete(c.live, name)
		if !strings.HasSuffix(name, partOfIt) {
			out = append(out, name)
		}
		return out
	}
	if !c.live[name+partOfIt] {
		return nil
	}
	delete(c.live, name+partOfIt)
	_, _, t := c.prog.Part(c.fnc, name)
	for _, f := range c.ownFields(t) {
		out = append(out, c.left(name+partOfIt+f.Name)...)
	}
	return out
}

// remaining lists what is there and has to be given up.
func remaining(live map[string]bool) []string {
	return slices.DeleteFunc(slices.Sorted(maps.Keys(live)), func(n string) bool { return strings.HasSuffix(n, partOfIt) })
}

// lost says why a variable that was there is no longer.
func (c *checker) lost(name string) string {
	if c.live[name+partOfIt] {
		return "a part of " + plain(name)
	}
	return plain(name)
}

// notMoved says why e cannot move, and what does instead.
func (c *checker) notMoved(e *core.Expr) {
	owner, instead := "its owner", "use replace, pop or clone"
	if root := core.Root(e); root != nil && !strings.HasPrefix(root.Name, ".") {
		owner = plain(root.Name)
		switch b := c.byID(root.Name); {
		case b.typ.IsView():
			owner, instead = owner+", which is a view", "clone it"
		case b.mode == core.Ref || b.bound:
			owner, instead = owner+", which is only lent here", "clone it"
		default:
			for at := e; at.Kind == core.Field; at = at.Args[0] {
				if !c.record(at.Args[0].Type) {
					instead = c.movesByCase(at, asText(e))
					break
				}
			}
		}
	}
	if s := c.naming; s != nil && s.Expr == e && !s.Mut && !strings.HasPrefix(s.Name, ".") && !c.prog.Single(e.Type) {
		core.Fail(e.Pos, "moved", "a part cannot be moved out of %s; %s: view %s = %s looks at it, and to own it %s", owner, s.Name, e.Type.Logic(), asText(e), instead)
	}
	core.Fail(e.Pos, "moved", "a part cannot be moved out of %s; %s", owner, instead)
}

// movesByCase says how the part of a value with several cases moves that e reads, for whoever
// wants the whole of it or a part in turn.
func (c *checker) movesByCase(e *core.Expr, wanted string) string {
	of := e.Args[0]
	d := c.prog.Type(of.Type.Name)
	name, ahead := asText(of), ""
	if of.Kind != core.Var {
		name, ahead = "value", " after value = "+name
	}
	return fmt.Sprintf("match move %s:%s gives it away in case %s(%s), and %s.clone() copies it", name, ahead, core.Plain(d.Machine[e.Variant].Name), e.Name, wanted)
}

// asText writes a place as the program text does.
func asText(e *core.Expr) string {
	switch e.Kind {
	case core.Var:
		return plain(e.Name)
	case core.Shown:
		return asText(e.Args[0])
	case core.Field:
		return asText(e.Args[0]) + "." + e.Name
	case core.Index:
		at := "..."
		switch i := e.Args[1]; i.Kind {
		case core.Var:
			at = plain(i.Name)
		case core.Num:
			at = i.Num.String()
		}
		return fmt.Sprintf("%s[%s]", asText(e.Args[0]), at)
	}
	return "this value"
}

// renewed makes a record like another one, except for the fields given, in code that
// runs. The other fields leave a record that is not needed any more. What the
// new ones are is worked out ahead of that, so that they can speak of it.
func (c *checker) renewed(e *core.Expr) *core.Expr {
	r := e.Args[0]
	c.named(r, true)
	if isPlace(r) {
		r = c.found(r)
	} else {
		r = c.hoist(c.value(r, nil))
	}
	r = behind(r)
	t := r.Type
	if t.Kind != core.Named || !c.record(t) {
		core.Fail(e.Pos, "type", "with takes a record, found %s", t)
	}
	of, fields := c.made[t.Name].of, c.prog.Type(t.Name).Machine[0].Fields
	out := node(core.Make, e.Pos)
	out.Type, out.Name, out.Args = t, c.prog.Type(t.Name).Machine[0].Name, make([]*core.Expr, len(fields))
	moves, changed := false, ""
	for i, f := range fields {
		c.visible(e, of, f)
		at := slices.IndexFunc(e.Arms, func(a *core.Arm) bool { return a.Name == f.Name })
		if at < 0 {
			moves = moves || !f.Ghost && f.Mode != core.Ref && c.owns(f.Type)
			continue
		}
		x := e.Arms[at].Result
		changed = f.Name
		switch {
		case f.Ghost:
			x = c.ghost(x, f.Type)
		case f.Mode == core.Ref:
			x = c.lend(x, f.Type)
		default:
			x = c.value(x, f.Type)
		}
		out.Args[i] = x
		e.Arms = slices.Delete(slices.Clone(e.Arms), at, at+1)
	}
	if len(e.Arms) > 0 {
		core.Fail(e.Arms[0].Pos, "type", "%s has no field %s, or it is given twice%s", t, e.Arms[0].Name, c.nowOf(t, e.Arms[0].Name))
	}
	for i, f := range fields {
		if x := out.Args[i]; x != nil && moves && !f.Ghost && f.Mode != core.Ref && !fixed(x) && !(x.Kind == core.Var && x.Move) {
			out.Args[i] = c.hoist(x)
			c.moves(out.Args[i])
		}
	}
	for i, f := range fields {
		if out.Args[i] != nil {
			continue
		}
		keep := node(core.Field, e.Pos, duplicate(r))
		keep.Name, keep.Index, keep.Type = f.Name, i, f.Type
		if out.Args[i] = keep; f.Ghost {
			continue
		}
		c.entire(keep, "was moved")
		if f.Mode == core.Ref || !c.owns(f.Type) {
			continue
		}
		if b := (*binding)(nil); c.route(keep) == "" || c.byID(core.Root(keep).Name).bound {
			if root := core.Root(keep); root != nil {
				b = c.byID(root.Name)
			}
			if b != nil && b.mode == core.MutRef && r.Kind == core.Var && changed != "" {
				core.Fail(e.Pos, "moved", "%s is lent to change it, so its field %s cannot move into another value; give the field a new value instead, as in %s.%s = ..., or write %s.clone().with(...)", asText(r), f.Name, asText(r), changed, asText(r))
			}
			core.Fail(e.Pos, "moved", "with moves the other fields, and %s does not belong to this function, so its field %s cannot move; write %s.clone().with(...), or take it with move", asText(r), f.Name, asText(r))
		}
		c.movesPart(keep)
	}
	return out
}
