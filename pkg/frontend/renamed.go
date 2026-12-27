package frontend

import (
	"fmt"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

// now ends a message about a name that a module of the standard library does not have
// with what it is called now, if it had that name before. A name with a dot belongs to a
// type.
func (m *module) now(name string) string {
	r, ok := std.Now(usePath(m.path), strings.ReplaceAll(name, stored, ""))
	if !ok || !m.std() {
		return ""
	}
	if in, name, ok := r.Elsewhere(); ok {
		return fmt.Sprintf("; it is %s.%s of %s now, and saru fmt changes it by itself", lastOf(in), name, in)
	}
	_, last, _ := strings.Cut(r.New, ".")
	switch r.Is() {
	case "method":
		if of, _, _ := strings.Cut(r.New, "."); m.hasSelf(r.New) {
			return fmt.Sprintf("; it is a method of %s now: write x.%s(...) for %s(x, ...)", of, last, r.Old)
		}
	case "member":
		return "; it is called " + last + " now"
	}
	if strings.Contains(r.New, "(") {
		return "; write " + r.New
	}
	return "; it is called " + r.New + " now"
}

func (m *module) hasSelf(name string) bool {
	f := m.fnNamed(name)
	return f == nil || len(f.Params) > 0 && f.Params[0].Name == "self"
}

// nowOf does this for a method or a field of the type t.
func (c *checker) nowOf(t *core.Type, name string) string {
	if t.Kind == core.Named {
		if of := c.opaque[t.Name]; of != nil && of.mod != nil {
			return of.mod.now(of.name + "." + name)
		}
	}
	e := c.entry(t)
	if e == nil {
		return ""
	}
	d := e.logic
	if d == nil {
		d = e.machine
	}
	if d == nil {
		return ""
	}
	short := strings.TrimSuffix(d.Name, stored)
	out := d.mod.now(short + "." + name)
	if r, ok := std.Before(usePath(d.mod.path), short); ok && out == "" {
		out = d.mod.now(r.Old + "." + name) // the list has the name with that of the type before
	}
	c.promisesOfAll(e, func(of *interfaceDecl) {
		if out == "" {
			out = of.mod.now(of.name + "." + name)
		}
	})
	return out
}

// calledBefore names the method of a type that has what an interface asks for under the name
// that this had before.
func (c *checker) calledBefore(d *typeDecl, of *interfaceDecl, name string) string {
	r, ok := std.Before(usePath(of.mod.path), of.name+"."+name)
	if !ok || !of.mod.std() {
		return ""
	}
	_, old, _ := strings.Cut(r.Old, ".")
	if d.mod.fnNamed(strings.TrimSuffix(d.Name, stored)+"."+old) == nil {
		return ""
	}
	return fmt.Sprintf("; it was called %s before", old)
}

// nowOfCase does it for a constructor of t, which may leave out the module.
func (c *checker) nowOfCase(t *core.Type, name string) string {
	e := c.entry(t)
	if e == nil || e.logic == nil {
		return ""
	}
	return e.logic.mod.now(name[strings.LastIndexByte(name, '.')+1:])
}

// nowOfCall does it for the function that a call names, with its module ahead or not.
func (c *checker) nowOfCall(e *core.Expr) string {
	of, name, ok := strings.Cut(e.Name, ".")
	if m := c.at.mod.seen[of]; ok && m != nil {
		return m.now(name)
	}
	return ""
}

func moduleNow(path string) string {
	r, ok := std.Now("", usePath(path))
	if ok && r.New == "" {
		if in := splitOff(usePath(path)); in != "" {
			return "; it is gone, and " + in + " has some of its names"
		}
		return "; it is gone"
	}
	if ok {
		return "; it is " + r.New + " now, and saru fmt changes it by itself"
	}
	return ""
}
