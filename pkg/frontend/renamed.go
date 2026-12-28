package frontend

import (
	"fmt"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

// renameOf finds what a name that a module of the standard library does not have is called
// now, if it had that name before. A name with a dot belongs to a type.
func (m *module) renameOf(name string) (std.Renamed, bool) {
	if !m.std() {
		return std.Renamed{}, false
	}
	return std.Now(usePath(m.path), strings.ReplaceAll(name, stored, ""))
}

// now ends a message about such a name with the new one.
func (m *module) now(name string) string {
	r, ok := m.renameOf(name)
	if !ok {
		return ""
	}
	return m.leadsTo(r)
}

func (m *module) leadsTo(r std.Renamed) string {
	if in, name, ok := r.Elsewhere(); ok {
		return fmt.Sprintf("; it is %s.%s of %s now", lastOf(in), name, in)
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
	m, r, ok := c.renameOf(t, name)
	if !ok {
		return ""
	}
	return m.leadsTo(r)
}

// renameOf finds it, with the module that has the name.
func (c *checker) renameOf(t *core.Type, name string) (m *module, r std.Renamed, ok bool) {
	in := func(of *module, name string) {
		if !ok {
			m = of
			r, ok = of.renameOf(name)
		}
	}
	if t.Kind == core.Named {
		if of := c.opaque[t.Name]; of != nil && of.mod != nil {
			in(of.mod, of.name+"."+name)
			return m, r, ok
		}
	}
	e := c.entry(t)
	if e == nil {
		return nil, r, false
	}
	d := e.logic
	if d == nil {
		d = e.machine
	}
	if d == nil {
		return nil, r, false
	}
	short := strings.TrimSuffix(d.Name, stored)
	in(d.mod, short+"."+name)
	if of, renamed := std.Before(usePath(d.mod.path), short); renamed {
		in(d.mod, of.Old+"."+name) // the list has the name with that of the type before
	}
	c.promisesOfAll(e, func(of *interfaceDecl) { in(of.mod, of.name+"."+name) })
	return m, r, ok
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

// nowAtHome does it for a method that a home of the type offered.
func (c *checker) nowAtHome(t *core.Type, name string) string {
	for _, word := range homesOf(t) {
		if now := c.nowIn(word, name); now != "" {
			return now
		}
	}
	return ""
}

// nowIn does it for what stands behind the word of a home, such as effects.
func (c *checker) nowIn(word, name string) string {
	for _, m := range c.home(word) {
		if now := m.now(name); now != "" {
			return now
		}
	}
	return ""
}

// nowOfCall does it for the function that a call names, with its module ahead or not.
func (c *checker) nowOfCall(e *core.Expr) string {
	of, name, ok := strings.Cut(e.Name, ".")
	if m := c.at.mod.seen[of]; ok && m != nil {
		return m.now(name)
	}
	return ""
}

// languageNow does it for a type that the compiler makes, or for the word that made one.
func languageNow(name string) string {
	name, _, _ = strings.Cut(name, ".")
	for _, r := range std.Renames() {
		if r.Old != name || !strings.HasPrefix(r.Module, "std::builtin::") {
			continue
		}
		if strings.Contains(r.New, "(") {
			return "; write " + r.New
		}
		return "; it is called " + r.New + " now"
	}
	return ""
}

func moduleNow(path string) string {
	r, ok := std.Now("", usePath(path))
	if slices.Contains(std.AtHome(), usePath(path)) {
		return "; what it had belongs to the types of the language now, as in xs.sort(), and needs no use line"
	}
	if ok && r.New == "" {
		if in := splitOff(usePath(path)); in != "" {
			return "; it is gone, and " + in + " has some of its names"
		}
		return "; it is gone"
	}
	if ok {
		return "; it is " + r.New + " now"
	}
	return ""
}

// splitOff gives the module that some names of this one went to, if there is one.
func splitOff(module string) string {
	for _, r := range std.Renames() {
		if in, _, ok := r.Elsewhere(); ok && r.Module == module {
			return in
		}
	}
	return ""
}

func lastOf(path string) string { return path[strings.LastIndexByte(path, ':')+1:] }
