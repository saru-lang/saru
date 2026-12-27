package main

import (
	"fmt"
	"slices"
	"strings"

	"github.com/saru-lang/saru/std"
)

// before gives the names that std/renamed.txt has for something that is called
// otherwise now, or "". Whoever implements an interface has a method because of that, so
// its names count there too.
func before(m *Module, i *Item) string {
	name := i.Name
	if i.Of != "" && i.Kind != aCase {
		name = i.Of + "." + name
	}
	var out []string
	add := func(old string) {
		if !slices.Contains(out, old) {
			out = append(out, old)
		}
	}
	for _, r := range std.Renames() {
		moved, _ := std.Now("", r.Module)
		switch {
		case (r.Module == ofLibrary+m.Name || moved.New == ofLibrary+m.Name) && r.New == name:
			add(r.Old)
		case r.Module != "" && r.New == ofLibrary+m.Name+"."+name:
			add(strings.TrimPrefix(r.Module, ofLibrary) + "::" + r.Old)
		case m.Type != "" && strings.TrimSuffix(r.New, "()") == name:
			add(strings.TrimPrefix(r.Module, ofLibrary) + "::" + r.Old)
		case r.Module == "" && r.New == ofLibrary+m.Name && (i.Kind == aType || i.Kind == aFunction && i.Of == ""):
			add(strings.TrimPrefix(r.Old, ofLibrary) + "::" + name)
		}
	}
	if len(out) > 0 || i.Kind != aMethod {
		return strings.Join(out, ", ")
	}
	asked := m.implements(i.Of)
	for _, r := range std.Renames() {
		of, now, ok := strings.Cut(r.New, ".")
		if _, old, member := strings.Cut(r.Old, "."); ok && member && now == i.Name && slices.Contains(asked, r.Module[strings.LastIndexByte(r.Module, ':')+1:]+"."+of) {
			add(old)
		}
	}
	return strings.Join(out, ", ")
}

// implements lists the interfaces that a type says it has, each with its module. A type
// that is none of the module may have all those that the module declares.
func (m *Module) implements(name string) (out []string) {
	of := m.Name[strings.LastIndexByte(m.Name, ':')+1:] + "."
	at := slices.IndexFunc(m.Items, func(i *Item) bool { return i.Kind == aType && i.Name == name })
	if at < 0 {
		for _, i := range m.Items {
			if i.Kind == anInterf {
				out = append(out, of+i.Name)
			}
		}
		return out
	}
	_, list, _ := strings.Cut(plain(m.Items[at].Sig), " implements ")
	for _, n := range strings.Split(list, ", ") {
		if !strings.Contains(n, ".") {
			n = of + n
		}
		out = append(out, n)
	}
	return out
}

// changed writes the names that a release has changed as a table for each module.
func changed(release string) string {
	var out strings.Builder
	module := "none"
	for _, r := range std.Renames() {
		if r.Release != release {
			continue
		}
		if r.Module != module {
			if module != "none" {
				out.WriteString("\n")
			}
			module = r.Module
			title := "`" + module + "`"
			if module == "" {
				title = "Modules"
			}
			fmt.Fprintf(&out, "### %s\n\n| Before | Now |\n| --- | --- |\n", title)
		}
		now := "`" + r.New + "`"
		if r.New == "" {
			now = "gone"
		}
		fmt.Fprintf(&out, "| `%s` | %s |\n", r.Old, now)
	}
	return out.String()
}
