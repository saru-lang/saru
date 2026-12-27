package std

import (
	_ "embed"
	"slices"
	"strings"
	"sync"
)

//go:embed renamed.txt
var renamed string

// Renamed is a public name that the library had before. A name with a dot in it belongs
// to a type. The old and the new name of a module begin with std::, and it has no Module.
type Renamed struct {
	Release  string // the first one with the new name
	Module   string // as in a use line, with std::
	Old, New string // the new one begins with std:: if another module has it: std::fs.read; a module that is gone has none
}

// Elsewhere gives the module that has the new name if that is another one, and the name there.
func (r Renamed) Elsewhere() (module, name string, ok bool) {
	if r.Module == "" || !strings.HasPrefix(r.New, "std::") {
		return "", "", false
	}
	return strings.Cut(r.New, ".")
}

// Is says what kind of thing the name is for whoever has to change it: "module",
// "function", also for one of a type, "method" if a function has become one, "member" for a method or a field of a
// type, or "type", also for a constructor.
func (r Renamed) Is() string {
	switch {
	case r.Module == "":
		return "module"
	case strings.Contains(r.Old, "."):
		return "member"
	case r.Old[0] >= 'A' && r.Old[0] <= 'Z':
		return "type"
	case strings.Contains(r.New, ".") && !strings.Contains(r.New, "(") && !strings.HasPrefix(r.New, "std::"):
		return "method"
	}
	return "function"
}

// Renames gives all names that have changed, in the order of renamed.txt.
var Renames = sync.OnceValue(func() (out []Renamed) {
	release := ""
	for line := range strings.Lines(renamed) {
		if strings.HasPrefix(line, "#") {
			continue
		}
		words := strings.Fields(line)
		switch {
		case len(words) == 1:
			release = strings.Trim(words[0], "[]")
		case len(words) == 2:
			out = append(out, Renamed{Release: release, Old: words[0], New: strings.TrimPrefix(words[1], "-")})
		case len(words) > 2:
			out = append(out, Renamed{Release: release, Module: "std::" + words[0], Old: words[1], New: strings.Join(words[2:], " ")})
		}
	}
	return out
})

// Now finds what a name of a module is called now. The module of a module is "".
func Now(module, name string) (Renamed, bool) {
	all := Renames()
	i := slices.IndexFunc(all, func(r Renamed) bool { return r.Module == module && r.Old == name })
	if i < 0 {
		return Renamed{}, false
	}
	return all[i], true
}

// Before finds what a name of a module was called before.
func Before(module, name string) (Renamed, bool) {
	all := Renames()
	i := slices.IndexFunc(all, func(r Renamed) bool { return r.Module == module && r.New == name })
	if i < 0 {
		return Renamed{}, false
	}
	return all[i], true
}

// AtHome gives the modules that went into std/builtin, with std::. Their names belong to
// a type now, and no module took their place.
var AtHome = sync.OnceValue(func() (out []string) {
	for _, r := range Renames() {
		if slices.Contains(out, r.Module) || r.Module == "" {
			continue
		}
		if _, renamed := Now("", r.Module); !renamed && Module(strings.ReplaceAll(r.Module, "::", "/")) == nil {
			out = append(out, r.Module)
		}
	}
	return out
})

// IsOfType says that the new name is that of a function, a law or a type that a type of
// the language has, and no method and no expression, whose arguments have one letter.
func (r Renamed) IsOfType() bool {
	name, brackets := strings.CutSuffix(r.New, "()")
	of, last, ok := strings.Cut(name, ".")
	return ok && len(of) > 1 && !strings.ContainsAny(last, ".( ") && (brackets || r.Is() == "type")
}
