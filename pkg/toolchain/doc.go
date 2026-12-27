package toolchain

import (
	"errors"
	"io/fs"
	"os"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// Documented has what a module lets others use, or what is wrong with it.
type Documented struct {
	Exports     []frontend.Export  `json:"exports"`
	Diagnostics []*core.Diagnostic `json:"diagnostics"`
}

// Doc lists what other modules can use of the package in dir, or of the module
// that a use line of it names. In the place of a directory stands the name of a
// module of the standard library, such as std::uuid, or that of a type of the language,
// such as List.
func Doc(dir, module string) (*Documented, error) {
	if _, none := os.Stat(dir); module == "" && errors.Is(none, fs.ErrNotExist) {
		if parts := docOfType(dir); parts != nil {
			return parts, nil
		}
	}
	root, _, err := packageIn(dir)
	if err != nil {
		return nil, err
	}
	module, err = modulePath(module)
	if err != nil {
		return nil, err
	}
	root.Shown = true
	r := &Documented{Exports: []frontend.Export{}, Diagnostics: []*core.Diagnostic{}}
	es, d := frontend.Exports(root, module, std.Module)
	if d != nil {
		r.Diagnostics = append(r.Diagnostics, d)
		return r, nil
	}
	r.Exports = append(r.Exports, es...)
	return r, nil
}

// docOfType has what a type of the language can do, or nil if there is no such type.
func docOfType(word string) *Documented {
	if e := frontend.OfLanguage(word); e != nil {
		return &Documented{Exports: []frontend.Export{*e}, Diagnostics: []*core.Diagnostic{}}
	}
	var r *Documented
	for _, path := range frontend.Homes(word) {
		if std.Module(path) == nil {
			continue
		}
		of, err := Doc("std"+strings.ReplaceAll(strings.TrimPrefix(path, "std"), "/", "::"), "")
		if err != nil {
			continue
		}
		if r == nil {
			r = &Documented{Exports: []frontend.Export{}, Diagnostics: []*core.Diagnostic{}}
		}
		r.Exports, r.Diagnostics = append(r.Exports, of.Exports...), append(r.Diagnostics, of.Diagnostics...)
	}
	return r
}
