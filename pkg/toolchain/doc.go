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
	// Guide is the page of the guide that shows how a type is used which only the compiler
	// makes, since its declaration cannot say so.
	Guide string `json:"guide,omitempty"`
}

var pageOfType = map[string]string{
	"Option": "code", "Result": "code", "Void": "code",
	"Shared": "coroutines", "Atomic": "coroutines", "Channel": "coroutines", "Sender": "coroutines", "Receiver": "coroutines", "Coroutine": "coroutines",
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

// usePathOf writes the path of a module as use lines have it.
func usePathOf(path string) string { return strings.ReplaceAll(path, "/", "::") }

// docOfType has what a type of the language can do, or nil if there is no such type.
func docOfType(word string) *Documented {
	var r *Documented
	for _, path := range frontend.Homes(word) {
		if std.Module(path) == nil {
			continue
		}
		of, err := Doc(usePathOf(path), "")
		if err != nil {
			continue
		}
		if r == nil {
			r = &Documented{Exports: []frontend.Export{}, Diagnostics: []*core.Diagnostic{}, Guide: pageOfType[word]}
		}
		if home, err := library(usePathOf(path)); err == nil && len(of.Diagnostics) == 0 {
			frontend.AsCalled(word, home, of.Exports)
		}
		r.Exports, r.Diagnostics = append(r.Exports, of.Exports...), append(r.Diagnostics, of.Diagnostics...)
	}
	if r != nil {
		r.Exports = append(frontend.Implements(word, std.Module), r.Exports...)
	}
	return r
}
