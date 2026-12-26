package toolchain

import (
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
// module of the standard library, such as std::strings.
func Doc(dir, module string) (*Documented, error) {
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
