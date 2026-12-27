package toolchain

import (
	"fmt"
	"maps"
	"os"
	"path"
	"path/filepath"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/format"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/packages"
	"github.com/saru-lang/saru/std"
)

// Formatted has the files of a package that were not in the layout and the
// order that all files have, and what is wrong with those that cannot be read.
type Formatted struct {
	Files       []*format.File
	Diagnostics []*core.Diagnostic
	// Left has what a person still has to change, if some of the files had forms of before: one
	// mistake of each declaration, as far as they can be told.
	Left []*core.Diagnostic
}

// Format gives the files of the package in dir their layout and their order.
// With only, it says what it would do and writes nothing.
func Format(dir string, only bool) (*Formatted, error) {
	files, err := packages.Files(dir)
	if err != nil {
		return nil, err
	}
	moved := false
	r := formatted(files, func(renewed map[string]string) { moved = rename(dir, files, renewed) })
	if moved {
		now := maps.Clone(files)
		for _, f := range r.Files {
			now[f.Name] = f.Text
		}
		r.Left = left(dir, now)
	}
	for _, d := range r.Left {
		d.Pos.File = filepath.Join(dir, d.Pos.File)
	}
	for _, f := range r.Files {
		f.Name = filepath.Join(dir, f.Name)
	}
	for _, d := range r.Diagnostics {
		d.Pos.File = filepath.Join(dir, d.Pos.File)
	}
	for _, f := range r.Files {
		if !only {
			if err := replace(f.Name, f.Text); err != nil {
				return nil, err
			}
		}
	}
	return r, nil
}

// rename gives what a package calls by a name of before its new one where only the types tell
// what is meant, so the package is read with all that it uses, if it can be. files has the new
// forms of those in was. It says whether any of them had something of before.
func rename(dir string, was, files map[string]string) bool {
	moved := !maps.Equal(was, files)
	if !slices.ContainsFunc(slices.Collect(maps.Values(files)), frontend.HasFormer) {
		return moved
	}
	found, _ := formers(dir, files)
	calls := map[string][]frontend.Former{}
	for _, f := range found {
		calls[f.Pos.File] = append(calls[f.Pos.File], f)
	}
	for n, all := range calls {
		files[n] = frontend.Rename(files[n], all)
	}
	return moved || len(found) > 0
}

func formers(dir string, files map[string]string) (found []frontend.Former, left []*core.Diagnostic) {
	root, err := packages.Load(dir)
	if err != nil {
		return nil, nil // check says what is wrong
	}
	root.Files, root.Shown = files, std.Embedded()
	return frontend.Formers(root, std.Module)
}

// formatted goes through the modules one by one, because the spec.sa of each
// gives the order of its other files. further, if it is there, changes the new forms of all
// files once more.
func formatted(files map[string]string, further func(renewed map[string]string)) *Formatted {
	modules := map[string]map[string]string{}
	for n, text := range files {
		d := path.Dir(filepath.ToSlash(n))
		if modules[d] == nil {
			modules[d] = map[string]string{}
		}
		modules[d][n] = text
	}
	renewed := map[string]string{}
	for _, of := range modules {
		maps.Copy(renewed, format.Renewed(of))
	}
	if further != nil {
		further(renewed)
	}
	r := &Formatted{}
	for _, d := range slices.Sorted(maps.Keys(modules)) {
		out, bad := format.ModuleAs(modules[d], renewed)
		for _, f := range out {
			if f.Changed() {
				r.Files = append(r.Files, f)
			}
		}
		r.Diagnostics = append(r.Diagnostics, bad...)
	}
	return r
}

// replace puts a new text in the place of a file at once, so that a failure on
// the way leaves the old one.
func replace(name, text string) error {
	old, err := os.Stat(name)
	if err != nil {
		return err
	}
	tmp, err := os.CreateTemp(filepath.Dir(name), ".saru-fmt-*")
	if err != nil {
		return err
	}
	defer os.Remove(tmp.Name())
	_, err = tmp.WriteString(text)
	for _, next := range []func() error{func() error { return tmp.Chmod(old.Mode().Perm()) }, tmp.Sync, tmp.Close} {
		if e := next(); err == nil {
			err = e
		}
	}
	if err != nil {
		return err
	}
	return os.Rename(tmp.Name(), name)
}

// remind says in one line that files are not as Format would write them, with
// one declaration that belongs elsewhere.
func remind(files map[string]string) string {
	r := formatted(files, nil)
	moved, such := 0, ""
	for _, f := range r.Files {
		moved += len(f.Moved)
		if such == "" && len(f.Moved) > 0 {
			m := f.Moved[0]
			such = fmt.Sprintf("%s:%d: %s belongs at the start of the file", f.Name, m.From, m.What)
			if m.Below != "" {
				such = fmt.Sprintf("%s:%d: %s belongs below %s", f.Name, m.From, m.What, m.Below)
			}
		}
	}
	switch {
	case len(r.Files) == 0:
		return ""
	case moved > 1:
		return fmt.Sprintf("order: %s (and %d more); saru fmt puts them there", such, moved-1)
	case moved == 1:
		return fmt.Sprintf("order: %s; saru fmt puts it there", such)
	}
	return fmt.Sprintf("layout: saru fmt would write %s in another way", r.Files[0].Name)
}
