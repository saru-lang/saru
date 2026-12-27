// Package std holds the modules that come with the toolchain.
package std

import (
	"embed"
	"io/fs"
	"os"
	"path"
	"slices"
	"strings"
	"sync"
)

//go:embed */*.sa */*/*.sa */*/*/*.sa
var files embed.FS

//go:embed modules.txt
var purposes string

// Purpose says in one line what a module is for, or "" if modules.txt does not.
func Purpose(module string) string {
	for line := range strings.Lines(purposes) {
		if name, what, ok := strings.Cut(line, " "); ok && "std::"+name == module {
			return strings.TrimSpace(what)
		}
	}
	return ""
}

// Embedded says that the modules are those that come with the toolchain, which
// cmd/provestd proves when it is built, and not those in the directory that
// SARU_STD names, for whoever works on them.
func Embedded() bool { return os.Getenv("SARU_STD") == "" }

func source() fs.FS {
	if Embedded() {
		return files
	}
	return os.DirFS(os.Getenv("SARU_STD"))
}

// Modules lists the modules as use lines name them.
func Modules() []string {
	var out []string
	fs.WalkDir(source(), ".", func(p string, d fs.DirEntry, err error) error {
		if err == nil && strings.HasSuffix(p, ".sa") {
			if m := "std::" + strings.ReplaceAll(path.Dir(p), "/", "::"); !slices.Contains(out, m) {
				out = append(out, m)
			}
		}
		return err
	})
	return out
}

// Public says that programs can use a module.
func Public(module string) bool {
	return !slices.Contains(strings.Split(module, "::"), "internal")
}

// read keeps the files of the embedded modules by their path.
var read sync.Map

// Module returns the files of the module at a path under std, or nil. Nobody changes them.
func Module(name string) map[string]string {
	if !Embedded() {
		return module(name)
	}
	if kept, ok := read.Load(name); ok {
		return kept.(map[string]string)
	}
	kept, _ := read.LoadOrStore(name, module(name))
	return kept.(map[string]string)
}

func module(name string) map[string]string {
	dir, ok := strings.CutPrefix(name, "std/")
	if !ok {
		return nil
	}
	from := source()
	entries, err := fs.ReadDir(from, dir)
	if err != nil {
		return nil
	}
	var out map[string]string
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".sa") {
			continue
		}
		b, err := fs.ReadFile(from, path.Join(dir, e.Name()))
		if err != nil {
			return nil
		}
		if out == nil {
			out = map[string]string{}
		}
		out[path.Join(name, e.Name())] = string(b)
	}
	return out
}
