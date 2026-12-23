// Package std holds the modules that come with the toolchain.
package std

import (
	"embed"
	"io/fs"
	"os"
	"path"
	"slices"
	"strings"
)

//go:embed */*.spec */*.impl */*/*.spec */*/*.impl
var files embed.FS

// Embedded says that the modules are those that come with the toolchain, which
// its tests prove, and not those in the directory that ATTEST_STD names, for
// whoever works on them.
func Embedded() bool { return os.Getenv("ATTEST_STD") == "" }

func source() fs.FS {
	if Embedded() {
		return files
	}
	return os.DirFS(os.Getenv("ATTEST_STD"))
}

// Modules lists the modules as use lines name them.
func Modules() []string {
	var out []string
	fs.WalkDir(source(), ".", func(p string, d fs.DirEntry, err error) error {
		if err == nil && strings.HasSuffix(p, ".impl") {
			if m := "std." + strings.ReplaceAll(path.Dir(p), "/", "."); !slices.Contains(out, m) {
				out = append(out, m)
			}
		}
		return err
	})
	return out
}

// Module returns the files of the module at a path under std, or nil.
func Module(name string) map[string]string {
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
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".spec") && !strings.HasSuffix(e.Name(), ".impl") {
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
