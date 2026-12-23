// Package std holds the modules that come with the toolchain.
package std

import (
	"embed"
	"io/fs"
	"path"
	"strings"
)

//go:embed */*.spec */*.impl */*/*.spec */*/*.impl
var files embed.FS

// Module returns the files of the module at a path under std, or nil.
func Module(name string) map[string]string {
	dir, ok := strings.CutPrefix(name, "std/")
	if !ok {
		return nil
	}
	entries, err := fs.ReadDir(files, dir)
	if err != nil {
		return nil
	}
	var out map[string]string
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		b, err := fs.ReadFile(files, path.Join(dir, e.Name()))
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
