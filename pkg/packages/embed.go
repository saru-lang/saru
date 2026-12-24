package packages

import (
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"strings"
)

// embeds finds what the sources may put into a program. The frontend decides
// which of these places are more than words in a comment.
var embeds = regexp.MustCompile(`\bembed\("([^"\\\n]+)"\)`)

// gather reads the files that the sources of a package name in embed, so that
// its digest covers them as well.
func (s *source) gather(dir string) error {
	for n, text := range s.files {
		for _, m := range embeds.FindAllStringSubmatch(text, -1) {
			at := path.Join(path.Dir(n), m[1])
			if at == ".." || strings.HasPrefix(at, "../") {
				continue
			}
			err := filepath.WalkDir(filepath.Join(dir, filepath.FromSlash(at)), func(p string, d fs.DirEntry, err error) error {
				if err != nil {
					return nil // the frontend tells that nothing is there
				}
				if at != "." && strings.HasPrefix(d.Name(), ".") {
					if d.IsDir() {
						return filepath.SkipDir
					}
					return nil
				}
				if !d.Type().IsRegular() {
					return nil
				}
				name, err := filepath.Rel(dir, p)
				if err != nil {
					return err
				}
				b, err := os.ReadFile(p)
				if err == nil {
					if s.data == nil {
						s.data = map[string]string{}
					}
					s.data[filepath.ToSlash(name)] = string(b)
				}
				return err
			})
			if err != nil {
				return err
			}
		}
	}
	return nil
}
