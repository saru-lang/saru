package toolchain

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/saru-lang/saru/pkg/cache"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// What saru test has proved and built is kept in the cache beside the programs, under a digest
// of all that it was made from: the sources of the package and of all that it needs, this saru
// with its library, and how the program was built. So nothing is taken for proved that differs
// in any of these.

// made is a program that is kept, and the tests in it if it is one of these.
type made struct {
	Program string          `json:"program"` // the name of its file in the cache
	Tests   []frontend.Test `json:"tests,omitempty"`
}

// maker is this saru, as far as it changes what is made.
type maker struct {
	dir  string // where it is kept
	saru string // a digest of the program that runs and of its library
}

func newMaker() (*maker, error) {
	kept, err := cache.Dir()
	if err != nil {
		return nil, err
	}
	at, err := os.Executable()
	if err != nil {
		return nil, err
	}
	f, err := os.Open(at)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return nil, err
	}
	if !std.Embedded() {
		for _, name := range std.Modules() {
			writeAll(h, name, std.Module(strings.ReplaceAll(name, "::", "/")))
		}
	}
	return &maker{cache.Programs(kept), hex.EncodeToString(h.Sum(nil))}, nil
}

func writeAll(w io.Writer, what string, files map[string]string) {
	fmt.Fprintf(w, "%q %d\n", what, len(files))
	for _, n := range slices.Sorted(maps.Keys(files)) {
		fmt.Fprintf(w, "%q %q\n", n, files[n])
	}
}

// key is the digest of what a package and some options are made into.
func (m *maker) key(root *frontend.Package, o native.Options, more ...string) string {
	h := sha256.New()
	fmt.Fprintf(h, "%s %q %+v %q\n", m.saru, Host(), o, more)
	number := map[*frontend.Package]int{}
	var write func(p *frontend.Package)
	write = func(p *frontend.Package) {
		if n, ok := number[p]; ok {
			fmt.Fprintf(h, "again %d\n", n)
			return
		}
		number[p] = len(number)
		fmt.Fprintf(h, "package %q %q %t %d\n", p.Name, p.Saru, p.Tests, len(p.Needs))
		writeAll(h, "files", p.Files)
		writeAll(h, "data", p.Data)
		for _, name := range slices.Sorted(maps.Keys(p.Needs)) {
			fmt.Fprintf(h, "as %q\n", name)
			write(p.Needs[name])
		}
	}
	write(root)
	return hex.EncodeToString(h.Sum(nil))
}

func (m *maker) file(key string) string { return filepath.Join(m.dir, key+".made") }

// kept gives what was made under a key, and false if it or its program is gone. Both are in use
// now, so they stay.
func (m *maker) kept(key string) (made, bool, error) {
	var out made
	text, err := os.ReadFile(m.file(key))
	if errors.Is(err, fs.ErrNotExist) {
		return out, false, nil
	} else if err != nil {
		return out, false, err
	}
	if json.Unmarshal(text, &out) != nil || out.Program == "" || filepath.Base(out.Program) != out.Program {
		return made{}, false, nil // somebody has written it who is no saru
	}
	now := time.Now()
	if os.Chtimes(filepath.Join(m.dir, out.Program), now, now) != nil || os.Chtimes(m.file(key), now, now) != nil {
		return made{}, false, nil
	}
	return out, true, nil
}

// keep notes what was made. The program is in the cache already.
func (m *maker) keep(key string, what made) error {
	text, err := json.Marshal(what)
	if err != nil {
		return err
	}
	return install(m.file(key), text)
}

// path gives the place of the program.
func (m *maker) path(what made) string { return filepath.Join(m.dir, what.Program) }
