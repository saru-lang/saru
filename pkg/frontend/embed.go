package frontend

import (
	"archive/tar"
	"bytes"
	"fmt"
	"maps"
	"path"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// embed reads the rest of embed("logo.png"), the bytes of a file of the package.
// A path that ends with "/" gives all files below a directory as a tar archive.
// They are what a function gives that the module does not show, and of which
// proofs know nothing but the length.
func (p *parser) embed(t token) *core.Expr {
	args := p.args()
	if len(args) != 1 || args[0].Kind != core.Text {
		core.Fail(t.pos, "embed", `embed takes the path of a file, written out as in embed("logo.png")`)
	}
	m, name := p.src, args[0].Name
	call := &core.Expr{Kind: core.Call, Pos: t.pos, Name: "embed." + name}
	if p.spec {
		core.Fail(t.pos, "embed", "%s says what is true, and nobody can tell that of a file; use embed in the other files", specFile)
	}
	if p.out != nil || m.embedded[name] {
		return call
	}
	data, ok := m.data(name)
	if !ok {
		core.Fail(t.pos, "embed", "there is no %s in the package; the path starts at the directory of this file, and names that begin with a dot are left out", name)
	}
	q := &parser{toks: lex(t.pos.File, fmt.Sprintf("fn file() -> view Bytes:\n    ensure len(result) == %d\n    return \"\"", len(data))), src: m}
	for i := range q.toks {
		q.toks[i].pos = t.pos
		if q.toks[i].kind == 't' {
			q.toks[i].text = data
		}
	}
	f := q.function()
	f.Name, f.Embeds = call.Name, true
	m.fns = append(m.fns, f)
	if m.embedded == nil {
		m.embedded = map[string]bool{}
	}
	m.embedded[name] = true
	return call
}

// data gives what a path from the module leads to.
func (m *module) data(name string) (string, bool) {
	if m.pkg == nil || path.IsAbs(name) {
		return "", false
	}
	dir := strings.TrimPrefix(strings.TrimPrefix(m.path, m.pkg.Name), "/")
	at := path.Join(dir, name)
	if !strings.HasSuffix(name, "/") {
		data, ok := m.pkg.Data[at]
		return data, ok
	}
	if at != "." {
		at += "/"
	} else {
		at = ""
	}
	var out bytes.Buffer
	w := tar.NewWriter(&out)
	found := false
	for _, n := range slices.Sorted(maps.Keys(m.pkg.Data)) {
		in, ok := strings.CutPrefix(n, at)
		if !ok {
			continue
		}
		found = true
		data := m.pkg.Data[n]
		if err := w.WriteHeader(&tar.Header{Name: in, Mode: 0o644, Size: int64(len(data))}); err != nil {
			return "", false
		}
		w.Write([]byte(data))
	}
	w.Close()
	return out.String(), found
}
