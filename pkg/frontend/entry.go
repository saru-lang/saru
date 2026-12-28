package frontend

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

const (
	// EntryFile is the file that makes a directory a program, which begins at
	// the function EntryName of that file.
	EntryFile = "main.sa"
	EntryName = "main"

	entryUse  = coroutinesUse + "entry"
	entryPath = "std/internal/entry"
	begin     = inner + "begin"
)

// Program says whether the package at hand is a program.
func (p *Package) Program() bool {
	_, ok := p.Files[EntryFile]
	return ok && !p.Std
}

// entry writes the function that the system calls, which hands the arguments to
// main and gives the code that the program ends with.
func (m *module) entry() {
	at := core.Pos{File: EntryFile, Line: 1, Col: 1}
	if _, ok := m.open[EntryName]; ok {
		core.Fail(at, "entry", "main is where the program begins and no promise, so %s cannot declare it", specFile)
	}
	var f *fnDecl
	for _, g := range m.fns {
		if g.Name == EntryName {
			f = g
		}
	}
	if f == nil || f.Pos.File != EntryFile {
		core.Fail(at, "entry", "%s has the function that the program begins with: fn main(args: List[bytes])", EntryFile)
	}
	if len(f.Params) != 1 || !f.Params[0].Type.IsSeq() || !core.Same(f.Params[0].Type.Elem, ownBytes) || f.Params[0].Mode == core.MutRef {
		core.Fail(f.Pos, "entry", "main takes the arguments of the program and nothing else: fn main(args: List[bytes])")
	}
	end := "    return ENTRY.ended(main(args))"
	switch f.Result.Kind {
	case core.Unit:
		end = "    main(args)\n    return 0"
	case core.I64:
		end = "    code = main(args)\n    return code if 0 <= code < 256 else 255"
	default:
		m.uses[entryUse] = token{text: entryPath, pos: f.Pos}
	}
	m.begins(f.Pos, end)
}

// begins adds the function that the system calls, with the lines of its body.
func (m *module) begins(at core.Pos, body string) {
	p := &parser{toks: lex(at.File, "fn BEGIN(move args: List[bytes]) -> int:\n"+body), src: m}
	names := strings.NewReplacer("BEGIN", begin, "ENTRY", entryUse)
	for i := range p.toks {
		p.toks[i].pos, p.toks[i].text = at, names.Replace(p.toks[i].text)
	}
	m.fns = append(m.fns, p.function())
}
