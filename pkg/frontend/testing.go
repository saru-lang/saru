package frontend

import (
	"fmt"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// The tests of a package stand in the files of its directory TestsDir, which are a module
// of their own. A function there with no parameter and no result is a test. It starts the
// program and looks at it from outside, so it uses the standard library alone.

// TestsDir is the directory with the tests of a package.
const TestsDir = "tests"

const (
	testingPath = "std/test"
	// place is the parameter of the functions there that calls leave out: it is the file and
	// the line of the call.
	place = "place"
)

// Test is a function that saru test runs.
type Test struct {
	Name string
	Pos  core.Pos
	// Programs has those that it starts, once somebody has looked.
	Programs []string
}

// placed gives the place of a call for the parameter of std::test that stands for it, and nil
// for any other.
func placed(e *core.Expr, q core.Param) *core.Expr {
	if q.Name != place || q.Default == nil || !strings.HasPrefix(q.Default.Name, testingPath+apartBy) {
		return nil
	}
	x := node(core.Text, e.Pos)
	x.Name = fmt.Sprintf("%s:%d", e.Pos.File, e.Pos.Line)
	return x
}

// fits refuses a use line that tests cannot have, or only they.
func (p *Package) fits(use token) {
	switch {
	case p.Tests && !strings.HasPrefix(use.text, "std/"):
		core.Fail(use.pos, "test", "a test starts the program and looks at it from outside, so it uses std:: alone; what %s does is promised in its %s", usePath(use.text), specFile)
	case !p.Tests && !p.looks && use.text == testingPath:
		core.Fail(use.pos, "test", "%s is for the files in %s/, which saru test runs", usePath(use.text), TestsDir)
	}
}

func (f *fnDecl) isTest() bool {
	return len(f.Params) == 0 && f.Result.Kind == core.Unit && !f.Proof && !f.lemma && !f.Embeds && !strings.Contains(f.Name, ".")
}

// testing writes the function that the system calls, which runs the test that its argument
// names.
func (m *module) testing() {
	m.pkg.Named = nil
	var body strings.Builder
	body.WriteString("    name = args[0] if len(args) > 0 else \"\"\n")
	at := core.Pos{File: specFile, Line: 1, Col: 1}
	if _, ok := m.pkg.Files[specFile]; ok {
		core.Fail(at, "test", "nobody uses what stands in %s/, so it has no %s", TestsDir, specFile)
	}
	for _, f := range m.fns {
		if f.isTest() {
			at = f.Pos
			fmt.Fprintf(&body, "    if name == %q:\n        %s()\n        return 0\n", f.Name, f.Name)
			m.pkg.Named = append(m.pkg.Named, Test{Name: f.Name, Pos: f.Pos})
		}
	}
	if len(m.pkg.Named) == 0 {
		core.Fail(at, "test", "there is no test in %s/: a test is a fn without parameters and without a result", TestsDir)
	}
	m.begins(at, body.String()+"    return 0")
}
