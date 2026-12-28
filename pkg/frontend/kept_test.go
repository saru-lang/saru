package frontend

import (
	"crypto/sha256"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

const keptText = `const limit = 3

type Box(n: int)

impl Box:
    fn last(self) -> int:
        return self.n

fn first(n: int) -> int:
    require n >= 0
    ensure result == n
    return n
`

func takeKept(t *testing.T, path, text string, shown bool) *module {
	t.Helper()
	m := &module{path: path, shown: shown}
	m.readKept(map[string]string{path + "/a.sa": text})
	return m
}

// What was read once serves again only for the same text at the same place, read in
// the same way.
func TestModulesAreReadAnewWhenAnythingDiffers(t *testing.T) {
	t.Parallel()
	const path = "std/kept/anew"
	body := func(m *module) *core.Stmt {
		return m.fns[slices.IndexFunc(m.fns, func(f *fnDecl) bool { return f.Name == "first" })].Body[0]
	}
	once := body(takeKept(t, path, keptText, false))
	if body(takeKept(t, path, keptText, false)) != once {
		t.Error("the same module is read again")
	}
	for what, m := range map[string]*module{
		"text":  takeKept(t, path, strings.Replace(keptText, "return n\n", "return n + 0\n", 1), false),
		"path":  takeKept(t, path+"/other", keptText, false),
		"shown": takeKept(t, path, keptText, true),
	} {
		if body(m) == once {
			t.Errorf("another %s gives what was read before", what)
		}
	}
	if got := body(takeKept(t, path, strings.Replace(keptText, "return n\n", "return 7\n", 1), false)); got.Expr.Kind != core.Num {
		t.Errorf("a change of the text is not seen: %v", got.Expr.Kind)
	}
}

// A program gets all that reading a module gives, for each module of the library.
func TestWhatIsKeptIsAllThatIsRead(t *testing.T) {
	t.Parallel()
	for _, name := range std.Modules() {
		path := strings.ReplaceAll(name, "::", "/")
		read, taken := &module{path: path, shown: true}, &module{path: path, shown: true}
		read.read(std.Module(path))
		taken.readKept(std.Module(path))
		if !reflect.DeepEqual(read, taken) {
			t.Errorf("%s lacks something of what was read", name)
		}
	}
}

// Each program can do with its declarations what it likes.
func TestProgramsDoNotShareDeclarations(t *testing.T) {
	t.Parallel()
	const path = "std/kept/apart"
	var all sync.WaitGroup
	for range 8 {
		all.Go(func() {
			m := takeKept(t, path, keptText, false)
			for _, f := range m.fns {
				if f.mod != m || f.Name != "first" && f.Name != "Box.last" {
					t.Errorf("%s belongs to another program", f.Name)
				}
				f.Name, f.Params[0].Name, f.Params[0].Default = "changed", "changed", &core.Expr{}
				f.Ensures = append(f.Ensures, nil)
				for i := range f.Requires {
					f.Requires[i] = nil
				}
			}
			for _, d := range slices.Concat(m.machine, m.logic) {
				d.Name = "changed"
				for _, v := range slices.Concat(d.Machine, d.Logic) {
					for i := range v.Fields {
						v.Fields[i].Name = "changed"
					}
				}
			}
			delete(m.consts, "limit")
		})
	}
	all.Wait()
	if err := KeptAsRead(); err != nil {
		t.Error(err)
	}
}

// Not in parallel, for what it spoils is found by whoever looks.
func TestAChangeOfWhatIsKeptIsFound(t *testing.T) {
	const path = "std/kept/spoiled"
	m := takeKept(t, path, keptText, false)
	defer everKept.Range(func(key, found any) bool {
		if is := found.(*keptModule).is.Load(); is != nil && is.path == path {
			everKept.Delete(key.([sha256.Size]byte))
		}
		return true
	})
	for _, f := range m.fns {
		if f.Name == "first" {
			f.Body[0].Expr.Name = "other"
		}
	}
	if err := KeptAsRead(); err == nil || !strings.Contains(err.Error(), path) {
		t.Errorf("got %v", err)
	}
}

// The names that a home declares are those of its text, whichever program asks first and
// however many do at once.
func TestNamesOfHomesAreShared(t *testing.T) {
	spec := func(i int) string {
		return fmt.Sprintf("pub fn first%d(xs: List[int]) -> int:\n    return 1\n\ntype Way%d = Left%d(n: int) | Right%d\nlaw third%d():\n", i, i, i, i, i)
	}
	const homes = 5
	defer func() {
		for i := range homes {
			everDeclared.Delete(spec(i))
		}
	}()
	var all sync.WaitGroup
	for from := range 8 {
		all.Go(func() {
			for k := range homes {
				i := (from + k) % homes // each begins with another one
				want := fmt.Sprintf("first%d Way%d Left%d Right%d third%d", i, i, i, i, i)
				if got := strings.Join(declaredBy(spec(i)), " "); got != want {
					t.Errorf("got %s, not %s", got, want)
				}
			}
		})
	}
	all.Wait()
	if err := KeptAsRead(); err != nil {
		t.Error(err)
	}
	declaredBy(spec(0))[0] = "other"
	if err := KeptAsRead(); err == nil || !strings.Contains(err.Error(), "other") {
		t.Errorf("a change is not found: %v", err)
	}
}

func TestAMistakeIsToldEachTime(t *testing.T) {
	t.Parallel()
	for range 2 {
		var d *core.Diagnostic
		func() {
			defer core.Catch(&d)
			takeKept(t, "std/kept/mistaken", "fn f(:\n", false)
		}()
		if d == nil || d.Code != "syntax" {
			t.Fatalf("got %v", d)
		}
		d.Message = "changed" // which is for this program alone
	}
}
