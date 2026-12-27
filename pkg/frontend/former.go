package frontend

import (
	"cmp"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

// Former is a call of a method by the name that it had before, where only the type of what
// it is called on tells that this is meant.
type Former struct {
	Pos      core.Pos
	Old, New string // none for a byte at this place where bytes are wanted now
}

// Formers finds these calls in a package. It reads the package as Load does and takes each as
// if it had the new name, so it finds all of them up to the first mistake of another kind.
func Formers(root *Package, lib Library) (out []Former) {
	tell := func(f Former) {
		if _, own := root.Files[f.Pos.File]; own && !slices.Contains(out, f) { // the code for any type is read for each that it is used with
			out = append(out, f)
		}
	}
	for proofs := map[string]bool{}; ; {
		_, trying, diag := load(root, lib, proofs, tell)
		if diag == nil || trying == "" {
			return out
		}
		proofs[trying] = true
	}
}

// Rename puts the new names into the file that has these calls.
func Rename(src string, calls []Former) string {
	lines := strings.SplitAfter(src, "\n")
	calls = slices.SortedFunc(slices.Values(calls), func(a, b Former) int {
		return cmp.Or(a.Pos.Line-b.Pos.Line, a.Pos.Col-b.Pos.Col)
	})
	for _, f := range slices.Backward(calls) { // so that the places before it stay
		line := lines[f.Pos.Line-1]
		if f.New == "" {
			lines[f.Pos.Line-1] = line[:f.Pos.Col-1] + asBytes(line[f.Pos.Col-1:])
			continue
		}
		old := regexp.MustCompile(`\.\s*` + f.Old + `\b`).FindStringIndex(line[f.Pos.Col-1:])
		if old != nil {
			end := f.Pos.Col - 1 + old[1]
			lines[f.Pos.Line-1] = line[:end-len(f.Old)] + f.New + line[end:]
		}
	}
	return strings.Join(lines, "")
}

// asBytes writes the byte that a line begins with as bytes: ',' as "," and c as [c].
func asBytes(line string) string {
	if m := quotedByte.FindStringSubmatch(line); m != nil {
		sign := map[string]string{`"`: `\"`, `\'`: `'`}[m[1]]
		if sign == "" {
			sign = m[1]
		}
		return `"` + sign + `"` + line[len(m[0]):]
	}
	if n := len(plainWord.FindString(line)); n > 0 {
		return "[" + line[:n] + "]" + line[n:]
	}
	return line
}

var (
	quotedByte = regexp.MustCompile(`^'(\\x[0-9a-fA-F]{2}|\\.|[^'\\])'`)
	plainWord  = regexp.MustCompile(`^\w+`)
)

// HasFormer says that a file may have such a call, going by the names alone.
func HasFormer(src string) bool {
	old := map[string]bool{gets: true, "split": true, "splitAfter": true}
	for _, r := range std.Renames() {
		if _, name, _ := strings.Cut(r.Old, "."); r.Is() == "member" {
			old[name] = true
		}
	}
	return slices.ContainsFunc(called.FindAllStringSubmatch(src, -1), func(m []string) bool { return old[m[1]] })
}

var called = regexp.MustCompile(`\.\s*(\w+)[\[(]`)

// The get of a Map gives an Option since version 0.4.0. What it was before, with what to give
// for a key that is not there, is getOr now.
const (
	gets     = "get"
	getsElse = "getOr"
)

// renews gives the call of a method on a value of the type t its new name if it has the one of
// before, where somebody looks for these. Otherwise it refuses only what would mean something
// else now. All other names of before are gone, and whoever looks for the method says so.
func (c *checker) renews(e *core.Expr, t *core.Type) {
	if formerGet(e) && c.isAnyMap(t) {
		c.renamedCall(e, gets, getsElse)
		e.Name = getsElse
		return
	}
	if c.tell == nil || t.Kind != core.Named || c.entry(t) == nil || c.methodOf(c.entry(t), e.Name) != nil {
		return
	}
	if _, r, ok := c.renameOf(t, e.Name); ok && r.Is() == "member" && !strings.ContainsAny(r.New, "( :") {
		_, now, _ := strings.Cut(r.New, ".")
		c.renamedCall(e, e.Name, now)
		e.Name = now
	}
}

// renewsFull does it for sorted.get(m, key, missing), which promises and proofs can call.
func (c *checker) renewsFull(e *core.Expr, full string) string {
	m := c.mods[sortedPath]
	if m == nil || !formerGet(e) || m.full(gets) != full {
		return full
	}
	c.renamedCall(e, gets, getsElse)
	return m.full(getsElse)
}

func formerGet(e *core.Expr) bool {
	return e.Name[strings.LastIndexByte(e.Name, '.')+1:] == gets && len(e.Args)+len(e.Arms) == 3
}

func (c *checker) renamedCall(e *core.Expr, old, now string) {
	if c.tell == nil {
		core.Fail(e.Pos, "unknown-name", "get of a Map takes the key alone and gives an Option now: write getOr(key, missing) for get(key, missing); saru fmt changes it by itself")
	}
	c.tell(Former{Pos: core.Pos{File: e.Pos.File, Line: e.Pos.Line, Col: e.Pos.Col}, Old: old, New: now})
}

// isAnyMap says that a value of the type t is a Map, or what promises see as one.
func (c *checker) isAnyMap(t *core.Type) bool {
	if name := c.goesOverAll(t); name != "" {
		return name == mapType || name == sortedType
	}
	_, args := c.entriesOfAny(c.stands(t))
	return args != nil
}

// takesBytes finds b.split(','). What bytes are split by is bytes since version 0.4.0, as it is
// a string for a string, and was one byte before.
func (c *checker) takesBytes(e *core.Expr, t *core.Type) {
	if e.Name != "split" && e.Name != "splitAfter" || len(e.Args) != 2 || !isBytes(t) && t.Name != bytesWord {
		return
	}
	by := e.Args[1]
	form := `(",") for b.` + e.Name + `(',')`
	if by.Kind != core.Num {
		if by.Kind != core.Var && by.Kind != core.Index && by.Kind != core.Field {
			return
		}
		if one, bad := c.attempt(duplicate(by), c.fnc != nil); bad != nil || !one.IsInt() {
			return
		}
		form = `([c]) for b.` + e.Name + `(c)`
	}
	if c.tell == nil || by.Kind != core.Num && by.Kind != core.Var {
		core.Fail(by.Pos, "type", "%s takes bytes and not one byte: write b.%s%s", e.Name, e.Name, form)
	}
	c.tell(Former{Pos: core.Pos{File: by.Pos.File, Line: by.Pos.Line, Col: by.Pos.Col}})
	e.Args[1] = node(core.ListOf, by.Pos, by)
}
