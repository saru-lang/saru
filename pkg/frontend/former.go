package frontend

import (
	"cmp"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

// Former is a method, a field or a case by the name that it had before, where only the type of
// a value tells that this is meant.
type Former struct {
	Pos      core.Pos
	Old, New string // none for a byte at this place where bytes are wanted now
	Case     bool   // whether nothing stands ahead of the name
}

// Formers finds these in a package. It reads the package as Load does and takes each as if it
// had the new name. What has another mistake is left out, a statement or a declaration, and the
// rest is read all the same.
// left has these mistakes, which a person has to repair.
func Formers(root *Package, lib Library) (found []Former, left []*core.Diagnostic) {
	s := &search{files: root.Files}
	if _, _, bad := load(root, lib, nil, s, nil); bad != nil {
		s.left = append(s.left, bad)
	}
	return s.found, s.left
}

// search looks for names of before in the files of a package.
type search struct {
	files map[string]string
	found []Former
	left  []*core.Diagnostic // the mistakes that it passed by
	// all says that these are what it is for, so that a name of before is one of them.
	all  bool
	lost []lost
	// read is how many functions were read.
	read int
	// unused has the mistakes of each function that nothing uses, which is read as code, or
	// for promises if it is among asPromise.
	unused    map[string][]*core.Diagnostic
	asPromise map[string][]*core.Diagnostic
	// blocks counts the blocks that were read.
	blocks int
}

func (s *search) finds(f Former) {
	if _, own := s.files[f.Pos.File]; own && !slices.Contains(s.found, f) { // the code for any type is read for each that it is used with
		s.found = append(s.found, f)
	}
}

func (s *search) passes(d *core.Diagnostic) { s.left = append(s.left, d) }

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
		ahead := `\.\s*`
		if f.Case {
			ahead = `\b`
		}
		old := regexp.MustCompile(ahead + f.Old + `\b`).FindStringIndex(line[f.Pos.Col-1:])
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

// HasFormer says that a file may have one, going by the names alone.
func HasFormer(src string) bool {
	old := map[string]bool{gets: true, "split": true, "splitAfter": true}
	for _, r := range std.Renames() {
		switch _, name, _ := strings.Cut(r.Old, "."); r.Is() {
		case "member":
			old[name] = true
		case "type":
			old[r.Old] = true
		}
	}
	return slices.ContainsFunc(plainWords.FindAllString(src, -1), func(word string) bool { return old[word] })
}

var plainWords = regexp.MustCompile(`\w+`)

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
	if !c.renewing() || t.Kind != core.Named || c.entry(t) == nil || c.methodOf(c.entry(t), e.Name) != nil {
		return
	}
	if _, r, ok := c.renameOf(t, e.Name); ok && r.Is() == "member" && !strings.ContainsAny(r.New, "( :") {
		_, now, _ := strings.Cut(r.New, ".")
		c.renamedCall(e, e.Name, now)
		e.Name = now
	}
}

// renewsField does it for a field of a value of the type t.
func (c *checker) renewsField(e *core.Expr, t *core.Type, fields []core.Param) {
	has := func(name string) bool {
		return slices.ContainsFunc(fields, func(f core.Param) bool { return f.Name == name })
	}
	if !c.renewing() || has(e.Name) {
		return
	}
	if _, r, ok := c.renameOf(t, e.Name); ok && r.Is() == "member" {
		if _, now, _ := strings.Cut(r.New, "."); has(now) {
			c.renamedCall(e, e.Name, now)
			e.Name = now
		}
	}
}

// renewsCase does it for a case of the type t, which stands behind a place, and gives its name.
func (c *checker) renewsCase(pos core.Pos, t *core.Type, name string) string {
	e := c.entry(t)
	if !c.renewing() || e == nil || e.logic == nil || strings.Contains(name, ".") {
		return name
	}
	has := func(name string) bool {
		return slices.ContainsFunc(e.logic.Logic, func(v core.Variant) bool { return v.Name == name })
	}
	r, ok := e.logic.mod.renameOf(name)
	if !ok || r.Is() != "type" || has(name) || !has(r.New) {
		return name
	}
	c.search.finds(Former{Pos: core.Pos{File: pos.File, Line: pos.Line, Col: pos.Col}, Old: name, New: r.New, Case: true})
	return r.New
}

// renewing says that names of before are taken for the new ones.
func (c *checker) renewing() bool { return c.search != nil && !c.search.all }

// tried does a part of the work. Where somebody looks for names of before, a mistake in it ends
// this part alone, and what comes after it is done as if the part was not there. fine says
// that there was none.
func (c *checker) tried(run func()) (fine bool) {
	if c.search == nil {
		run()
		return true
	}
	at, scope, declared, hoisted, done, proof, loops := c.at, c.scope, c.declared, c.hoisted, c.done, c.proof, c.loops
	defer func() {
		r := recover()
		if r == nil {
			return
		}
		if d, ok := r.(*core.Diagnostic); ok {
			c.search.left = append(c.search.left, d)
		} else if len(c.search.left) == 0 {
			panic(r) // and not what a part that is missing led to
		}
		c.at, c.scope, c.declared, c.hoisted, c.done, c.proof, c.loops = at, scope, declared, hoisted, done, proof, loops
	}()
	run()
	return true
}

// triedAll looks at what nothing in the package uses: as code, and if that has a mistake as
// something for promises.
func (c *checker) triedAll(first *module) {
	c.tried(func() { c.unusedConstants(first) })
	c.work()
	for _, d := range first.defs {
		if !d.lazy {
			continue
		}
		c.at = context{mod: first}
		before := slices.Clip(c.search.left)
		if f := c.fns[first.full(d.Name)]; f != nil {
			c.tried(func() { c.fn(f, c.anyTypes(d.params, c.at)) })
			c.work()
			if len(c.search.left) == len(before) {
				continue
			}
		}
		asCode := c.search.left
		c.search.left = before
		c.tried(func() { c.def(d, c.anyTypes(d.params, c.at)) })
		if c.work(); len(c.search.left) > len(before) && len(asCode) > len(before) {
			c.search.left = asCode
		}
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
	if !c.renewing() {
		core.Fail(e.Pos, "unknown-name", "get of a Map takes the key alone and gives an Option now: write getOr(key, missing) for get(key, missing); saru fmt changes it by itself")
	}
	c.search.finds(Former{Pos: core.Pos{File: e.Pos.File, Line: e.Pos.Line, Col: e.Pos.Col}, Old: old, New: now})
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
	if !c.renewing() || by.Kind != core.Num && by.Kind != core.Var {
		core.Fail(by.Pos, "type", "%s takes bytes and not one byte: write b.%s%s", e.Name, e.Name, form)
	}
	c.search.finds(Former{Pos: core.Pos{File: by.Pos.File, Line: by.Pos.Line, Col: by.Pos.Col}})
	e.Args[1] = node(core.ListOf, by.Pos, by)
}
