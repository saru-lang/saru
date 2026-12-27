// Package advice finds the lines that make a check pass which has failed. It writes down
// what is likely and has it checked, so nothing that it proposes rests on how it was found.
package advice

import (
	"cmp"
	"maps"
	"path"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

const (
	// budget is how many steps all tries may take together. A step takes about a millionth of
	// a second, and nobody waits longer than about a second for a proposal.
	budget     = 1100000
	mostAtOnce = 14 // how many lines are tried together for one declaration
	likeliest  = 4  // how many if it is the only try, since one that is wrong spoils all
)

// Checker checks packages that are like one that has failed.
type Checker struct {
	// Try says what is wrong with a package that has these files. among says whether to
	// look at the function at a place, and is nil where all count.
	Try func(files map[string]string, among func(core.Pos) bool) Answer
	// All and Few are how many steps a try takes at least, for all functions and for a few.
	All, Few int
}

// Answer is what a check says, and how much work it was.
type Answer struct {
	Wrong []*core.Diagnostic
	Read  bool // whether it got as far as proofs
	Steps int  // for the package as a whole
	Spent []Spent
}

// Spent is what the proofs of a function took.
type Spent struct {
	File  string
	Line  int
	Steps int
}

// idea is text that may help, ahead of a line that counts from 0.
type idea struct {
	file string
	line int
	text string
	// instead says that the line goes.
	instead bool
	// of names what only one idea at a time is for, such as how a loop ends, or is "".
	of string
	// home is the declaration that it may repair.
	home unit
}

type adviser struct {
	files map[string]string
	check Checker
	left  int // of the budget
	last  int // what the last try took for proofs
	bad   map[idea]bool
	// touched has the declarations that something is wrong with, or that an idea may change.
	touched map[unit]bool
	known   bool // whether the package was ever read as far as proofs
}

// Propose gives what is wrong the lines that repair it, as far as some were found, and says
// whether the package passes with them. Only lines that it needs are among them.
func Propose(files map[string]string, wrong []*core.Diagnostic, check Checker) (enough bool) {
	a := &adviser{files: files, check: check, left: budget, bad: map[idea]bool{}, touched: map[unit]bool{}}
	var kept []idea
	left := a.placed(wrong, nil)
	for _, t := range left {
		a.touched[a.unit(t.file, t.line)] = true
		a.known = a.known || t.Code == "unproved" || t.Code == "too-much"
	}
	for len(left) > 0 && a.pays(1) {
		more, now := a.step(kept, left)
		if len(more) == 0 {
			break
		}
		kept, left = append(kept, more...), now
	}
	if len(kept) == 0 {
		return false
	}
	kept = a.fewer(kept, left)
	for _, x := range kept {
		d := wrong[0]
		for _, o := range wrong {
			if x.home == a.unit(o.Pos.File, o.Pos.Line-1) {
				d = o
				break
			}
		}
		d.Edits = append(d.Edits, core.Edit{File: x.file, Line: x.line + 1, Text: x.text, Instead: x.instead})
	}
	return len(left) == 0
}

// trouble is something wrong at a line of the files as they were at first, which counts
// from 0, or in a line that an idea has added.
type trouble struct {
	*core.Diagnostic
	file string
	line int
	by   *idea
	asks *idea // the one that asks for what a call does not show
}

// asked finds the line of a require in what check says of a call.
var asked = regexp.MustCompile(`precondition of .*\((\S+):(\d+):\d+\)`)

// unit names the declaration that a line is in.
type unit struct {
	file string
	line int
}

func (a *adviser) source(file string) *source {
	return &source{file, strings.Split(a.files[file], "\n")}
}

func (a *adviser) unit(file string, line int) unit {
	if in := a.source(file).around(line); len(in) > 0 {
		return unit{file, in[0].from}
	}
	return unit{file, line}
}

// sorted puts ideas in the order in which their lines stand.
func sorted(ideas []idea) []idea {
	out := slices.Clone(ideas)
	slices.SortStableFunc(out, func(a, b idea) int { return cmp.Or(strings.Compare(a.file, b.file), a.line-b.line) })
	return out
}

func (a *adviser) with(ideas []idea) map[string]string {
	out := maps.Clone(a.files)
	for file := range out {
		var lines []string
		old := strings.Split(out[file], "\n")
		at := 0
		for _, x := range sorted(ideas) {
			if x.file == file {
				lines = append(append(lines, old[at:min(x.line, len(old))]...), strings.Split(x.text, "\n")...)
				if at = min(x.line, len(old)); x.instead {
					at++
				}
			}
		}
		out[file] = strings.Join(append(lines, old[at:]...), "\n")
	}
	return out
}

// touch notes what an idea may change.
func (a *adviser) touch(x idea) {
	if a.touched[x.home] = true; !strings.HasPrefix(strings.TrimSpace(x.text), "require ") {
		return
	}
	g, _ := signed(a.source(x.home.file).piece(x.home.line).head)
	for file := range a.files {
		s := a.source(file)
		if path.Ext(file) != ".sa" {
			continue
		}
		for _, p := range s.tops() {
			if strings.Contains(strings.Join(s.lines[p.body:p.to], "\n"), g.name+"(") {
				a.touched[unit{file, p.from}] = true
			}
		}
	}
}

// placed says where in the files as they were at first something is wrong, now that ideas
// have added lines.
func (a *adviser) placed(ds []*core.Diagnostic, ideas []idea) (out []trouble) {
	for _, d := range ds {
		t := trouble{Diagnostic: d, file: d.Pos.File, line: d.Pos.Line - 1}
		for _, x := range sorted(ideas) {
			if x.file != t.file || x.line > t.line {
				continue
			}
			if n := strings.Count(x.text, "\n") + 1; t.line < x.line+n {
				t.line, t.by = x.line, &x
				break
			} else if t.line -= n; x.instead {
				t.line++
			}
		}
		if m := asked.FindStringSubmatch(d.Message); m != nil && len(ideas) > 0 {
			line, _ := strconv.Atoi(m[2])
			t.asks = a.placed([]*core.Diagnostic{{Pos: core.Pos{File: m[1], Line: line}}}, ideas)[0].by
		}
		out = append(out, t)
	}
	return out
}

// pays says whether the budget is enough for some tries like the last one.
func (a *adviser) pays(tries int) bool {
	each := a.check.Few + a.last
	if !a.known {
		each = a.check.All
	}
	return a.left >= tries*each
}

// try checks the package with some ideas. Declarations that these cannot change are left out
// once it is known what is wrong with them.
func (a *adviser) try(ideas []idea) (now []trouble, read bool) {
	among := func(at core.Pos) bool {
		t := a.placed([]*core.Diagnostic{{Pos: at}}, ideas)[0]
		return a.files[t.file] != "" && a.touched[a.unit(t.file, t.line)]
	}
	for _, x := range ideas {
		a.touch(x)
	}
	if !a.known {
		among = nil
	}
	said := a.check.Try(a.with(ideas), among)
	now = a.placed(said.Wrong, ideas)
	a.left -= said.Steps
	a.known = a.known || said.Read
	busy := map[unit]bool{}
	for _, t := range now {
		u := a.unit(t.file, t.line)
		busy[u], a.touched[u] = true, true
	}
	for _, x := range ideas {
		busy[x.home] = true
	}
	a.last = 0
	for _, c := range said.Spent { // what the others took was known before
		if t := a.placed([]*core.Diagnostic{{Pos: core.Pos{File: c.File, Line: c.Line}}}, ideas)[0]; a.files[t.file] != "" && busy[a.unit(t.file, t.line)] {
			a.left -= c.Steps
			a.last += c.Steps
		}
	}
	return now, said.Read
}

// step looks for ideas that repair at least one declaration.
func (a *adviser) step(kept []idea, left []trouble) (more []idea, now []trouble) {
	troubled, lacks := map[unit]bool{}, map[unit]bool{} // of all, and of those that have no end
	for _, t := range left {
		troubled[a.unit(t.file, t.line)] = true
		lacks[a.unit(t.file, t.line)] = lacks[a.unit(t.file, t.line)] || t.ofEnds()
	}
	var held []idea // that are not wrong and not enough
	fewer := false  // than were tried last
	for now = left; a.pays(1); {
		found := a.next(append(slices.Clone(kept), held...), now)
		ideas := append(held, found...)
		if len(ideas) == 0 || len(found) == 0 && !fewer {
			break
		}
		var read bool
		now, read = a.try(append(slices.Clone(kept), ideas...))
		if fewer = a.drop(ideas, now, troubled, read); fewer {
			held = slices.DeleteFunc(ideas, func(x idea) bool { return a.bad[x] })
			now = append(slices.Clone(left), now...)
			continue
		}
		if !read { // what is wrong now shows only since the rest was repaired
			held = ideas
			continue
		}
		still := map[unit]bool{}
		for _, t := range now {
			still[a.unit(t.file, t.line)] = true
		}
		good := slices.DeleteFunc(slices.Clone(ideas), func(x idea) bool { return still[x.home] })
		if len(good) > 0 {
			if len(good) < len(ideas) {
				if !a.pays(1) {
					return nil, left
				}
				now, _ = a.try(append(slices.Clone(kept), good...))
			}
			return good, now
		}
		held, fewer = nil, false
		for _, x := range ideas { // where another end of an induction may do better
			if a.bad[x] = x.of != "" && !lacks[x.home]; a.bad[x] {
				fewer = true
			} else {
				held = append(held, x)
			}
		}
	}
	// What a loop lacks may show only when it is known to end.
	ends := slices.DeleteFunc(held, func(x idea) bool { return x.of == "" || a.bad[x] || !lacks[x.home] })
	if len(ends) > 0 && a.pays(1) {
		if now, read := a.try(append(slices.Clone(kept), ends...)); read {
			return ends, now
		}
	}
	return nil, left
}

// next gives the ideas to try together.
func (a *adviser) next(kept []idea, left []trouble) (out []idea) {
	most := mostAtOnce
	if !a.pays(2) {
		most = likeliest
	}
	many, taken := map[unit]int{}, map[string]bool{}
	for _, x := range kept {
		taken[x.of] = true
	}
	for _, t := range left {
		u := a.unit(t.file, t.line)
		for _, x := range a.ideas(t) {
			x.home = u
			if t.by != nil || t.Weak != "" || a.bad[x] || slices.Contains(out, x) || slices.Contains(kept, x) || x.of != "" && taken[x.of] || many[u] >= most {
				continue
			}
			if many[u]++; x.of != "" {
				taken[x.of] = true
			}
			out = append(out, x)
		}
	}
	return out
}

// drop gives up the ideas that are wrong themselves, and says whether there were any.
func (a *adviser) drop(ideas []idea, now []trouble, troubled map[unit]bool, read bool) (some bool) {
	drop := func(x idea) { a.bad[x], some = true, true }
	for _, t := range now {
		u := a.unit(t.file, t.line)
		for _, x := range ideas {
			if t.by != nil && *t.by == x || t.by == nil && t.asks != nil && *t.asks == x || x.of != "" && t.ofEnds() && u == x.home {
				drop(x)
			}
		}
		if some || troubled[u] {
			continue
		}
		// What a function asks for has to be there where it is called.
		for _, x := range ideas {
			if strings.HasPrefix(strings.TrimSpace(x.text), "require ") {
				drop(x)
			}
		}
	}
	return some
}

// ofEnds says that something is not known to come to an end.
func (t trouble) ofEnds() bool {
	return t.Code == "termination" || strings.HasSuffix(strings.TrimSuffix(t.Message, ", within the limit of steps"), " ends")
}

// fewer leaves out what is not needed.
func (a *adviser) fewer(kept []idea, left []trouble) []idea {
	for i := len(kept) - 1; i >= 0 && len(kept) > 1 && a.pays(1); i-- {
		without := slices.Delete(slices.Clone(kept), i, i+1)
		if now, read := a.try(without); read && len(now) <= len(left) {
			kept = without
		}
	}
	return kept
}
