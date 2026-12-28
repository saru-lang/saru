// Package advice finds the lines that make a check pass which has failed. It writes down
// what is likely and has it checked, so nothing that it proposes rests on how it was found.
package advice

import (
	"cmp"
	"fmt"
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
	// look at the function at a place, and is nil where all count. Only if it is whole are
	// the others loaded too, without which nobody knows whether the package has no mistake.
	// With lenient, a name that nothing reads does not keep it from looking at the proofs.
	Try func(files map[string]string, among func(core.Pos) bool, whole, lenient bool) Answer
	// Source gives the text of a file that the package uses, or "".
	Source func(file string) string
	// Few is how many steps a try takes at least, Whole one that loads everything, and All
	// one that states what is to prove of everything as well.
	Few, Whole, All int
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

// place is text ahead of a line, which counts from 0.
type place struct {
	file string
	line int
	text string
	// instead says that the line goes.
	instead bool
}

// idea is what may help. All of its places belong together.
type idea struct {
	places []place
	// steps says that it is a part of the steps for a function that only help together.
	steps bool
	// of names what only one idea at a time is for, such as how a loop ends, or is "".
	of string
	// home is the declaration that it may repair.
	home unit
}

// key is the same for ideas that say the same.
func (x idea) key() string { return fmt.Sprint(x.places, x.of, x.home) }

func (x idea) in(ideas []idea) bool {
	return slices.ContainsFunc(ideas, func(y idea) bool { return x.key() == y.key() })
}

// says gives the only line of an idea that has no others.
func (x idea) says() string {
	if len(x.places) != 1 {
		return ""
	}
	return strings.TrimSpace(x.places[0].text)
}

type adviser struct {
	files map[string]string
	check Checker
	left  int             // of the budget
	last  int             // what the last try took
	bad   map[string]bool // by the key of an idea
	// touched has the declarations that something is wrong with, or that an idea may change.
	touched map[unit]bool
	looked  map[string]int   // how often steps were looked for, by the claim
	names   map[value]string // that ideas give to what variables hold
	laws    bool             // whether those of interfaces are looked at, which is for few
	// lacks has what the spec of a declaration has to require, by where that fails.
	lacks map[unit]*core.Edit
	known bool // whether what is wrong with all others was ever looked for
}

// Propose gives what is wrong the lines that repair it, as far as some were found, and says
// whether the package passes with them. Only lines that it needs are among them.
func Propose(files map[string]string, wrong []*core.Diagnostic, check Checker) (enough bool) {
	a := &adviser{files: files, check: check, left: budget, bad: map[string]bool{}, touched: map[unit]bool{}, names: map[value]string{}, looked: map[string]int{}, lacks: map[unit]*core.Edit{}}
	for _, d := range wrong {
		if d.Require != nil {
			a.lacks[a.unit(d.Pos.File, d.Pos.Line-1)] = d.Require
		}
	}
	var kept []idea
	sure := 0 // how many of them the whole package was loaded with
	left := a.placed(wrong, nil)
	for _, t := range left {
		a.touched[a.unit(t.file, t.line)] = true
		a.known = a.known || t.Code == "unproved" || t.Code == "too-much"
	}
	search := func() bool {
		for len(left) > 0 {
			more, now := a.step(kept, left)
			if len(more) > 0 {
				kept, left = append(kept, more...), now
				continue
			}
			if len(kept) == sure {
				break
			}
			if kept, left = a.sure(a.fewer(kept, left), left); len(kept) == 0 {
				return false
			}
			sure = len(kept)
		}
		if len(kept) > sure {
			if kept, left = a.sure(a.fewer(kept, left), left); len(kept) == 0 {
				return false
			}
		}
		return true
	}
	first := left
	if !search() {
		left, sure = first, 0
	}
	// Whoever has no value of an interface that a law could speak of is done here.
	if slices.ContainsFunc(left, a.lawful) {
		a.laws, a.bad = true, map[string]bool{}
		if slices.ContainsFunc(left, func(t trouble) bool { return t.Code == "unread" }) && a.left >= check.All {
			// Nobody has looked at the proofs, as a name is not read.
			if now, read := a.checked(kept, nil, true); read {
				left, a.known = now, true
			}
		}
		search()
	}
	if len(kept) == 0 {
		return false
	}
	var together []unit // the declarations that steps are for, with what these rest on
	for _, x := range kept {
		d := wrong[0]
		for _, o := range wrong {
			if x.home == a.unit(o.Pos.File, o.Pos.Line-1) {
				d = o
				break
			}
		}
		n := 0
		if slices.ContainsFunc(kept, func(y idea) bool { return y.steps && y.home == x.home }) {
			if n = slices.Index(together, x.home) + 1; n == 0 {
				together = append(together, x.home)
				n = len(together)
			}
		}
		for _, p := range sorted(kept) {
			if p.of.key() != x.key() {
				continue
			}
			d.Edits = append(d.Edits, core.Edit{File: p.file, Line: p.line + 1, Text: p.text, Instead: p.instead, Together: n})
		}
	}
	many := map[int]int{}
	for _, d := range wrong {
		for _, e := range d.Edits {
			many[e.Together]++
		}
	}
	for _, d := range wrong {
		for i, e := range d.Edits {
			if many[e.Together] == 1 {
				d.Edits[i].Together = 0
			}
		}
	}
	return len(left) == 0 && a.known
}

// trouble is something wrong at a line of the files as they were at first, which counts
// from 0, or in a line that an idea has added.
type trouble struct {
	*core.Diagnostic
	file string
	line int
	by   *idea
	asks *idea // the one that asks for what a call does not show
	// calls has the lines of the calls ahead of it, or -1 for one in a line that was added.
	calls []int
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

// part is one place of an idea.
type part struct {
	place
	of *idea
}

// sorted puts the places of ideas in the order in which they stand.
func sorted(ideas []idea) (out []part) {
	for i := range ideas {
		for _, p := range ideas[i].places {
			out = append(out, part{p, &ideas[i]})
		}
	}
	slices.SortStableFunc(out, func(a, b part) int { return cmp.Or(strings.Compare(a.file, b.file), a.line-b.line) })
	// Steps at one place stand in one block, each once.
	const proof = "proof:"
	merged := out[:0]
	for _, p := range out {
		if n := len(merged) - 1; n >= 0 && p.of.steps && merged[n].of.steps && p.file == merged[n].file && p.line == merged[n].line {
			had, more := strings.Split(merged[n].text, "\n"), strings.Split(p.text, "\n")
			if strings.TrimSpace(more[0]) != proof || had[0] == more[0] {
				for _, line := range more {
					if !slices.Contains(had, line) {
						had = append(had, line)
					}
				}
				merged[n].text = strings.Join(had, "\n")
				continue
			}
		}
		merged = append(merged, p)
	}
	return merged
}

func (a *adviser) with(ideas []idea) map[string]string {
	out := maps.Clone(a.files)
	for file := range out {
		var lines []string
		old := strings.Split(out[file], "\n")
		at := 0
		for _, x := range sorted(ideas) {
			if x.file != file || x.instead && x.line < at { // another one has replaced the line
				continue
			}
			to := max(at, min(x.line, len(old)))
			lines = append(append(lines, old[at:to]...), strings.Split(x.text, "\n")...)
			if at = to; x.instead {
				at++
			}
		}
		out[file] = strings.Join(append(lines, old[at:]...), "\n")
	}
	return out
}

// touch notes what an idea may change.
func (a *adviser) touch(x idea) {
	if a.touched[x.home] = true; !strings.HasPrefix(x.says(), "require ") {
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
				t.line, t.by = x.line, x.of
				break
			} else if t.line -= n; x.instead {
				t.line++
			}
		}
		if m := asked.FindStringSubmatch(d.Message); m != nil && len(ideas) > 0 {
			line, _ := strconv.Atoi(m[2])
			t.asks = a.placed([]*core.Diagnostic{{Pos: core.Pos{File: m[1], Line: line}}}, ideas)[0].by
		}
		for _, at := range d.Calls {
			c := a.placed([]*core.Diagnostic{{Pos: at}}, ideas)[0]
			if c.by != nil {
				c.line = -1
			}
			t.calls = append(t.calls, c.line)
		}
		out = append(out, t)
	}
	return out
}

// pays says whether the budget is enough for some tries like the last one, and to load the
// whole package after them.
func (a *adviser) pays(tries int) bool {
	return a.left >= tries*max(a.check.Few, a.last)+a.check.Whole
}

// try checks what some ideas can change, with nothing else but what that needs.
func (a *adviser) try(ideas []idea) (now []trouble, read bool) {
	for _, x := range ideas {
		a.touch(x)
	}
	return a.checked(ideas, a.among(ideas), false)
}

// among says of a place whether what is there may change with the ideas.
func (a *adviser) among(ideas []idea) func(core.Pos) bool {
	return func(at core.Pos) bool {
		t := a.placed([]*core.Diagnostic{{Pos: at}}, ideas)[0]
		return a.files[t.file] != "" && (t.by != nil || a.touched[a.unit(t.file, t.line)])
	}
}

// sure gives those ideas that hold in the package as a whole, or none, and what is wrong
// with them. before is what was wrong with a part of it. What is wrong with others is looked
// for as well if nobody has done that and there is enough left for it.
func (a *adviser) sure(ideas []idea, before []trouble) (kept []idea, now []trouble) {
	open := map[unit]bool{}
	for _, t := range before {
		open[a.unit(t.file, t.line)] = true
	}
	for len(ideas) > 0 && a.left >= a.check.Whole {
		among := a.among(ideas)
		if !a.known && a.left >= a.check.All {
			among = nil
		}
		now, read := a.checked(ideas, among, true)
		if !read {
			return nil, nil
		}
		a.known = a.known || among == nil
		wrong := func(x idea) bool {
			return slices.ContainsFunc(now, func(t trouble) bool {
				if t.by != nil {
					return t.by.key() == x.key()
				}
				u := a.unit(t.file, t.line)
				return x.home == u && (!open[u] || x.of != "" && t.ofEnds())
			})
		}
		if !slices.ContainsFunc(ideas, wrong) {
			return ideas, now
		}
		for _, x := range ideas {
			a.bad[x.key()] = a.bad[x.key()] || wrong(x)
		}
		ideas = slices.DeleteFunc(slices.Clone(ideas), wrong)
	}
	return nil, nil
}

func (a *adviser) checked(ideas []idea, among func(core.Pos) bool, whole bool) (now []trouble, read bool) {
	said := a.check.Try(a.with(ideas), among, whole, a.laws)
	now = a.placed(said.Wrong, ideas)
	took := said.Steps
	busy := map[unit]bool{}
	for _, t := range now {
		u := a.unit(t.file, t.line)
		busy[u], a.touched[u] = true, true
	}
	for _, x := range ideas {
		busy[x.home] = true
	}
	for _, c := range said.Spent {
		if t := a.placed([]*core.Diagnostic{{Pos: core.Pos{File: c.File, Line: c.Line}}}, ideas)[0]; a.files[t.file] != "" && busy[a.unit(t.file, t.line)] {
			took += c.Steps
		} else if !whole { // in the whole package, what the others took was known before
			took += c.Steps / 2 // beside the ones that something is wrong with
		}
	}
	if a.left -= took; !whole {
		a.last = took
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
			held = slices.DeleteFunc(ideas, func(x idea) bool { return a.bad[x.key()] })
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
			if a.bad[x.key()] = x.of != "" && !lacks[x.home]; a.bad[x.key()] {
				fewer = true
			} else {
				held = append(held, x)
			}
		}
	}
	// What a loop lacks may show only when it is known to end.
	ends := slices.DeleteFunc(held, func(x idea) bool { return x.of == "" || a.bad[x.key()] || !lacks[x.home] })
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
		ideas := a.ideas(t)
		if a.laws {
			a.looked[t.claim()]++
		}
		for _, x := range ideas {
			x.home = u
			if t.by != nil && !x.steps || t.Weak != "" || a.bad[x.key()] || x.in(out) || x.in(kept) || x.of != "" && taken[x.of] || many[u] >= most {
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
	drop := func(x idea) { a.bad[x.key()], some = true, true }
	for _, t := range now {
		u := a.unit(t.file, t.line)
		if t.by != nil && slices.ContainsFunc(a.steps(t), func(x idea) bool { x.home = u; return !a.bad[x.key()] && !x.in(ideas) }) {
			continue // nobody has tried yet what shows it
		}
		for _, x := range ideas {
			if t.by != nil && t.by.key() == x.key() || t.by == nil && t.asks != nil && t.asks.key() == x.key() || x.of != "" && t.ofEnds() && u == x.home {
				drop(x)
			}
		}
		if some || troubled[u] {
			continue
		}
		// What a function asks for has to be there where it is called.
		for _, x := range ideas {
			if strings.HasPrefix(x.says(), "require ") {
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

// fewer leaves out what is not needed, many at a time first, since most are not.
func (a *adviser) fewer(kept []idea, left []trouble) []idea {
	for n := (len(kept) + 1) / 2; n > 0 && len(kept) > 1; n /= 2 {
		for to := len(kept); to > 0 && len(kept) > 1 && a.pays(1); to -= n {
			from := max(0, to-n)
			without := slices.Delete(slices.Clone(kept), from, to)
			if len(without) == 0 {
				continue
			}
			if now, read := a.try(without); read && len(now) <= len(left) {
				kept = without
			}
		}
	}
	return kept
}
