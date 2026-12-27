package frontend

import (
	"maps"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/std"
)

// Renewed gives a file with the forms of version 0.4.0 in the place of those that
// it took over from: use std.strings is use std::strings, float is f64, and
// Bytes is bytes, and take is move where it speaks of an owner. Map and Set need no module ahead of them, and that of Set is
// std::set. What went into std/builtin is written as std/renamed.txt has it:
// slices.sort(xs) is xs.sort(). A module of the library that has another path now gets it, with
// the names in it that changed: rand.Rand.unknown() is seeded.Generator.random(). Nothing else
// changes, not even a space. A file whose words cannot be read stays as it is. beside has the
// other files of its module, whose use lines count for this one as well.
func Renewed(file, src string, beside ...string) string {
	names := map[string]string{}
	for _, m := range std.AtHome() {
		names[lastOf(m)] = m
	}
	texts := append([]string{src}, beside...)
	return asAsked(renewed(file, src, names, movesIn(texts)), texts)
}

// ofLibrary begins the path of a module of the library in a use line.
const ofLibrary = "std::"

// renewed does it where names has what a file calls the modules of Map and Set, and
// those that are gone.
func renewed(file, src string, names map[string]string, moves map[string]*move) (out string) {
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(*core.Diagnostic); !ok {
				panic(r)
			}
			out = src
		}
	}()
	starts := []int{0}
	for i := range len(src) {
		if src[i] == '\n' {
			starts = append(starts, i+1)
		}
	}
	var b strings.Builder
	done, inUse := 0, false
	toks := lex(file, src)
	tablesUsed(toks, names)
	if names[formerEffects] == "" && speaksOfEffects(toks) {
		names[formerEffects] = core.EffectsName
	}
	uses := pathsOf(toks)
	needless := 0 // the words from here on that go
	offset := func(t token) int { return starts[t.pos.Line-1] + t.pos.Col - 1 }
	past := 0                  // the words before it are written already
	called := map[int]string{} // what some words are called now
	for i, t := range toks {
		if i < past {
			continue
		}
		if t.newline {
			inUse = t.kind == 'n' && t.text == "use"
		}
		text := t.raw
		is := func(n int, word string) bool { return i+n < len(toks) && toks[i+n].text == word && !toks[i+n].newline }
		if t.newline && inUse && (goneUse(toks[i+1:]) || isTwice(toks, i, moves)) {
			b.WriteString(src[done:offset(t)])
			for past = i + 1; toks[past].kind != 'e' && !toks[past].newline; {
				past++
			}
			if done = len(src); t.pos.Line < len(starts) {
				done = starts[t.pos.Line]
			}
			continue
		}
		if t.newline && inUse {
			use := useOf(toks, i)
			m := moves[use.short]
			if m != nil && m.from == use.path && m.from == m.to {
				m = nil // only names of it are others now
			}
			if m != nil && m.split && m.from == use.path && !m.whole {
				if b.WriteString(src[done:offset(t)]); m.goesHere {
					b.WriteString(m.line())
				}
				if m.stays && m.goesHere {
					b.WriteString("\n")
				}
				if done = offset(t); !m.stays {
					for past = i + 1; toks[past].kind != 'e' && !toks[past].newline; past++ {
					}
					last := toks[past-1]
					done = offset(last) + len(last.raw)
					continue
				}
			} else if m != nil && m.from == use.path {
				b.WriteString(src[done:offset(toks[i+1])])
				b.WriteString(m.to)
				if !use.named && m.short != lastOf(m.to) {
					b.WriteString(" as " + m.short)
				}
				if use.named && use.short == lastOf(m.to) {
					use.end += 2 // nobody needs "as" for the name that it has
				}
				last := toks[use.end-1]
				done, past = offset(last)+len(last.raw), use.end
				continue
			}
		}
		if m := moves[t.text]; m != nil && !inUse && t.kind == 'n' && is(1, ".") && (i == 0 || !toks[i-1].is(".")) {
			if now, away := m.goes(toks[i+2].text); away {
				called[i], called[i+2] = m.short, now
			} else {
				if !m.split {
					called[i] = m.short
				}
				m.rename(toks[i+2:], i+2, called)
			}
		}
		module := names[t.text]
		if module == "" && i+2 < len(toks) {
			module = isMethodNow(t.text, toks[i+2].text, moves, uses)
		}
		if strings.HasPrefix(module, ofLibrary) && t.kind == 'n' && is(1, ".") && (i == 0 || toks[i-1].text != ".") {
			short := t.text
			if called[i] != "" {
				short = called[i]
			}
			if out, end := atItsHome(toks, i, module, short, func(from, to int) string {
				if from == to {
					return ""
				}
				last := toks[to-1]
				return renewed(file, src[offset(toks[from]):offset(last)+len(last.raw)], maps.Clone(names), moves)
			}); end > 0 {
				b.WriteString(src[done:offset(t)])
				b.WriteString(out)
				done, past = offset(toks[end-1])+len(toks[end-1].raw), end
				continue
			}
		}
		switch {
		case called[i] != "":
			text = called[i]
		case needless > 0:
			needless--
			text = ""
		case t.kind == 'n' && names[t.text] != "" && is(1, ".") && is(2, names[t.text]) && (i == 0 || toks[i-1].text != "."):
			needless = 1
			text = ""
		case t.kind == 'n' && t.text == formerEffects && names[formerEffects] != "" && (i == 0 || !toks[i-1].is(".")):
			text = core.EffectsName
		case t.kind == 'n' && newWord[t.text] != "":
			text = newWord[t.text]
		case t.kind == 'n' && t.text == formerMove && givesAway(toks, i):
			text = "move"
		case t.kind == 'w':
			text = "f\"" + renewedText(t.pos, t.text, names, moves) + "\""
		case inUse && t.kind == 's' && t.text == "." && !toks[i+1].newline:
			text = "::"
		}
		if text != t.raw {
			at := starts[t.pos.Line-1] + t.pos.Col - 1
			b.WriteString(src[done:at])
			b.WriteString(text)
			done = at + len(t.raw)
		}
	}
	b.WriteString(src[done:])
	return b.String()
}

// move says that a module of the library has another path now, and what a file calls it then.
type move struct {
	from, to, short string
	shadowed        bool // something else in the files has the name of the module as well

	// Of a module that stays, some names can belong to another one now, as those of files did to
	// std::os. Then to is that one, and what the files take from it goes there.
	split    bool
	whole    bool // whether nothing is left of the old one, and the files gave it a name themselves
	goesHere bool // whether the file at hand needs the other one
	stays    bool // whether it needs the old one too

	// The names of before are meant, also those that mean something else now: the use lines are
	// of the form of before, or the module had another path.
	before bool
}

// isMeant says that a name of the module in a file is the one of before. In a file of the new
// form it is if there is no such name now.
func (m *move) isMeant(name string) bool {
	return m.before || !declaredBy(m.to, name)
}

// line gives the use line of the other module.
func (m *move) line() string {
	if m.short != lastOf(m.to) {
		return "use " + m.to + " as " + m.short
	}
	return "use " + m.to
}

// goes says that a name of the module belongs to the other one now.
func (m *move) goes(name string) (string, bool) {
	r, ok := std.Now(m.from, name)
	if in, now, away := r.Elsewhere(); ok && away && m.split && in == m.to {
		return now, true
	}
	return "", false
}

// hasNewNames says that some names of a module are others now, though it has its path.
func hasNewNames(module string) bool {
	return slices.ContainsFunc(std.Renames(), func(r std.Renamed) bool { return r.Module == module })
}

// splitOff gives the module that some names of this one went to, if there is one.
func splitOff(module string) string {
	for _, r := range std.Renames() {
		if in, _, ok := r.Elsewhere(); ok && r.Module == module {
			return in
		}
	}
	return ""
}

// movesIn finds the modules in the use lines of the files of a module that have another path now,
// by the name that they have there. This name stays, as in use std::cli as flag, if something
// else has the new one already or if it means something else in a part of the files. The first
// text is that of the file at hand.
func movesIn(texts []string) map[string]*move {
	moves, alone := map[string]*move{}, map[string]bool{}
	taken := map[string]string{} // the modules by what the files call them
	files, named := make([][]token, len(texts)), map[string]bool{}
	var order []string
	for f, src := range texts {
		files[f] = words(src)
		for toks, i := files[f], 0; i < len(toks); i++ {
			t := toks[i]
			if t.newline && t.kind == 'n' && t.text == "use" {
				u := useOf(toks, i)
				now, ok := std.Now("", u.path)
				if ok = ok && now.New != ""; moves[u.short] == nil {
					if ok {
						moves[u.short] = &move{from: u.path, to: now.New, short: u.short, before: true}
					} else if to := splitOff(u.path); to != "" {
						moves[u.short] = &move{from: u.path, to: to, split: true, before: true}
					} else if hasNewNames(u.path) {
						moves[u.short] = &move{from: u.path, to: u.path, short: u.short, before: true}
					}
					if named[u.short] = u.named; ok && !u.named {
						order = append(order, u.short)
					}
				}
				if m := moves[u.short]; m != nil && m.from == u.path && toks[min(i+2, len(toks)-1)].text == "::" {
					m.before = ok // whoever wrote this line knew the new form
				}
				for taken[u.short] = u.path; i+1 < len(toks) && !toks[i+1].newline; {
					i++
				}
			} else if t.kind == 'n' && (i == 0 || !toks[i-1].is(".")) && (i+1 == len(toks) || !toks[i+1].is(".")) {
				alone[t.text] = true
			}
		}
	}
	for _, short := range order {
		m := moves[short]
		if now := lastOf(m.to); !alone[short] && !alone[now] && (taken[now] == "" || taken[now] == m.to) {
			m.short, taken[now] = now, m.to
		}
	}
	for _, short := range order {
		if m := moves[short]; m.short != short {
			delete(taken, short)
		}
	}
	for _, short := range slices.Sorted(maps.Keys(moves)) {
		m := moves[short]
		if m.shadowed = alone[short]; !m.split {
			continue
		}
		goes, stays := m.usedIn(short, files)
		if m.shadowed {
			delete(moves, short)
			continue
		}
		if !goes {
			m.split, m.to, m.short = false, m.from, short
			continue
		}
		if m.whole = named[short] && !stays; m.whole {
			m.short = short
			continue
		}
		for m.short = lastOf(m.to); alone[m.short] || taken[m.short] != "" && taken[m.short] != m.to; {
			m.short += "2"
		}
		taken[m.short] = m.to
		// What a file without the use line needs, those with it bring.
		here := slices.DeleteFunc(slices.Clone(files[1:]), func(toks []token) bool { return m.isIn(toks) })
		if m.goesHere, m.stays = m.usedIn(short, append(here, files[0])); !m.goesHere && !m.stays {
			m.goesHere, m.stays = goes, stays
		}
	}
	return moves
}

// usedIn says whether files take something from the module that belongs to the other one now,
// and something that still belongs to it.
func (m *move) usedIn(short string, files [][]token) (goes, stays bool) {
	for _, toks := range files {
		for i := range len(toks) - 2 {
			if toks[i].text == short && toks[i].kind == 'n' && toks[i+1].is(".") && (i == 0 || !toks[i-1].is(".")) {
				if _, away := m.goes(toks[i+2].text); away {
					goes = true
				} else {
					stays = true
				}
			}
		}
	}
	return goes, stays
}

// isIn says that a file has the use line of the module.
func (m *move) isIn(toks []token) bool {
	for i, t := range toks {
		if t.newline && t.text == "use" && useOf(toks, i).path == m.from {
			return true
		}
	}
	return false
}

// words gives the words of a file, with those of the values within a text, or none if they
// cannot be read.
func words(src string) (out []token) {
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(*core.Diagnostic); !ok {
				panic(r)
			}
			out = nil
		}
	}()
	for _, t := range lex("", src) {
		if t.kind == 'e' {
			break
		}
		out = append(out, t)
		if t.kind != 'w' {
			continue
		}
		valuesIn(t.pos, t.text, func(from, to int) { out = append(out, words(t.text[from:to])...) })
	}
	return out
}

// rename notes what the names behind that of the module are called now, which begin at the word
// with the number at: a function, a type or a constant, and what a type has.
func (m *move) rename(toks []token, at int, called map[int]string) {
	if m.shadowed || toks[0].kind != 'n' || !m.isMeant(toks[0].text) && !(len(toks) > 2 && toks[1].is(".")) {
		return
	}
	in := m.to
	if m.split {
		in = m.from
	}
	plain := func(name string) bool { return !strings.ContainsAny(name, "( :") }
	if len(toks) > 2 && toks[1].is(".") {
		whole := toks[0].text + "." + toks[2].text
		if r, ok := std.Now(in, whole); ok && plain(r.New) && (m.before || !declaredBy(in, whole)) {
			if of, name, ok := strings.Cut(r.New, "."); ok {
				called[at], called[at+2] = of, name
				return
			}
		}
		if !m.isMeant(toks[0].text) {
			return
		}
	}
	r, ok := std.Now(m.from, toks[0].text)
	if !ok {
		r, ok = std.Now(in, toks[0].text)
	}
	if ok && plain(r.New) && !strings.Contains(r.New, ".") {
		called[at] = r.New
	}
}

// isTwice says that the module of the use line at toks[i] is a part of another one now, which the
// file has a line for as well.
func isTwice(toks []token, i int, moves map[string]*move) bool {
	use := useOf(toks, i)
	m := moves[use.short]
	if m == nil || m.split || m.from == m.to || m.from != use.path || m.short != lastOf(m.to) {
		return false
	}
	for k, t := range toks {
		if t.newline && t.kind == 'n' && t.text == "use" {
			if other := useOf(toks, k); other.path == m.to && !other.named {
				return true
			}
		}
	}
	return false
}

// used is what a use line says: the module, as it is written now, and what the file calls it.
type used struct {
	path, short string
	named       bool // whether the line gives it this name
	end         int  // the first word behind the path
}

// useOf reads the use line that begins at toks[i].
func useOf(toks []token, i int) (u used) {
	for i++; i < len(toks) && !toks[i].newline && toks[i].kind != 'e' && toks[i].text != "as"; i++ {
		u.path += toks[i].text
	}
	u.end, u.path = i, strings.ReplaceAll(strings.ReplaceAll(u.path, "::", "."), ".", "::") // with dots before 0.4.0
	u.short = lastOf(u.path)
	if i+1 < len(toks) && toks[i].text == "as" && !toks[i].newline && !toks[i+1].newline {
		u.named, u.short = true, toks[i+1].text
	}
	return u
}

func lastOf(path string) string { return path[strings.LastIndexByte(path, ':')+1:] }

// formerEffects is what the list of effects was called before 0.4.0.
const formerEffects = "acts"

// formerMove is the word for move before 0.4.0. It can be a name now.
const formerMove = "take"

// givesAway says that the word at toks[i] stands where move does: before a parameter, or
// between match and a value.
func givesAway(toks []token, i int) bool {
	if i == 0 {
		return false
	}
	before, next := toks[i-1], toks[i+1]
	if before.kind == 'n' && before.text == "match" {
		return !next.newline && next.kind == 'n' && !slices.Contains([]string{"and", "or", "if", "is", "in", "not"}, next.text)
	}
	return (before.is("(") || before.is(",")) && next.kind == 'n' && (next.text == "self" || toks[i+2].is(":"))
}

// speaksOfEffects says that the word means this list in a file: a use line has the module that
// described it, or the word stands there and nothing has it as its name.
func speaksOfEffects(toks []token) bool {
	speaks := false
	for i, t := range toks {
		if t.text == "outside" && i > 1 && toks[i-2].text == "std" {
			return true
		}
		if t.kind == 'n' && t.text == formerEffects && !(i > 0 && toks[i-1].is(".")) {
			if next := toks[i+1]; next.is("=") || next.is(":") || i > 0 && slices.Contains([]string{"for", "mut", "fn", "impl"}, toks[i-1].text) {
				return false
			}
			speaks = true
		}
	}
	return speaks
}

// goneUse says that a use line names a module that is gone.
func goneUse(toks []token) bool {
	path := ""
	for _, t := range toks {
		if t.newline || t.text == "as" || t.kind == 'e' {
			break
		}
		path += t.text
	}
	path = strings.ReplaceAll(path, ".", "::") // as before 0.4.0
	return path == "std::container::set" || slices.Contains(std.AtHome(), path)
}

// atItsHome writes module.name(...), which begins at toks[i], in its new form, and says
// where the words behind it begin. text gives some words, renewed as well.
func atItsHome(toks []token, i int, module, short string, text func(from, to int) string) (out string, end int) {
	now, ok := std.Now(module, toks[i+2].text)
	if !ok {
		return "", 0
	}
	if tables[now.New] != "" {
		return now.New, i + 3
	}
	if operatorNames[now.New] {
		if declaresHere(toks, now.New) {
			return "", 0 // which would be meant then, so a person has to say what goes
		}
		return now.New, i + 3
	}
	if now.IsOfType() {
		return strings.TrimSuffix(now.New, "()"), i + 3
	}
	at, types := i+3, ""
	if toks[at].is("[") && !toks[at].newline {
		from := at
		at = behindClosing(toks, at)
		types = text(from, at)
	}
	if !toks[at].is("(") || toks[at].newline {
		return "", 0
	}
	end = behindClosing(toks, at)
	args := [][2]int{}
	for from := at + 1; from < end-1; {
		to := from
		for ; to < end-1 && !toks[to].is(","); to++ {
			if t := toks[to]; t.opens() {
				to = behindClosing(toks, to) - 1
			}
		}
		args = append(args, [2]int{from, to})
		from = to + 1
	}
	part := func(n int) string { // as an operand
		if n >= len(args) {
			return ""
		}
		from, to := args[n][0], args[n][1]
		if toks[from].text == "mut" {
			from++
		}
		s := text(from, to)
		for k := from; k < to; k++ {
			switch t := toks[k]; {
			case t.opens():
				k = behindClosing(toks, k) - 1
			case t.kind == 'd', t.kind == 's' && t.text != ".", t.kind == 'n' && reserved[t.text] && !toks[k-1].is(".") && t.text != "self" && t.text != "old" && t.text != "len" && !textTypes[t.text]:
				return "(" + s + ")"
			}
		}
		return s
	}
	if now.Is() != "method" {
		out = argument.ReplaceAllStringFunc(now.New, func(n string) string { return part(int(n[0] - 'a')) })
		if !callOnArgument.MatchString(now.New) {
			out = "(" + out + ")"
		}
		return out, end
	}
	of, name, _ := cutLast(now.New)
	if homes[of] == nil && !takesSelf(module, now.New) {
		return short + "." + now.New + text(i+3, end), end
	}
	rest := ""
	if len(args) > 1 {
		rest = text(args[1][0], args[len(args)-1][1])
	}
	return part(0) + "." + name + types + "(" + rest + ")", end
}

// declaresHere says that these words declare a function, a type or an interface of that name.
func declaresHere(toks []token, name string) bool {
	for i, t := range toks[1:] {
		if t.text == name && !t.newline && slices.Contains([]string{"fn", "impl", "type", "interface"}, toks[i].text) {
			return true
		}
	}
	return false
}

// callOnArgument is a new form that is one call, which needs no brackets around it.
var callOnArgument = regexp.MustCompile(`^[ab]\.\w+\([ab]?\)$`)

// argument is a letter that stands for one in renamed.txt.
var argument = regexp.MustCompile(`\b[ab]\b`)

func (t token) is(sign string) bool { return t.kind == 's' && t.text == sign }

func (t token) opens() bool { return t.is("(") || t.is("[") || t.is("{") }

// behindClosing gives the place behind the bracket that closes the one at i.
func behindClosing(toks []token, i int) int {
	for depth := 0; ; i++ {
		if t := toks[i]; t.opens() {
			depth++
		} else if t.kind == 's' && strings.Contains(")]}", t.text) {
			if depth--; depth == 0 {
				return i + 1
			}
		} else if t.kind == 'e' {
			return i
		}
	}
}

// pathsOf gives the modules of the use lines of a file by what it calls them.
func pathsOf(toks []token) map[string]string {
	out := map[string]string{}
	for i, t := range toks {
		if t.newline && t.kind == 'n' && t.text == "use" {
			u := useOf(toks, i)
			out[u.short] = u.path
		}
	}
	return out
}

// isMethodNow gives the module that a file calls short if its function with this name is a
// method now, of a type of the module or of one of the language, or is written in another way:
// padLeft of std::text::format is one of string, and possible of std::errors one of Problem.
func isMethodNow(short, name string, moves map[string]*move, uses map[string]string) string {
	path, m := uses[short], moves[short]
	if m != nil && m.shadowed {
		return ""
	}
	if m != nil && !m.split {
		path = m.to
	}
	if !strings.HasPrefix(path, ofLibrary) {
		return ""
	}
	r, ok := std.Now(path, name)
	if _, _, away := r.Elsewhere(); !ok || away || r.Is() != "method" && (r.Is() != "function" || !strings.Contains(r.New, "(")) {
		return ""
	}
	if m != nil && !m.isMeant(name) || m == nil && declaredBy(path, name) {
		return ""
	}
	return path
}

// tablesUsed notes what the use lines of a file call the modules of Map and Set.
func tablesUsed(toks []token, names map[string]string) {
	for i := range toks {
		if t := toks[i]; !t.newline || t.kind != 'n' || t.text != "use" {
			continue
		}
		var words []string
		for _, t := range toks[i+1:] {
			if t.newline || t.kind == 'e' {
				break
			}
			if t.kind == 'n' {
				words = append(words, t.text)
			}
		}
		if len(words) == 0 {
			continue
		}
		short := words[len(words)-1]
		if n := len(words) - 2; n > 0 && words[n] == "as" {
			words = words[:n]
		}
		delete(names, short)
		path := usePath(strings.Join(words, "/"))
		if path == "std::container::set" {
			path = "std::set" // as it was called in between
		}
		if goneUse([]token{{text: path}}) {
			names[short] = path
		}

	}
}

// renewedText does this for the values within a text.
func renewedText(pos core.Pos, s string, names map[string]string, moves map[string]*move) string {
	var b strings.Builder
	done := 0
	valuesIn(pos, s, func(from, to int) {
		b.WriteString(s[done:from])
		b.WriteString(renewed(pos.File, s[from:to], names, moves))
		done = to
	})
	return b.String() + s[done:]
}

// valuesIn gives the places of the values within a text.
func valuesIn(pos core.Pos, s string, value func(from, to int)) {
	for i := 0; i < len(s); i++ {
		switch {
		case i+1 < len(s) && (s[i] == '\\' || (s[i] == '{' || s[i] == '}') && s[i+1] == s[i]):
			i++
		case s[i] == '{':
			end := closing(pos, s, i)
			value(i+1, end)
			i = end - 1
		}
	}
}
