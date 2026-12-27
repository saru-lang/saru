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
// Bytes is bytes. Map and Set need no module ahead of them, and that of Set is
// std::set. What went into std/builtin is written as std/renamed.txt has it:
// slices.sort(xs) is xs.sort(). Nothing else changes, not even a space. A file whose words cannot be
// read stays as it is.
func Renewed(file, src string) string {
	names := map[string]string{}
	for _, m := range std.AtHome() {
		names[m[strings.LastIndexByte(m, ':')+1:]] = m
	}
	return renewed(file, src, names)
}

// ofLibrary begins the path of a module of the library in a use line.
const ofLibrary = "std::"

// renewed does it where names has what a file calls the modules of Map and Set, and
// those that are gone.
func renewed(file, src string, names map[string]string) (out string) {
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
	needless := 0 // the words from here on that go
	offset := func(t token) int { return starts[t.pos.Line-1] + t.pos.Col - 1 }
	past := 0 // the words before it are written already
	for i, t := range toks {
		if i < past {
			continue
		}
		if t.newline {
			inUse = t.kind == 'n' && t.text == "use"
		}
		text := t.raw
		is := func(n int, word string) bool { return i+n < len(toks) && toks[i+n].text == word && !toks[i+n].newline }
		if t.newline && inUse && goneUse(toks[i+1:]) {
			b.WriteString(src[done:offset(t)])
			for past = i + 1; toks[past].kind != 'e' && !toks[past].newline; {
				past++
			}
			if done = len(src); t.pos.Line < len(starts) {
				done = starts[t.pos.Line]
			}
			continue
		}
		if module := names[t.text]; strings.HasPrefix(module, ofLibrary) && t.kind == 'n' && is(1, ".") && (i == 0 || toks[i-1].text != ".") {
			if out, end := atItsHome(toks, i, module, func(from, to int) string {
				if from == to {
					return ""
				}
				last := toks[to-1]
				return renewed(file, src[offset(toks[from]):offset(last)+len(last.raw)], maps.Clone(names))
			}); end > 0 {
				b.WriteString(src[done:offset(t)])
				b.WriteString(out)
				done, past = offset(toks[end-1])+len(toks[end-1].raw), end
				continue
			}
		}
		switch {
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
		case t.kind == 'w':
			text = "f\"" + renewedText(t.pos, t.text, names) + "\""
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

// formerEffects is what the list of effects was called before 0.4.0.
const formerEffects = "acts"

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
func atItsHome(toks []token, i int, module string, text func(from, to int) string) (out string, end int) {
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
	_, name, _ := cutLast(now.New)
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
func renewedText(pos core.Pos, s string, names map[string]string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		b.WriteByte(s[i])
		switch {
		case i+1 < len(s) && (s[i] == '\\' || (s[i] == '{' || s[i] == '}') && s[i+1] == s[i]):
			i++
			b.WriteByte(s[i])
		case s[i] == '{':
			end := closing(pos, s, i)
			b.WriteString(renewed(pos.File, s[i+1:end], names))
			i = end - 1
		}
	}
	return b.String()
}
