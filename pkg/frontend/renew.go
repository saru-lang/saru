package frontend

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Renewed gives a file with the forms of version 0.4.0 in the place of those that
// it took over from: use std.strings is use std::strings, float is f64, and
// Bytes is bytes. Map and Set need no module ahead of them, and that of Set is
// std::set. Nothing else changes, not even a space. A file whose words cannot be
// read stays as it is.
func Renewed(file, src string) string {
	return renewed(file, src, map[string]string{"map": mapType, "set": setType})
}

// renewed does it where names has what a file calls the modules of Map and Set.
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
	needless := 0 // the words from here on that go
	for i, t := range toks {
		if t.newline {
			inUse = t.kind == 'n' && t.text == "use"
		}
		text := t.raw
		is := func(n int, word string) bool { return i+n < len(toks) && toks[i+n].text == word && !toks[i+n].newline }
		switch {
		case needless > 0:
			needless--
			text = ""
		case inUse && t.text == "container" && i > 1 && toks[i-2].text == "std" && is(2, "set"),
			t.kind == 'n' && names[t.text] != "" && is(1, ".") && is(2, names[t.text]) && (i == 0 || toks[i-1].text != "."):
			needless = 1
			text = ""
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
		switch strings.Join(words, "/") {
		case mapPath:
			names[short] = mapType
		case setPath, "std/container/set":
			names[short] = setType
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
