package frontend

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Renewed gives a file with the forms of version 0.4.0 in the place of those that
// it took over from: use std.strings is use std::strings, float is f64, and
// Bytes is bytes. Nothing else changes, not even a space. A file whose words
// cannot be read stays as it is.
func Renewed(file, src string) (out string) {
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
	for i, t := range toks {
		if t.newline {
			inUse = t.kind == 'n' && t.text == "use"
		}
		text := t.raw
		switch {
		case t.kind == 'n' && newWord[t.text] != "":
			text = newWord[t.text]
		case t.kind == 'w':
			text = "f\"" + renewedText(t.pos, t.text) + "\""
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

// renewedText does this for the values within a text.
func renewedText(pos core.Pos, s string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		b.WriteByte(s[i])
		switch {
		case i+1 < len(s) && (s[i] == '\\' || (s[i] == '{' || s[i] == '}') && s[i+1] == s[i]):
			i++
			b.WriteByte(s[i])
		case s[i] == '{':
			end := closing(pos, s, i)
			b.WriteString(Renewed(pos.File, s[i+1:end]))
			i = end - 1
		}
	}
	return b.String()
}
