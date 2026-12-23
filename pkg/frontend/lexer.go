package frontend

import (
	"strings"
	"unicode"

	"github.com/saltbo/attest/pkg/core"
)

type token struct {
	text    string
	kind    byte // 'n' name, 'd' number, 's' symbol, 't' text, 'c' character, 'e' end
	pos     core.Pos
	newline bool
}

var symbols = []string{"+=", "-=", "*=", "->", "=>", "==", "!=", "<=", ">=", "//", "(", ")", "[", "]", "{", "}", ",", ":", ";", "=", "<", ">", "+", "-", "*", "%", "&", ".", "|"}

func lex(file, src string) []token {
	var out []token
	line, start, newline := 1, 0, true
	for i := 0; i < len(src); {
		c := src[i]
		pos := core.Pos{File: file, Line: line, Col: i - start + 1}
		switch {
		case c == '\n':
			line, start, newline = line+1, i+1, true
			i++
			continue
		case c == ' ' || c == '\t' || c == '\r':
			i++
			continue
		case c == '#':
			for i < len(src) && src[i] != '\n' {
				i++
			}
			continue
		}
		j := i
		kind := byte('s')
		switch {
		case c == '_' || unicode.IsLetter(rune(c)) && c < 128:
			kind = 'n'
			for j < len(src) && (src[j] == '_' || src[j] >= '0' && src[j] <= '9' || src[j] < 128 && unicode.IsLetter(rune(src[j]))) {
				j++
			}
		case c >= '0' && c <= '9':
			kind = 'd'
			for j < len(src) && src[j] >= '0' && src[j] <= '9' {
				j++
			}
		case c == '"' || c == '\'':
			text, end := quoted(pos, src, i)
			kind = 't'
			if c == '\'' {
				kind = 'c'
				if len(text) != 1 {
					core.Fail(pos, "syntax", "a character literal holds one byte")
				}
			}
			out = append(out, token{text, kind, pos, newline})
			newline = false
			i = end
			continue
		default:
			for _, s := range symbols {
				if strings.HasPrefix(src[i:], s) {
					j = i + len(s)
					break
				}
			}
			if j == i {
				core.Fail(pos, "syntax", "unexpected character %q", c)
			}
		}
		out = append(out, token{src[i:j], kind, pos, newline})
		newline = false
		i = j
	}
	return append(out, token{"end of file", 'e', core.Pos{File: file, Line: line, Col: len(src) - start + 1}, true})
}

func quoted(pos core.Pos, src string, i int) (string, int) {
	quote := src[i]
	var b []byte
	for i++; i < len(src) && src[i] != '\n'; i++ {
		switch src[i] {
		case quote:
			return string(b), i + 1
		case '\\':
			i++
			if i == len(src) {
				break
			}
			at := strings.IndexByte("nrt0\\\"'", src[i])
			if at < 0 {
				core.Fail(pos, "syntax", "unknown escape \\%c", src[i])
			}
			b = append(b, "\n\r\t\x00\\\"'"[at])
		default:
			b = append(b, src[i])
		}
	}
	core.Fail(pos, "syntax", "the literal is not closed")
	return "", 0
}
