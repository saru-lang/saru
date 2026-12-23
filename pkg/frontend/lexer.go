package frontend

import (
	"strings"
	"unicode"

	"github.com/saltbo/attest/pkg/core"
)

type token struct {
	text    string
	kind    byte // 'n' name, 'd' number, 's' symbol, 'e' end
	pos     core.Pos
	newline bool
}

var symbols = []string{"->", "==", "!=", "<=", ">=", "//", "(", ")", "[", "]", "{", "}", ",", ":", ";", "=", "<", ">", "+", "-", "*", "%", "&"}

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
