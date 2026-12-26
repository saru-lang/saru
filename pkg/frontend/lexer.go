package frontend

import (
	"strconv"
	"strings"
	"sync"
	"unicode"

	"github.com/saru-lang/saru/pkg/core"
)

type token struct {
	text    string
	kind    byte // 'n' name, 'd' number, 'f' float, 's' symbol, 't' text, 'w' text with values, 'c' character, 'e' end
	pos     core.Pos
	newline bool
	col     int // where its line starts, if it is the first in it
	raw     string
}

// Comment is a comment of a file. Before is the word that comes after it, and
// Alone says that nothing stands ahead of it on its line.
type Comment struct {
	Text   string
	Pos    core.Pos
	Before int
	Alone  bool
}

var symbols = []string{"+=", "-=", "*=", "//=", "%=", "->", "=>", "==", "!=", "<=", ">=", "//", "<<", ">>", "::", "/", "(", ")", "[", "]", "{", "}", ",", ":", ";", "=", "<", ">", "+", "-", "*", "%", "&", ".", "|", "^"}

// spare holds the lists of the words of files that were read, for the next ones.
var spare sync.Pool

func lex(file, src string) []token { return scan(file, src, false, func(Comment) {}) }

// scan reads the words of a file and gives its comments to comment. In a text
// that the compiler made, names may hold a "'", which keeps them apart from
// those of a program.
func scan(file, src string, made bool, comment func(Comment)) []token {
	out, _ := spare.Get().([]token)
	if out = out[:0]; cap(out) < len(src)/8 {
		// A word takes some four bytes of a file, so the list seldom has to grow.
		out = make([]token, 0, len(src)/4+1)
	}
	line, start, newline := 1, 0, true
	for i := 0; i < len(src); {
		c := src[i]
		pos := core.Pos{File: file, Line: line, Col: i - start + 1}
		switch {
		case c == '\n':
			line, start, newline = line+1, i+1, true
			i++
			continue
		case c == '\t' && newline:
			core.Fail(pos, "syntax", "lines are indented with spaces")
		case c == ' ' || c == '\t' || c == '\r':
			i++
			continue
		case c == '#':
			from := i
			for i < len(src) && src[i] != '\n' {
				i++
			}
			comment(Comment{strings.TrimRight(src[from:i], " \t\r"), pos, len(out), newline})
			continue
		}
		j := i
		kind := byte('s')
		switch {
		case c == 'f' && i+1 < len(src) && src[i+1] == '"':
			end := formatted(pos, src, i+1)
			out = append(out, token{src[i+2 : end-1], 'w', pos, newline, pos.Col, src[i:end]})
			newline = false
			i = end
			continue
		case c == '_' || unicode.IsLetter(rune(c)) && c < 128:
			kind = 'n'
			for j < len(src) && (src[j] == '_' || made && src[j] == '\'' || src[j] >= '0' && src[j] <= '9' || src[j] < 128 && unicode.IsLetter(rune(src[j]))) {
				j++
			}
		case c >= '0' && c <= '9':
			kind = 'd'
			run := func(at int, known string) int {
				for from := at; at < len(src); at++ {
					if between := src[at] == '_' && at > from && at+1 < len(src) && strings.IndexByte(known, src[at+1]) >= 0; !between && strings.IndexByte(known, src[at]) < 0 {
						break
					}
				}
				return at
			}
			digits := func(at int) int { return run(at, "0123456789") }
			known := ""
			switch {
			case strings.HasPrefix(src[j:], "0x"):
				known = "0123456789abcdefABCDEF"
			case strings.HasPrefix(src[j:], "0o"):
				known = "01234567"
			case strings.HasPrefix(src[j:], "0b"):
				known = "01"
			}
			if known != "" {
				if j = run(j+2, known); j == i+2 {
					core.Fail(pos, "syntax", "%s needs digits", src[i:j])
				}
				break
			}
			j = digits(j)
			if j+1 < len(src) && src[j] == '.' && digits(j+1) > j+1 {
				kind, j = 'f', digits(j+1)
			}
			if j < len(src) && src[j] == 'e' {
				from := j + 1
				if from < len(src) && (src[from] == '-' || src[from] == '+') {
					from++
				}
				if digits(from) > from {
					kind, j = 'f', digits(from)
				}
			}
		case c == '"' || c == '\'':
			text, end := quoted(pos, src, i)
			kind = 't'
			if c == '\'' {
				kind = 'c'
				if !aCharacter(text) {
					core.Fail(pos, "syntax", "a character literal holds one character")
				}
			}
			out = append(out, token{text, kind, pos, newline, pos.Col, src[i:end]})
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
				hint := map[byte]string{'!': "; write not", '~': "; write -1 - x for the bits that x does not have", ';': "; a line ends without a semicolon", '?': "; write try before the call"}[c]
				core.Fail(pos, "syntax", "unexpected character %q%s", c, hint)
			}
		}
		text := src[i:j]
		if kind == 'd' || kind == 'f' {
			text = strings.ReplaceAll(text, "_", "")
		}
		out = append(out, token{text, kind, pos, newline, pos.Col, src[i:j]})
		newline = false
		i = j
	}
	return append(out, token{"end of file", 'e', core.Pos{File: file, Line: line, Col: len(src) - start + 1}, true, 0, ""})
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
			if src[i] == 'x' && i+2 < len(src) {
				if n, err := strconv.ParseUint(src[i+1:i+3], 16, 8); err == nil {
					b = append(b, byte(n))
					i += 2
					continue
				}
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
