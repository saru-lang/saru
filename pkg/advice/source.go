package advice

import (
	"regexp"
	"slices"
	"strings"
)

// source is a file as whoever wants to add lines to it sees it.
type source struct {
	name  string
	lines []string
}

// piece is a statement or a declaration with what is within it. The lines count from 0.
type piece struct {
	from, body, to int // the first line, the first one after its head, and the one behind it
	indent         int
	head           string // without the line breaks, and without the indent
}

func indentOf(line string) int { return len(line) - len(strings.TrimLeft(line, " ")) }

func blank(line string) bool {
	word := strings.TrimSpace(line)
	return word == "" || word[0] == '#'
}

func deepens(line string) int {
	return strings.Count(line, "(") + strings.Count(line, "[") + strings.Count(line, "{") -
		strings.Count(line, ")") - strings.Count(line, "]") - strings.Count(line, "}")
}

// piece gives what begins at a line.
func (s *source) piece(at int) piece {
	p := piece{from: at, indent: indentOf(s.lines[at])}
	depth, words := 0, []string{}
	for p.body = at; p.body < len(s.lines); p.body++ {
		words = append(words, strings.TrimSpace(s.lines[p.body]))
		if depth += deepens(s.lines[p.body]); depth <= 0 {
			p.body++
			break
		}
	}
	p.head = strings.NewReplacer("( ", "(", " )", ")", "[ ", "[", " ]", "]").Replace(strings.Join(words, " "))
	for p.to = p.body; p.to < len(s.lines) && (blank(s.lines[p.to]) || indentOf(s.lines[p.to]) > p.indent); p.to++ {
	}
	for p.to > p.body && strings.TrimSpace(s.lines[p.to-1]) == "" {
		p.to--
	}
	return p
}

// within gives the pieces of the block of p.
func (s *source) within(p piece) (out []piece) {
	for i := p.body; i < p.to; {
		if blank(s.lines[i]) {
			i++
			continue
		}
		x := s.piece(i)
		out = append(out, x)
		i = x.to
	}
	return out
}

// all gives p and every piece in it.
func (s *source) all(p piece) []piece {
	out := []piece{p}
	for _, x := range s.within(p) {
		out = append(out, s.all(x)...)
	}
	return out
}

// around gives the pieces that a line is in, from the outermost one on.
func (s *source) around(line int) (out []piece) {
	for i := 0; i < len(s.lines); {
		if blank(s.lines[i]) {
			i++
			continue
		}
		p := s.piece(i)
		if p.from <= line && line < p.to {
			out = append(out, p)
			i = p.body
			continue
		}
		i = p.to
	}
	return out
}

var word = regexp.MustCompile(`[A-Za-z_]\w*`)

// names says whether a text has a word.
func names(text, name string) bool { return slices.Contains(word.FindAllString(text, -1), name) }

// split takes a text apart at a separator that stands in no brackets and in no text.
func split(text, at string) (out []string) {
	depth, from, quoted := 0, 0, false
	for i := 0; i < len(text); i++ {
		switch c := text[i]; {
		case c == '"' && (i == 0 || text[i-1] != '\\'):
			quoted = !quoted
		case quoted:
		case strings.IndexByte("([{", c) >= 0:
			depth++
		case strings.IndexByte(")]}", c) >= 0:
			depth--
		case depth == 0 && strings.HasPrefix(text[i:], at):
			out = append(out, strings.TrimSpace(text[from:i]))
			i += len(at) - 1
			from = i + 1
		}
	}
	return append(out, strings.TrimSpace(text[from:]))
}

// replaced puts a text in the place of a name, in brackets where it needs some.
func replaced(text, name, with string) string {
	return regexp.MustCompile(`(^|[^\w.])`+regexp.QuoteMeta(name)+`\b`).ReplaceAllString(text, "${1}"+strings.ReplaceAll(with, "$", "$$"))
}

// signature is what the head of a function says.
type signature struct {
	kind, name string // such as impl, and the name with the types behind it
	params     []param
	says       string // what a lemma or a law ensures
	calls      []string
	ends       bool // it says how it ends, so it may call itself
}

type param struct{ mode, name, kind string }

// listed says that it has elements in an order.
func (p param) listed() bool {
	kind := strings.TrimPrefix(p.kind, "view ")
	return strings.HasPrefix(kind, "List[") || kind == "bytes"
}

var declared = regexp.MustCompile(`^(?:pub )?(?:opaque )?(fn|impl|proof|law|lemma) ([\w.]+)(\[[^(]*\])?\(`)

func signed(head string) (g signature, ok bool) {
	m := declared.FindStringSubmatch(head)
	if m == nil {
		return g, false
	}
	g.kind, g.name = m[1], m[2]
	rest, depth := head[len(m[0]):], 1
	for i := range rest {
		if depth += deepens(rest[i : i+1]); depth == 0 {
			rest = rest[:i]
			break
		}
	}
	for _, p := range split(rest, ",") {
		if p == "" {
			continue
		}
		left, kind, _ := strings.Cut(p, ":")
		words := strings.Fields(left)
		if len(words) == 0 {
			continue
		}
		g.params = append(g.params, param{strings.Join(words[:len(words)-1], " "), words[len(words)-1], strings.TrimSpace(kind)})
	}
	return g, true
}
