package advice

import (
	"maps"
	"path"
	"slices"
	"strings"
	"unicode"

	"github.com/saru-lang/saru/pkg/core"
)

// mark is a word, a number, a text or a sign of a line. Only of words it matters which one it is.
type mark struct {
	text      string
	line, col int
	first     bool // on its line
}

func (m mark) isWord() bool { return m.text != "" && isLetter(rune(m.text[0])) }

func isLetter(c rune) bool { return c == '_' || unicode.IsLetter(c) }

// marksOf reads a text into these. Of a text in it only the braces of f"{x}" matter, whose values
// follow it in brackets.
func marksOf(text string) (out []mark) {
	line, begins, first := 1, 0, true
	add := func(at int, text string) {
		out = append(out, mark{text, line, at - begins, first})
		first = false
	}
	for i := 0; i < len(text); {
		c := text[i]
		switch {
		case c == '\n':
			i++
			line, begins, first = line+1, i, true
		case c == ' ' || c == '\t' || c == '\r':
			i++
		case c == '#':
			for i < len(text) && text[i] != '\n' {
				i++
			}
		case (c == 'f' || c == 'b') && i+1 < len(text) && text[i+1] == '"' || c == '"' || c == '\'':
			from, holds := i, c == 'f'
			if c == 'f' || c == 'b' {
				i++
			}
			quote := text[i]
			var in []mark
			for i++; i < len(text) && text[i] != quote && text[i] != '\n'; i++ {
				switch {
				case text[i] == '\\':
					i++
				case holds && text[i] == '{' && i+1 < len(text) && text[i+1] == '{':
					i++
				case holds && text[i] == '{':
					start, depth := i+1, 0
					for ; i < len(text) && text[i] != '\n'; i++ {
						if text[i] == '{' {
							depth++
						} else if text[i] == '}' {
							if depth--; depth == 0 {
								break
							}
						}
					}
					in = append(in, mark{text: "("})
					for _, m := range marksOf(text[start:min(i, len(text))]) {
						in = append(in, mark{text: m.text, line: line})
					}
					in = append(in, mark{text: ")"})
				}
			}
			i = min(i+1, len(text))
			add(from, `"`)
			out = append(out, in...)
		case isLetter(rune(c)) || c >= '0' && c <= '9':
			from := i
			for i < len(text) && (isLetter(rune(text[i])) || text[i] >= '0' && text[i] <= '9') {
				i++
			}
			add(from, text[from:i])
		default:
			n := 1
			if i+1 < len(text) && slices.Contains([]string{"==", "!=", "<=", ">=", "->", "+=", "-=", "*=", "//"}, text[i:i+2]) {
				n = 2
			}
			add(i, text[i:i+n])
			i += n
		}
	}
	return out
}

// linesOf puts marks into lines. One goes on as long as a bracket is open.
func linesOf(ms []mark) (out [][]mark) {
	depth := 0
	for _, m := range ms {
		if m.first && depth <= 0 {
			out, depth = append(out, nil), 0
		}
		depth += turns(m.text)
		out[len(out)-1] = append(out[len(out)-1], m)
	}
	return out
}

// turns is 1 for a bracket that opens and -1 for one that closes.
func turns(sign string) int {
	switch sign {
	case "(", "[", "{":
		return 1
	case ")", "]", "}":
		return -1
	}
	return 0
}

// scope follows which names the lines of a function give to values of their own. Such a one hides
// the function with that name.
type scope struct {
	own []ownName
}

// ownName is known on lines that begin at col or to the right of it.
type ownName struct {
	name string
	col  int
}

func (n *scope) binds(m mark, col int) {
	if m.isWord() {
		n.own = append(n.own, ownName{m.text, col})
	}
}

func (n *scope) has(name string) bool {
	return slices.ContainsFunc(n.own, func(o ownName) bool { return o.name == name })
}

// takes notes what the head of a function names: its parameters, and the result if that has a name.
func (n *scope) takes(head []mark) {
	for i, m := range head {
		if i+1 < len(head) && head[i+1].text == ":" {
			n.binds(m, 0)
		}
	}
}

// calls gives the functions that a line calls or gives to others: name, or .name for one of a type.
func (n *scope) calls(line []mark) (out []string) {
	if len(line) == 0 {
		return nil
	}
	col := line[0].col
	for len(n.own) > 0 && slices.ContainsFunc(n.own, func(o ownName) bool { return o.col > col }) {
		n.own = slices.DeleteFunc(n.own, func(o ownName) bool { return o.col > col })
	}
	depth, set := 0, -1 // where a name gets a value
	for i, m := range line {
		depth += turns(m.text)
		if m.text == "=" && depth == 0 {
			set = i
			break
		}
	}
	for i := 0; i < len(line); i++ {
		switch line[i].text {
		case "for":
			for i++; i < len(line) && line[i].text != "in"; i++ {
				n.binds(line[i], col+1)
			}
		case "case", "is":
			for j, depth := i+1, 0; j < len(line) && (depth > 0 || line[j].text != ":" && line[j].text != "if" && line[j].text != "and" && line[j].text != "or"); j++ {
				depth += turns(line[j].text)
				if j+1 < len(line) && line[j+1].text != "(" && line[j+1].text != "." && line[j-1].text != "." && depth > 0 {
					n.binds(line[j], col+1)
				}
			}
		case "fn":
			for j, depth := i+1, 0; j < len(line); j++ {
				if depth += turns(line[j].text); depth <= 0 {
					break
				}
				if t := line[j-1].text; t == "(" || t == "," || t == "mut" || t == "move" || t == "view" {
					n.binds(line[j], col+1)
				}
			}
		}
	}
	for i, m := range line {
		next, before := "", ""
		if i+1 < len(line) {
			next = line[i+1].text
		}
		if i > 0 {
			before = line[i-1].text
		}
		if !m.isWord() || next == ":" || next == "=" {
			continue
		}
		if before == "." {
			if of := line[max(i-2, 0)]; next == "(" || next == "[" || of.isWord() && unicode.IsUpper(rune(of.text[0])) {
				out = append(out, "."+m.text)
			}
		} else if !n.has(m.text) && (i >= set || next == "(" || next == "[") {
			out = append(out, m.text)
		}
	}
	for i := 0; i < set; i++ {
		if line[i].text == ":" {
			break
		}
		if t := line[i+1].text; (i == 0 || line[i-1].text == "," || line[i-1].text == "mut" || line[i-1].text == "ghost") && (t == "=" || t == "," || t == ":") {
			n.binds(line[i], col)
		}
	}
	return out
}

// callsIn gives the functions that some lines call, which stand below a head.
func callsIn(head, lines string) map[string]bool {
	n, out := &scope{}, map[string]bool{}
	n.takes(marksOf(head))
	for _, l := range linesOf(marksOf(lines)) {
		for _, w := range n.calls(l) {
			out[w] = true
		}
	}
	return out
}

// declaration is one of a file beside a spec, with what it calls in code and in proofs.
type declaration struct {
	name string
	// at has the first line that calls each function in code.
	at map[string]core.Pos
	// helps says that it runs only if something else that runs calls it.
	helps        bool
	code, proofs map[string]bool
}

// ofProofs begins what only proofs have, with all that stands further to the right below it.
var ofProofs = []string{"lemma", "law", "proof", "assert", "invariant", "ensure", "require", "decreases"}

// declarationsOf gives the declarations of a file.
func declarationsOf(text string) (out []*declaration) {
	var u *declaration
	var n *scope
	proofs, methods := -1, false
	for _, l := range linesOf(marksOf(text)) {
		at := 0
		for at < len(l)-1 && slices.Contains([]string{"pub", "opaque", "slow", "extern"}, l[at].text) {
			at++
		}
		kind, col := l[at].text, l[0].col
		if declares := kind == "fn" || kind == "lemma" || kind == "law" || kind == "proof" && len(l) > at+2 || kind == "impl"; col == 0 || methods && declares {
			u = &declaration{at: map[string]core.Pos{}, code: map[string]bool{}, proofs: map[string]bool{}}
			out = append(out, u)
			n, proofs = &scope{}, -1
			if col == 0 {
				methods = kind == "type" || kind == "interface" || kind == "impl" && l[len(l)-1].text == ":" && !slices.ContainsFunc(l, func(m mark) bool { return m.text == "(" })
			}
			if declares && at+1 < len(l) {
				u.name = l[at+1].text
				u.helps = kind == "fn" && at == 0 && col == 0 && u.name != "main"
				l = slices.Clone(l)
				l = slices.Delete(l, at, at+2)
			}
			n.takes(l)
		}
		if proofs < 0 || col <= proofs {
			if proofs = -1; slices.Contains(ofProofs, kind) {
				proofs = col
			}
		}
		into := u.code
		if proofs >= 0 {
			into = u.proofs
		}
		for _, w := range n.calls(l) {
			if into[w] = true; proofs < 0 && u.at[w].Line == 0 {
				for _, m := range l {
					if m.text == strings.TrimPrefix(w, ".") {
						u.at[w] = core.Pos{Line: m.line, Col: m.col + 1}
						break
					}
				}
			}
		}
	}
	return out
}

// speaksOfAll says that a body speaks of every whole number, which no code can go through.
func speaksOfAll(body string) bool {
	ms := marksOf(body)
	for i := range ms {
		if i >= 3 && ms[i].text == "int" && ms[i-1].text == "in" && ms[i-3].text == "for" && (i+1 == len(ms) || ms[i+1].text != "(") {
			return true
		}
	}
	return false
}

// CodeCalls finds where code beside a spec calls one of its functions, or another one of them that
// leads there. by is the one that it calls.
func CodeCalls(files map[string]string, spec, name string) (at core.Pos, by string) {
	fs := (&source{spec, strings.Split(files[spec], "\n")}).functions()
	leads := map[string]string{}
	for _, f := range fs {
		if f.name == name {
			leads[f.key()] = f.name
		}
	}
	for more := true; more; {
		more = false
		for _, f := range fs {
			for w := range f.calls {
				if leads[w] != "" && leads[f.key()] == "" {
					leads[f.key()], more = f.name, true
				}
			}
		}
	}
	for _, file := range slices.Sorted(maps.Keys(files)) {
		if path.Dir(file) != path.Dir(spec) || file == spec {
			continue
		}
		for _, u := range declarationsOf(files[file]) {
			for w, p := range u.at {
				if leads[w] != "" && (at.Line == 0 || p.Line < at.Line || p.Line == at.Line && p.Col < at.Col) {
					at, by = core.Pos{File: file, Line: p.Line, Col: p.Col}, leads[w]
				}
			}
		}
		if at.Line > 0 {
			return at, by
		}
	}
	return at, ""
}

// sortCalls gives what code calls beside a spec, and what only proofs do. A function that nothing
// but proofs call is one of them, with all that it calls. of has what the spec itself calls.
func sortCalls(texts []string, of map[string]bool) (code, proofs map[string]bool) {
	code, proofs = map[string]bool{}, map[string]bool{}
	helpers, left := map[string]*declaration{}, []*declaration{}
	for _, text := range texts {
		for _, u := range declarationsOf(text) {
			if left = append(left, u); u.helps {
				helpers[u.name] = u
			}
		}
	}
	been := map[*declaration]bool{}
	var goes func(calls, into map[string]bool)
	goes = func(calls, into map[string]bool) {
		for w := range calls {
			into[w] = true
			if u := helpers[w]; u != nil && !been[u] {
				been[u] = true
				goes(u.code, into)
			}
		}
	}
	for w := range of {
		if u := helpers[w]; u != nil {
			goes(map[string]bool{w: true}, code)
		}
	}
	for _, u := range left {
		if !u.helps {
			goes(u.code, code)
		}
	}
	for _, u := range left {
		goes(u.proofs, proofs)
	}
	for _, u := range left { // nothing calls these yet
		if u.helps && !been[u] {
			been[u] = true
			goes(u.code, code)
		}
	}
	return code, proofs
}
