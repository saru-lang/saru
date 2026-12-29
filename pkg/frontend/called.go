package frontend

import (
	"slices"
	"strings"
)

// asCalled writes what a home of the type word declares as a program calls it. There a method is a
// function that takes the value first, as has(map, key), and everywhere else it stands behind the
// value. Anything else has the name of the type ahead of it.
func (m *module) asCalled(word string, es []Export) {
	methods, others := map[string]bool{}, map[string]bool{}
	for _, e := range es {
		if e.Kind == "type" {
			continue
		}
		if o := m.offers(e.Name); o != nil && (tables[word] != "" && tableMeans[e.Name] && word == mapType || tables[word] == "" && o.method(word)) {
			methods[e.Name] = true
		} else {
			others[e.Name] = true
		}
	}
	for i := range es {
		w := &asCalls{text: es[i].Text, word: word, block: es[i].Name, methods: methods, others: others}
		w.toks = scan("", w.text, false, func(Comment) {})
		starts := 0
		for _, line := range strings.SplitAfter(w.text, "\n") {
			w.starts = append(w.starts, starts)
			starts += len(line)
		}
		es[i].Text = w.between(0, len(w.toks)-1, 0, len(w.text))
	}
}

type asCalls struct {
	text, word      string
	block           string // the type whose block it is, if it is one
	toks            []token
	starts          []int // where each line begins
	methods, others map[string]bool
}

func (w *asCalls) at(i int) int {
	if i >= len(w.toks)-1 {
		return len(w.text)
	}
	return w.starts[w.toks[i].pos.Line-1] + w.toks[i].pos.Col - 1
}

func (w *asCalls) end(i int) int { return w.at(i) + len(w.toks[i].raw) }

// between writes the words from i up to j, which are the text from a to b.
func (w *asCalls) between(i, j, a, b int) string {
	var out strings.Builder
	for ; i < j; i++ {
		t := w.toks[i]
		if t.kind != 'n' || i > 0 && w.toks[i-1].text == "." {
			continue
		}
		declared := i > 0 && slices.Contains([]string{"fn", "impl", "law"}, w.toks[i-1].text) && w.toks[i+1].text != "."
		open := i + 1
		if declared && w.toks[open].text == "[" {
			open = bracketEnd(w.toks, open) + 1
		}
		if w.toks[open].text != "(" || w.toks[open].kind != 's' {
			continue
		}
		ofType := declared && w.toks[i-1].newline || declared && i > 1 && w.toks[i-2].newline
		inBlock := ofType && w.at(i) > 0 && strings.HasPrefix(w.text[w.starts[t.pos.Line-1]:], " ")
		static := inBlock && w.toks[open+1].text != "self" && w.toks[open+2].text != "self"
		switch {
		case w.methods[t.text] && !inBlock:
			close := bracketEnd(w.toks, open)
			first := close
			depth := 0
			for k := open + 1; k < close; k++ {
				if s := w.toks[k]; s.kind == 's' {
					depth += map[string]int{"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}[s.text]
					if s.text == "," && depth == 0 {
						first = k
						break
					}
				}
			}
			value := w.between(open+1, first, w.at(open+1), w.at(first))
			if declared || !alone(value) {
				value = "(" + value + ")"
			}
			out.WriteString(w.text[a:w.at(i)] + value + "." + w.text[w.at(i):w.end(open)])
			if a = w.at(close); first < close {
				out.WriteString(w.between(first+1, close, w.at(first+1), w.at(close)))
			}
			i = close - 1
		case static || !inBlock && w.others[t.text]:
			of := w.word
			if static {
				of = w.block
			}
			out.WriteString(w.text[a:w.at(i)] + of + ".")
			a = w.at(i)
		}
	}
	out.WriteString(w.text[a:b])
	return out.String()
}
