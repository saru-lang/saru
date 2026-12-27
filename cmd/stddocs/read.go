package main

import (
	"fmt"
	"maps"
	"path"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/saru-lang/saru/pkg/frontend"
)

// file is what the parser says of a file, with its text.
type file struct {
	*frontend.Outline
	name  string
	lines []string
	uses  map[string]string // the module that a name before a dot stands for
}

// node is a declaration, or a line within one. Its words are those from first up to
// end, of which those up to head stand ahead of its block.
type node struct {
	in               *file
	first, head, end int
	pub              bool
	word             string // the word that declares it, or "" for a field
	at               int    // the first word of its name
	name             string
	inside           []*node
}

// read reads a file of a module and adds its use lines to uses, for each counts in
// all files of the module.
func read(name, text string, uses map[string]string) (*file, []*node, error) {
	o, d := frontend.Sketch(name, text)
	if d != nil {
		return nil, nil, d
	}
	f := &file{Outline: o, name: name, lines: strings.Split(text, "\n"), uses: uses}
	at := slices.Sorted(maps.Keys(o.Lines))
	last := len(o.Words) - 1 // it marks the end of the file
	var nodes func(k, depth int) ([]*node, int)
	nodes = func(k, depth int) (out []*node, next int) {
		for k < len(at) && o.Lines[at[k]] >= depth {
			n := &node{in: f, first: at[k], head: last, end: last}
			if k+1 < len(at) {
				n.head = at[k+1]
			}
			n.inside, k = nodes(k+1, o.Lines[n.first]+1)
			if k < len(at) {
				n.end = at[k]
			}
			n.named()
			out = append(out, n)
		}
		return out, k
	}
	top, _ := nodes(0, 0)
	for _, n := range top {
		if n.word == "use" {
			f.use(n)
		}
	}
	return f, top, nil
}

// named reads which word declares it, and its name.
func (n *node) named() {
	w := n.in.Words
	i := n.first
	if w[i].Text == "pub" {
		n.pub = true
		i++
	}
	for slices.Contains([]string{"extern", "slow", "opaque", "ghost"}, w[i].Text) && w[i+1].Kind == 'n' {
		i++
	}
	if frontend.Reserved(w[i].Text) {
		n.word = w[i].Text
		i++
	}
	n.at = i
	n.name = w[i].Text
	for i+2 < n.head && w[i+1].Text == "." {
		n.name += "." + w[i+2].Text
		i += 2
	}
}

// has says that a word stands ahead of the one that declares it.
func (n *node) has(word string) bool {
	return slices.ContainsFunc(n.in.Words[n.first:n.at], func(w frontend.Word) bool { return w.Text == word })
}

func (f *file) use(n *node) {
	var of []string
	short := ""
	for i := n.at; i < n.end; i++ {
		switch w := f.Words[i]; {
		case w.Text == "as":
			short = f.Words[i+1].Text
			i++
		case w.Kind == 'n':
			of = append(of, w.Text)
		}
	}
	if short == "" {
		short = of[len(of)-1]
	}
	f.uses[short] = strings.Join(of, "::")
}

// until gives the last line that the words before i reach.
func (f *file) until(i int) int {
	w := f.Words[i-1]
	return w.Pos.Line + strings.Count(w.Text, "\n")
}

// said gives the comment right above a declaration.
func (f *file) said(n *node) string { return f.above(f.Words[n.first].Pos.Line) }

func (f *file) above(line int) string {
	from := line - 1
	for from > 0 && strings.HasPrefix(strings.TrimSpace(f.lines[from-1]), "#") {
		from--
	}
	return prose(f.lines[from : line-1])
}

// aside gives the comment at the end of a line, if there is one.
func (f *file) aside(line int) string {
	for _, c := range f.Comments {
		if c.Pos.Line == line && !c.Alone {
			return prose([]string{c.Text})
		}
	}
	return ""
}

// prose joins the lines of a comment, where one without a text ends a paragraph.
func prose(lines []string) string {
	var out strings.Builder
	for _, l := range lines {
		switch l = strings.TrimSpace(strings.TrimLeft(strings.TrimSpace(l), "#")); {
		case l == "" && out.Len() > 0:
			out.WriteString("\n\n")
		case l != "":
			if s := out.String(); s != "" && !strings.HasSuffix(s, "\n") {
				out.WriteString(" ")
			}
			out.WriteString(l)
		}
	}
	return strings.TrimSpace(out.String())
}

// top gives the comment that the file begins with, if it is for all of the file.
func (f *file) top() string {
	to := 0
	for to < len(f.lines) && strings.HasPrefix(f.lines[to], "#") {
		to++
	}
	if to == 0 || to < len(f.lines) && f.lines[to] != "" {
		return ""
	}
	return prose(f.lines[:to])
}

// flat gives the words from one up to another as one line.
func (f *file) flat(from, to int) []piece {
	var out pieces
	for i := from; i < to; i++ {
		w := f.Words[i]
		if i > from {
			before := f.Words[i-1]
			end := before.Pos.Col + len(before.Text)
			switch {
			case before.Pos.Line == w.Pos.Line:
				if w.Pos.Col > end {
					out.add(piece{Text: " "})
				}
			case before.Text == "(" || before.Text == "[":
			case w.Text == ")" || w.Text == "]":
				if before.Text == "," {
					out.pop()
				}
			default:
				out.add(piece{Text: " "})
			}
		}
		out.add(f.piece(i))
	}
	return out
}

// block gives lines of the file as they are written, without the space that all of
// them begin with.
func (f *file) block(from, to int) []piece {
	less := 1 << 30
	for _, l := range f.lines[from-1 : to] {
		if l != "" {
			less = min(less, len(l)-len(strings.TrimLeft(l, " ")))
		}
	}
	type mark struct {
		line, col int
		text      string
		piece     piece
	}
	var marks []mark
	for i, w := range f.Words {
		if from <= w.Pos.Line && w.Pos.Line <= to && w.Kind != 'e' {
			marks = append(marks, mark{w.Pos.Line, w.Pos.Col, w.Text, f.piece(i)})
		}
	}
	for _, c := range f.Comments {
		if from <= c.Pos.Line && c.Pos.Line <= to {
			marks = append(marks, mark{c.Pos.Line, c.Pos.Col, c.Text, piece{Text: c.Text, Class: "comment"}})
		}
	}
	slices.SortFunc(marks, func(a, b mark) int { return (a.line-b.line)*1000 + a.col - b.col })
	var out pieces
	line, col := from, 1+less
	for _, m := range marks {
		if m.line > line {
			out.add(piece{Text: strings.Repeat("\n", m.line-line)})
			line, col = m.line, 1+less
		}
		if m.col > col {
			out.add(piece{Text: strings.Repeat(" ", m.col-col)})
		}
		out.add(m.piece)
		col = m.col + len(m.text)
	}
	return out
}

// piece gives a word with what it is. A type or a module is found later, when all
// modules are known.
func (f *file) piece(i int) piece {
	w := f.Words[i]
	p := piece{Text: w.Text}
	switch w.Kind {
	case 'n':
		before := ""
		if i > 0 {
			before = f.Words[i-1].Text
		}
		first, _ := utf8.DecodeRuneInString(w.Text)
		switch {
		case before == ".":
			if of := f.Words[i-2]; of.Kind == 'n' && (i < 3 || f.Words[i-3].Text != ".") && f.uses[of.Text] != "" {
				p.ref = f.uses[of.Text] + "#" + w.Text
			}
			if unicode.IsUpper(first) {
				p.Class = "type"
			}
		case slices.Contains(types, w.Text):
			p.Class = "type"
			p.ref = "#" + w.Text
		case frontend.Reserved(w.Text) || slices.Contains([]string{"extern", "slow", "from", "result"}, w.Text) && before != "(" && before != ",":
			p.Class = "word"
		case unicode.IsUpper(first):
			p.Class = "type"
			p.ref = "#" + w.Text
		case f.Words[i+1].Text == "(" && f.Words[i+1].Pos.Col == w.Pos.Col+len(w.Text):
			p.ref = "#" + w.Text
		}
	case 'd', 'f':
		p.Class = "number"
	case 't', 'w', 'c':
		p.Class = "text"
	}
	return p
}

// types has those whose names are words of the language.
var types = strings.Fields("int bool f64 u8 u16 u32 u64 bytes string char List")

// piece is a part of a program with what it is, and where it is declared.
type piece struct {
	Text  string
	Class string
	To    string // the page and the place of a declaration
	ref   string // module#name, or #name for one of the module at hand or the language
}

// MarshalJSON writes a list without what is missing at its end, for there are many.
func (p piece) MarshalJSON() ([]byte, error) {
	switch {
	case p.To != "":
		return fmt.Appendf(nil, "[%s,%q,%q]", quoted(p.Text), p.Class, p.To), nil
	case p.Class != "":
		return fmt.Appendf(nil, "[%s,%q]", quoted(p.Text), p.Class), nil
	}
	return quoted(p.Text), nil
}

type pieces []piece

// add joins what is alike.
func (ps *pieces) add(p piece) {
	if last := len(*ps) - 1; last >= 0 && p.ref == "" && (*ps)[last].ref == "" && (*ps)[last].Class == p.Class {
		(*ps)[last].Text += p.Text
		return
	}
	*ps = append(*ps, p)
}

// pop takes away the comma behind the last of several lines in brackets.
func (ps *pieces) pop() {
	last := len(*ps) - 1
	(*ps)[last].Text = strings.TrimSuffix((*ps)[last].Text, ",")
}

func plain(ps []piece) string {
	var out strings.Builder
	for _, p := range ps {
		out.WriteString(p.Text)
	}
	return out.String()
}

func isSpec(name string) bool { return path.Base(name) == "spec.sa" }
