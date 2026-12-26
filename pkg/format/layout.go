// Package format gives every file of a package one layout and one order.
//
// The parser says how a file is built: which words begin a line, what stands in
// brackets and what operators join. This package puts the declarations in
// order and writes them again. It changes no word but those that mean the same
// in another form, and it writes a file only if that file still says the same.
package format

import (
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/saru-lang/saru/pkg/frontend"
)

const (
	width = 100 // columns that a line may have
	step  = 4   // columns from a block to the one within it
)

// text is a file that is about to be laid out.
type text struct {
	*frontend.Outline
	words []string      // what is written for each word, "" for a needless one
	space []bool        // whether a space goes ahead of it on a line
	upTo  []int         // the columns that all words before it take, with their spaces
	ahead [][]note      // the comments on lines of their own above it
	after [][]note      // the comment at the end of its line
	tail  [][]note      // comments that end the block of the line that it ends
	blank []bool        // whether an empty line was directly ahead of it
	head  []note        // the comments that the file begins with
	ends  map[int][]int // where the chains end that begin with a word
}

type note struct {
	text  string
	blank bool // whether an empty line was ahead of it
	depth int
}

func newText(o *frontend.Outline) *text {
	n := len(o.Words)
	t := &text{Outline: o, words: make([]string, n), space: make([]bool, n), upTo: make([]int, n+1),
		ahead: make([][]note, n), after: make([][]note, n), tail: make([][]note, n), blank: make([]bool, n), ends: map[int][]int{}}
	for k := range o.Chains {
		t.ends[k[0]] = append(t.ends[k[0]], k[1])
	}
	last := -1
	for i, w := range o.Words {
		if t.upTo[i+1] = t.upTo[i]; w.Needless {
			continue
		}
		t.words[i] = w.Text
		if w.Kind == 'd' && !w.Verbatim {
			t.words[i] = number(w.Text)
		}
		t.space[i] = last >= 0 && spaced(o.Words[last], w)
		t.upTo[i+1] += utf8.RuneCountInString(t.words[i])
		if t.space[i] {
			t.upTo[i+1]++
		}
		last = i
	}
	t.comments()
	return t
}

func number(s string) string {
	if hex, ok := strings.CutPrefix(s, "0x"); ok {
		return "0x" + strings.ToLower(hex)
	}
	if strings.HasPrefix(s, "0o") || strings.HasPrefix(s, "0b") {
		return s
	}
	last := len(s) - 1
	return strings.TrimLeft(s[:last], "0_") + s[last:]
}

// spaced says whether a space goes between two words on a line.
func spaced(a, b frontend.Word) bool {
	sign := func(w frontend.Word, any string) bool { return w.Kind == 's' && strings.Contains(any, w.Text) }
	switch {
	case b.Tight || sign(a, "([{.") || sign(b, ")]},:."):
		return false
	case sign(b, "(["):
		return b.Apart
	}
	return true
}

// comments gives each comment to the word that it stands with.
func (t *text) comments() {
	line := 0 // the last one with something in it
	next := 0
	flush := func(at int) {
		var above []note
		w := t.Words[at]
		for ; next < len(t.Comments) && t.Comments[next].Before == at; next++ {
			c := t.Comments[next]
			if !c.Alone {
				t.after[at-1] = append(t.after[at-1], note{text: c.Text})
			} else {
				above = append(above, note{c.Text, line > 0 && c.Pos.Line > line+1, 0})
			}
			line = c.Pos.Line
		}
		t.blank[at] = w.Pos.Line > line+1
		// What stands further to the right than the line below it belongs to
		// the block above.
		depth, begins := t.Lines[at]
		if w.Kind == 'e' {
			depth, begins = 0, true
		}
		if begins && at > 0 {
			most := t.depthBefore(at)
			for k := next - len(above); k < next; k++ {
				in := (t.Comments[k].Pos.Col - 1 + step - 1) / step
				if in <= depth || most <= depth {
					break
				}
				above[0].depth = min(in, most)
				most = above[0].depth
				t.tail[at-1], above = append(t.tail[at-1], above[0]), above[1:]
			}
		}
		t.ahead[at] = above
		line = max(line, w.Pos.Line)
	}
	for i := range t.Words {
		flush(i)
	}
	// The comments that a file begins with stay there. One that stands directly
	// above a declaration belongs to it.
	own := t.ahead[0]
	keep := len(own)
	if !t.blank[0] && t.Words[0].Text != "use" && t.Words[0].Kind != 'e' {
		for keep--; keep > 0 && !own[keep].blank; keep-- {
		}
	}
	if keep = max(keep, 0); keep > 0 {
		t.head, t.ahead[0], t.blank[0] = own[:keep], own[keep:], false
	}
}

// depthBefore gives how deep the line is that ends ahead of a word.
func (t *text) depthBefore(at int) int {
	for i := at - 1; i >= 0; i-- {
		if d, ok := t.Lines[i]; ok {
			return d
		}
	}
	return 0
}

// span is a row of words that stand together: those from a up to b.
type span struct{ a, b int }

// wide gives the columns that words take on one line, without the space ahead.
func (t *text) wide(s span) int {
	for s.a < s.b && t.words[s.a] == "" {
		s.a++
	}
	if s.a == s.b {
		return 0
	}
	n := t.upTo[s.b] - t.upTo[s.a]
	if t.space[s.a] {
		n--
	}
	return n
}

// broken says that a comment stands within the words, so that they cannot be
// on one line.
func (t *text) broken(s span) bool {
	for i := s.a; i+1 < s.b; i++ {
		if len(t.after[i]) > 0 || len(t.ahead[i+1]) > 0 {
			return true
		}
	}
	return false
}

// page is where a file is written.
type page struct {
	*text
	out  strings.Builder
	line strings.Builder // the line at hand
	col  int
	late []note // comments that go to the end of the line
}

func (p *page) newline(indent int) {
	p.end()
	p.line.WriteString(strings.Repeat(" ", indent))
	p.col = indent
	if len(p.late) > 0 {
		more := p.late
		p.late = nil
		for _, n := range more {
			p.line.WriteString(n.text)
			p.newline(indent)
		}
	}
}

// finish ends the last line of a declaration, a member or a statement.
func (p *page) finish(depth int) {
	p.end()
	for len(p.late) > 0 {
		n := p.late[0]
		p.late = p.late[1:]
		p.remark(n, depth)
	}
}

// remark writes a comment on a line of its own.
func (p *page) remark(n note, depth int) {
	p.out.WriteString(strings.Repeat(" ", depth*step) + n.text + "\n")
}

func (p *page) empty() {
	p.out.WriteByte('\n')
}

// end writes the line at hand with one of the comments that belong to it.
func (p *page) end() {
	l := strings.TrimRight(p.line.String(), " ")
	if len(p.late) > 0 {
		l += "  " + p.late[0].text
		p.late = p.late[1:]
	}
	p.out.WriteString(l + "\n")
	p.line.Reset()
	p.col = 0
}

func (p *page) begun() bool { return strings.TrimLeft(p.line.String(), " ") != "" }

func (p *page) word(i int) {
	for _, n := range p.ahead[i] {
		if p.begun() {
			p.late = append(p.late, n)
			continue
		}
		p.line.WriteString(n.text)
		p.newline(p.col)
	}
	if p.words[i] != "" {
		if p.space[i] && p.begun() {
			p.line.WriteByte(' ')
			p.col++
		}
		p.line.WriteString(p.words[i])
		p.col += utf8.RuneCountInString(p.words[i])
	}
	p.late = append(p.late, p.after[i]...)
}

func (p *page) flat(s span) {
	for i := s.a; i < s.b; i++ {
		p.word(i)
	}
}

// fits says that the words can go on the line at hand, with more columns after
// them.
func (p *page) fits(s span, more int) bool {
	return !p.broken(s) && p.col+1+p.wide(s)+more <= width+p.bare(s)
}

// bare is 1 if no space goes ahead of the words here.
func (p *page) bare(s span) int {
	for i := s.a; i < s.b; i++ {
		if p.words[i] != "" {
			if p.space[i] && p.begun() {
				return 0
			}
			break
		}
	}
	return 1
}

// part is something in a row of words that can go on several lines.
type part struct {
	span
	chain   *frontend.Chain
	bracket *frontend.Bracket
}

// parts lists the largest things in some words that can be broken.
func (t *text) parts(s span) []part {
	var out []part
	for i := s.a; i < s.b; {
		to := 0
		for _, end := range t.ends[i] {
			if end <= s.b {
				to = max(to, end)
			}
		}
		if c := t.Chains[[2]int{i, to}]; c != nil {
			out = append(out, part{span{i, to}, c, nil})
			i = to
			continue
		}
		if b := t.Brackets[i]; b != nil && b.Close < s.b && !t.Words[i].Needless && b.Close > i+1 {
			out = append(out, part{span: span{i, b.Close + 1}, bracket: b})
			i = b.Close + 1
			continue
		}
		i++
	}
	return out
}

// write puts words on the page, on as few lines as the rules allow. The lines
// after the first are indented from indent, what an operator joins by hang, and
// more columns follow the words.
func (p *page) write(s span, indent, hang, more int) {
	if p.fits(s, more) {
		p.flat(s)
		return
	}
	parts := p.parts(s)
	open := p.choose(s, parts, indent, more)
	at := s.a
	for i, q := range parts {
		if !open[i] {
			continue
		}
		p.flat(span{at, q.a})
		rest := 0
		if q.b < s.b {
			rest = p.next(span{q.b, s.b}, parts[i+1:], open[i+1:])
		} else {
			rest = more
		}
		if q.chain != nil {
			p.chain(q, indent, hang, rest)
		} else {
			p.bracket(q.bracket, indent)
		}
		at = q.b
	}
	p.flat(span{at, s.b})
}

// next gives the columns from the start of some words to where they can break.
func (p *page) next(s span, parts []part, open []bool) int {
	for i, q := range parts {
		if open[i] {
			if q.bracket != nil {
				return p.wide(span{s.a, q.a + 1})
			}
			return p.wide(span{s.a, q.a})
		}
	}
	return p.wide(s)
}

// choose says which of the parts are broken. What operators join comes first,
// and then the largest brackets, until each line has room.
func (p *page) choose(s span, parts []part, indent, more int) []bool {
	open := make([]bool, len(parts))
	for i, q := range parts {
		open[i] = p.broken(q.span)
	}
	order := make([]int, len(parts))
	for i := range order {
		order[i] = i
	}
	slices.SortStableFunc(order, func(i, j int) int {
		if a, b := parts[i].chain != nil, parts[j].chain != nil; a != b {
			if a {
				return -1
			}
			return 1
		}
		return p.wide(parts[j].span) - p.wide(parts[i].span)
	})
	over := func() int {
		most, col, at := 0, p.col+1-p.bare(s), s.a
		for i, q := range parts {
			if !open[i] {
				continue
			}
			if q.bracket != nil {
				most = max(most, col+p.wide(span{at, q.a + 1}))
				col, at = indent, q.b-1
			} else {
				most = max(most, col+p.wide(span{at, q.a}))
				col, at = indent, q.b
			}
		}
		return max(0, max(most, col+p.wide(span{at, s.b})+more)-width)
	}
	for _, i := range order {
		if open[i] {
			continue
		}
		was := over()
		if was == 0 {
			break
		}
		if open[i] = true; over() >= was && parts[i].chain == nil {
			open[i] = false // it does not help
		}
	}
	return open
}

// chain writes what operators join, with a line for each operator.
func (p *page) chain(q part, indent, hang, more int) {
	first := span{q.a, q.chain.Breaks[0]}
	if c := p.parts(first); len(c) == 1 && c[0].chain != nil && c[0].span == first {
		p.write(first, indent+step, hang, 0)
	} else {
		p.write(first, indent, step, 0)
	}
	for i, at := range q.chain.Breaks {
		to, rest := q.b, more
		if i+1 < len(q.chain.Breaks) {
			to, rest = q.chain.Breaks[i+1], 0
		}
		p.newline(indent + hang)
		p.write(span{at, to}, indent+hang, step, rest)
	}
}

// bracket writes what stands in brackets: on one line of its own if there is
// room, and with a line for each element otherwise.
func (p *page) bracket(b *frontend.Bracket, indent int) {
	p.word(b.Open)
	in := indent + step
	p.newline(in)
	all := span{b.Open + 1, b.Close}
	if p.fits(all, 0) {
		p.flat(all)
	} else {
		var each []span
		from := all.a
		for _, at := range append(b.Breaks[:len(b.Breaks):len(b.Breaks)], all.b) {
			each = append(each, span{from, at})
			from = at
		}
		row := p.table(each, in)
		for i, s := range each {
			if i > 0 && i%row == 0 {
				p.newline(in)
			}
			p.write(s, in, step, 0)
		}
	}
	if last := p.ahead[b.Close]; len(last) > 0 {
		p.newline(in)
		for i, n := range last {
			if i > 0 {
				p.newline(in)
			}
			p.line.WriteString(n.text)
		}
		p.ahead[b.Close] = nil
	}
	p.newline(indent)
	p.word(b.Close)
}

// table gives how many elements go on a line: one, unless all are numbers.
// Then it is the largest of 2, 4, 8 and so on for which there is room.
func (p *page) table(each []span, indent int) int {
	for _, s := range each {
		if p.broken(span{s.a, min(s.b+1, len(p.Words))}) {
			return 1
		}
		for i := s.a; i < s.b; i++ {
			if w := p.Words[i]; !strings.ContainsRune("dfc", rune(w.Kind)) && w.Text != "," && w.Text != "-" {
				return 1
			}
		}
	}
	row := 1
	for ; row < len(each); row *= 2 {
		for i := 0; i < len(each); i += 2 * row {
			if s := (span{each[i].a, each[min(i+2*row, len(each))-1].b}); indent+p.wide(s) > width {
				return row
			}
		}
	}
	return row
}
