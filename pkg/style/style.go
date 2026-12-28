// Package style finds what makes a program harder to read or slower than it has to be, as
// far as its text shows it. Each rule leaves out what is all right though it looks alike, so
// that what a hint says is nearly always worth doing.
package style

import (
	"fmt"
	"maps"
	"path"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
)

// Hint says what is hard to read or slow in one place, and what to do about it.
type Hint struct {
	Pos  core.Pos `json:"position"`
	Rule Rule     `json:"rule"`
	Text string   `json:"text"`
}

// String is the line that a check has for it.
func (h Hint) String() string {
	kind := "style"
	if h.Rule == Slowness {
		kind = "slow"
	}
	return fmt.Sprintf("%s:%d: %s: %s", h.Pos.File, h.Pos.Line, kind, h.Text)
}

// Rule is the short name of what a hint is about.
type Rule string

const (
	Underscore Rule = "underscore" // a name ends with _
	Letter     Rule = "letter"     // a name is one letter that says nothing
	Long       Rule = "long"       // a function has more than mostLines
	Deep       Rule = "deep"       // more than mostLevels within each other
	Choice     Rule = "choice"     // a if c else b between more than two, or over lines
	Slowness   Rule = "slow"       // far more steps than it takes, as Slow finds them
)

const (
	mostLines  = 40
	mostLevels = 4
	// enough is how many lines of one kind in a row are a table or a calculation.
	// Neither gets easier to follow in parts, so it counts as one line.
	enough = 12
)

// Module gives the hints for the files of a directory. It leaves out a file that cannot be
// read, of which a check says more.
func Module(files map[string]string) (out []Hint) {
	for _, name := range slices.Sorted(maps.Keys(files)) {
		o, d := frontend.Sketch(name, files[name])
		if d != nil {
			continue
		}
		f := &file{Outline: o, promises: path.Base(name) == "spec.sa", unclear: map[int]bool{}}
		for words, c := range o.Chains {
			if c.Chosen && (len(c.Breaks) > 2 || o.Words[words[0]].Pos.Line != o.Words[words[1]-1].Pos.Line) {
				f.unclear[words[0]] = true
			}
		}
		for _, l := range f.lines() {
			f.declaration(l)
		}
		slices.SortStableFunc(f.hints, func(a, b Hint) int { return a.Pos.Line - b.Pos.Line })
		out = append(out, f.hints...)
	}
	return out
}

type file struct {
	*frontend.Outline
	promises bool         // whether it is the file with the promises
	unclear  map[int]bool // the words that begin a choice between more than two, or over lines
	hints    []Hint
}

// line is a declaration or a statement: its words, and what stands in the block below it.
type line struct {
	from, to int
	block    []*line
}

// lines gives the declarations of the file.
func (f *file) lines() (out []*line) {
	starts := slices.Sorted(maps.Keys(f.Lines))
	var above []*line // the last line of each depth
	for i, at := range starts {
		l := &line{from: at, to: len(f.Words) - 1}
		if i+1 < len(starts) {
			l.to = starts[i+1]
		}
		depth := min(f.Lines[at], len(above))
		if above = above[:depth]; depth == 0 {
			out = append(out, l)
		} else {
			above[depth-1].block = append(above[depth-1].block, l)
		}
		above = append(above, l)
	}
	return out
}

func (f *file) say(at int, rule Rule, text string, more ...any) {
	f.hints = append(f.hints, Hint{f.Words[at].Pos, rule, fmt.Sprintf(text, more...)})
}

// word gives a word of a line, or "" behind its end.
func (f *file) word(l *line, i int) string {
	if l.from+i >= l.to {
		return ""
	}
	return f.Words[l.from+i].Text
}

func (f *file) declaration(l *line) {
	i := 0
	for slices.Contains([]string{"pub", "opaque", "extern", "slow", "ghost"}, f.word(l, i)) {
		i++
	}
	word, name := f.word(l, i), f.word(l, i+1)
	takes := i + 2 // where the parameters begin, if these are no type parameters
	if b := f.Brackets[l.from+takes]; b != nil && f.word(l, takes) == "[" {
		takes = b.Close + 1 - l.from
	}
	if named := word == "fn" || word == "impl" || word == "proof" || word == "lemma" || word == "law"; !named || f.word(l, takes) != "(" {
		// A type, or its impl, has functions within it.
		f.underscores(&line{from: l.from, to: l.to})
		for _, in := range l.block {
			f.declaration(in)
		}
		return
	}
	f.underscores(l)
	if word == "fn" && f.promises {
		f.letters(l, name, true)
	}
	if (word == "fn" || word == "impl") && !f.promises && len(l.block) > 0 {
		f.long(l, name)
		f.deep(l, name)
		f.letters(l, name, word == "fn")
		f.choices(l)
	}
}

// each visits a line and all within it that is code and no part of a promise or a proof.
func (f *file) each(l *line, visit func(l *line)) {
	if f.proves(l) {
		return
	}
	visit(l)
	for _, in := range l.block {
		f.each(in, visit)
	}
}

func (f *file) proves(l *line) bool {
	return slices.Contains([]string{"require", "ensure", "invariant", "decreases", "assert", "proof", "ghost"}, f.word(l, 0))
}

// underscores looks at promises and proofs as well.
func (f *file) underscores(l *line) {
	seen := map[string]bool{}
	var look func(l *line)
	look = func(l *line) {
		for i := l.from; i < l.to; i++ {
			if w := f.Words[i]; w.Declares && len(w.Text) > 1 && strings.HasSuffix(w.Text, "_") && !seen[w.Text] {
				seen[w.Text] = true
				f.say(i, Underscore, "%s ends with _; find another word that says what it is", w.Text)
			}
		}
		for _, in := range l.block {
			look(in)
		}
	}
	look(l)
}

func (f *file) long(l *line, name string) {
	if n := f.length(l.block); n > mostLines {
		f.say(l.from, Long, "%s has %d lines of code, more than %d; move a part that does one thing into a function of its own", name, n, mostLines)
	}
}

// length counts the lines of code of a block.
func (f *file) length(block []*line) (n int) {
	run, was := 0, 0
	end := func() {
		if run >= enough {
			run = 1
		}
		n, run = n+run, 0
	}
	for _, l := range block {
		if f.proves(l) {
			continue
		}
		kind := 0
		if f.assigns(l) {
			kind = 1
		} else if f.chooses(l) {
			kind = 2
		}
		if kind == 0 || kind != was {
			end()
		}
		was = kind
		run += f.own(l) + f.length(l.block)
		if kind == 0 {
			n, run = n+run, 0
		}
	}
	end()
	return n
}

// assigns says that a line gives a name or an element a value, as each step of a
// calculation does.
func (f *file) assigns(l *line) bool {
	if len(l.block) > 0 {
		return false
	}
	for i := l.from; i < l.to; i++ {
		if b := f.Brackets[i]; b != nil {
			i = b.Close
		} else if w := f.Words[i].Text; w == "=" || strings.HasSuffix(w, "=") && slices.Contains(operators, w) {
			return true
		}
	}
	return false
}

// chooses says that an if or a match does no more than to choose one of many simple steps,
// as a table does: what is given back, or one call.
func (f *file) chooses(l *line) bool {
	if !slices.Contains([]string{"if", "elif", "else", "match", "case"}, f.word(l, 0)) {
		return false
	}
	steps := 0
	for _, in := range l.block {
		if f.proves(in) || f.word(in, 0) == "return" || f.chooses(in) {
			continue
		}
		if steps++; len(in.block) > 0 {
			return false
		}
	}
	return steps < 2
}

// own counts the lines that a statement takes without its block. A list that is written
// out is a table.
func (f *file) own(l *line) int {
	n := f.Words[l.to-1].Pos.Line - f.Words[l.from].Pos.Line + 1
	for i := l.from; i < l.to; i++ {
		if b := f.Brackets[i]; b != nil && f.Words[i].Text == "[" && f.Words[i].Apart && b.Close < l.to {
			n -= f.Words[b.Close].Pos.Line - f.Words[i].Pos.Line
			i = b.Close
		}
	}
	if f.Beside[l.from] {
		n-- // it stands behind the colon of another line
	}
	return n
}

func (f *file) deep(l *line, name string) {
	at := 0
	var look func(l *line, level int)
	look = func(l *line, level int) {
		if at > 0 || f.proves(l) {
			return
		}
		if len(l.block) > 0 && f.word(l, 0) != "case" { // a match and its cases are one level
			if level++; level > mostLevels {
				at = l.from
				return
			}
		}
		for _, in := range l.block {
			look(in, level)
		}
	}
	for _, in := range l.block {
		if !f.chooses(in) { // which is a table, however it is searched
			look(in, 0)
		}
	}
	if at > 0 {
		f.say(at, Deep, "more than %d levels within each other in %s; leave early with return or continue, or move the inner part into a function of its own", mostLevels, name)
	}
}

// letters finds names of one letter. Good ones are i and j for places, n for a count, those
// of a calculation, two things of one kind, as a and b, coordinates, and s for the text or
// the bytes that a function is given, as in trim(s), where no word says more. The
// parameters of an impl are those of its promise, so they are looked at there, and there
// nothing else is. given says whether they are at hand.
func (f *file) letters(l *line, name string, given bool) {
	head := l
	at, good := map[string]int{}, map[string]bool{"i": true, "j": true, "n": true, "_": true}
	f.each(l, func(l *line) {
		for i := l.from; i < l.to; i++ {
			w := f.Words[i]
			if w.Kind != 'n' || len(w.Text) > 1 || w.Text < "a" || w.Verbatim || i > l.from && f.Words[i-1].Text == "." {
				continue // no variable, or one of a nameless function
			}
			if _, known := at[w.Text]; w.Declares && !known && !f.plain(i, l) && (l == head && given || l != head && !f.promises) {
				at[w.Text] = i
			}
			good[w.Text] = good[w.Text] || f.computes(i, l)
		}
	})
	if slices.ContainsFunc(f.Words[l.from:l.to], func(w frontend.Word) bool { return w.Text == "self" }) {
		good["b"] = true // beside self, as a and b are beside each other
	}
	for _, group := range []string{"ab", "xyzt"} {
		_, one := at[group[:1]]
		if _, two := at[group[1:2]]; one && two {
			for _, w := range group {
				good[string(w)] = true
			}
		}
	}
	bad := slices.DeleteFunc(slices.Collect(maps.Keys(at)), func(w string) bool { return good[w] })
	if len(bad) == 0 {
		return
	}
	slices.SortFunc(bad, func(a, b string) int { return at[a] - at[b] })
	what, how := "the name "+bad[0], "a word"
	if last := len(bad) - 1; last > 0 {
		what, how = "the names "+strings.Join(bad[:last], ", ")+" and "+bad[last], "words"
	}
	f.say(at[bad[0]], Letter, "%s in %s: one letter does not say what it is; write %s", what, name, how)
}

// plain says that nothing more is to be said of what gets a name here: any element of xs,
// a value of any type T, a text s that the function is given, one of two parameters of the
// same type, what a list in one line is made of, or what only proofs have.
func (f *file) plain(i int, l *line) bool {
	before := ""
	if i > l.from {
		before = f.Words[i-1].Text
	}
	if before == "ghost" || before == "for" && i-1 > l.from || f.Words[i+1].Text == "in" && f.Words[i+2].Text == f.Words[i].Text+"s" {
		return true
	}
	if f.Words[i+1].Text != ":" || i+4 >= len(f.Words) {
		return false
	}
	kind := i + 2
	for slices.Contains([]string{"view", "move", "List", "["}, f.Words[kind].Text) {
		kind++
	}
	t := f.Words[kind].Text
	if len(t) == 1 && t < "a" {
		return true
	}
	if given := f.word(l, 0); f.Words[i].Text == "s" && before != "mut" && (given == "fn" || given == "impl" || given == "pub") &&
		(t == "string" || t == "bytes") && f.Words[kind-1].Text != "[" {
		return true
	}
	end := i + 2
	for end < l.to && !slices.Contains([]string{",", ")", "="}, f.Words[end].Text) {
		end++
	}
	return f.alike(i, end+1, end-i, l) || f.alike(i, i-1-(end-i), end-i, l)
}

// alike says that another name of one letter has the same type: at a, and at b, each with
// so many words.
func (f *file) alike(a, b, words int, l *line) bool {
	if b <= l.from || b+words > l.to || !f.Words[b].Declares || len(f.Words[b].Text) != 1 {
		return false
	}
	for k := 1; k < words; k++ {
		if f.Words[a+k].Text != f.Words[b+k].Text {
			return false
		}
	}
	end := f.Words[b+words].Text
	return end == "," || end == ")"
}

var operators = []string{"+", "-", "*", "/", "//", "%", "&", "|", "^", "<<", ">>", "+=", "-=", "*=", "//=", "%="}

// computes says that what a word names, or a part of that, stands beside an operator.
func (f *file) computes(i int, l *line) bool {
	if i > l.from && slices.Contains(operators, f.Words[i-1].Text) {
		return true
	}
	end := i + 1
	for end < l.to {
		if b := f.Brackets[end]; b != nil && f.Words[end].Text == "[" && !f.Words[end].Apart {
			end = b.Close + 1
		} else if f.Words[end].Text == "." {
			end += 2
		} else {
			break
		}
	}
	return end < l.to && slices.Contains(operators, f.Words[end].Text)
}

func (f *file) choices(l *line) {
	f.each(l, func(l *line) {
		for i := l.from; i < l.to; i++ {
			if f.unclear[i] {
				f.say(i, Choice, "a if c else b is for two values on one line; write if or match")
				return
			}
		}
	})
}
