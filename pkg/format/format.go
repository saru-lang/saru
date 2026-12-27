package format

import (
	"cmp"
	"fmt"
	"maps"
	"path"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
)

// File is a file as it should be.
type File struct {
	Name  string
	Text  string
	Moved []Move
	// Lines counts the lines that are written in another way, and First is the
	// first of them.
	Lines, First int
	changed      bool
}

// Changed says whether the file is not yet as it should be.
func (f *File) Changed() bool { return f.changed }

// Move is a declaration that belongs in another place: its line before and
// after, and what it stands below there, if anything.
type Move struct {
	What     string
	From, To int
	Below    string
}

// Renewed gives the files of a directory with what older versions wrote in another way, as
// use std.strings, in its new form.
func Renewed(files map[string]string) map[string]string {
	out := map[string]string{}
	for n, src := range files {
		var beside []string
		for _, other := range slices.Sorted(maps.Keys(files)) {
			if other != n {
				beside = append(beside, files[other])
			}
		}
		out[n] = frontend.Renewed(n, src, beside...)
	}
	return out
}

// Module gives the files of a directory the layout and the order that they
// should have. A file that cannot be read keeps its layout, with a diagnostic.
// What older versions wrote in another way gets its new form.
func Module(files map[string]string) ([]*File, []*core.Diagnostic) {
	return ModuleAs(files, Renewed(files))
}

// ModuleAs does it with renewed for the files in their new form.
func ModuleAs(files, renewed map[string]string) (out []*File, bad []*core.Diagnostic) {
	names := slices.Collect(maps.Keys(files))
	isSpec := func(n string) bool { return path.Base(n) == "spec.sa" }
	slices.SortFunc(names, func(a, b string) int {
		if isSpec(a) != isSpec(b) {
			if isSpec(a) {
				return -1
			}
			return 1
		}
		return cmp.Compare(a, b)
	})
	by := &promises{made: map[string]bool{}}
	read := map[string]*frontend.Outline{} // the files that were read for what spec.sa asks of them
	for _, n := range names {
		if by.spec = isSpec(n); by.spec {
			for _, code := range names {
				if o, d := frontend.Sketch(code, renewed[code]); d == nil && !isSpec(code) {
					newText(o).makes(by.made)
					read[code] = o
				}
			}
		}
		f, asks, d := file(n, files[n], renewed[n], read[n], by)
		if d != nil {
			bad = append(bad, d)
			left := []string{n}
			if isSpec(n) {
				left = names // the others follow its order
			}
			for _, n := range left {
				if renewed[n] != files[n] {
					out = append(out, unread(n, files[n], renewed[n]))
				}
			}
			if isSpec(n) {
				break
			}
			continue
		}
		if isSpec(n) {
			by = asks
		}
		out = append(out, f)
	}
	return out, bad
}

// unread gives a file that cannot be read, or whose order nobody knows, only its new forms.
func unread(name, src, renewed string) *File {
	f := &File{Name: name, Text: renewed, changed: true}
	f.Lines, f.First = lines(src, renewed)
	return f
}

// rounds is how often a file is written until nothing changes. Once is enough
// unless comments stand where no line can begin.
const rounds = 5

// file writes the file src, whose text with new forms is renewed. first is the
// outline of that, or nil.
func file(name, src, renewed string, first *frontend.Outline, by *promises) (*File, *promises, *core.Diagnostic) {
	if first == nil {
		var d *core.Diagnostic
		if first, d = frontend.Sketch(name, renewed); d != nil {
			return nil, nil, d
		}
	}
	fail := func(line int, what string) (*File, *promises, *core.Diagnostic) {
		return nil, nil, &core.Diagnostic{Pos: core.Pos{File: name, Line: line, Col: 1}, Code: "internal",
			Message: "this is a mistake of saru fmt and not of the file, which stays as it is: " + what}
	}
	at, last := renewed, first
	var asks *promises
	for i := 0; ; i++ {
		var next string
		next, asks = written(last, by)
		if next == at {
			break
		}
		if i == rounds {
			return fail(differs(at, next), "its layout does not settle")
		}
		o, d := frontend.Sketch(name, next)
		if d != nil {
			return fail(1, "the new text cannot be read: "+d.Error())
		}
		at, last = next, o
	}
	if last != first && !slices.Equal(first.Tree(), last.Tree()) {
		return fail(1, "the new text means something else")
	}
	if !slices.Equal(remarks(first), remarks(last)) {
		return fail(1, "the new text has other comments")
	}
	f := &File{Name: name, Text: at, changed: at != src}
	if f.changed {
		f.Moved = moves(first, last)
		f.Lines, f.First = lines(src, at)
	}
	return f, asks, nil
}

func remarks(o *frontend.Outline) []string {
	var out []string
	for _, c := range o.Comments {
		out = append(out, c.Text)
	}
	slices.Sort(out)
	return out
}

// differs gives the first line that is not the same in two texts.
func differs(a, b string) int {
	as, bs := strings.Split(a, "\n"), strings.Split(b, "\n")
	for i := range as {
		if i >= len(bs) || as[i] != bs[i] {
			return i + 1
		}
	}
	return len(as)
}

// lines counts the lines of a that b does not have, wherever they stand.
func lines(a, b string) (n, first int) {
	left := map[string]int{}
	for l := range strings.SplitSeq(b, "\n") {
		left[l]++
	}
	for i, l := range strings.Split(a, "\n") {
		if left[l]--; left[l] < 0 {
			if n++; first == 0 {
				first = i + 1
			}
		}
	}
	if first == 0 {
		first = differs(a, b)
	}
	return n, first
}

// written gives the text of a file with its declarations in order.
func written(o *frontend.Outline, by *promises) (string, *promises) {
	t := newText(o)
	ds, asks := t.sorted(t.declarations(), by)
	p := &page{text: t}
	for i, n := range t.head {
		if n.blank && i > 0 {
			p.empty()
		}
		p.remark(n, 0)
	}
	if len(t.head) > 0 && len(ds) > 0 {
		p.empty()
	}
	for i, d := range ds {
		if i > 0 && t.apart(ds[i-1], d) {
			p.empty()
		}
		p.declaration(d)
	}
	for i, n := range t.ahead[len(t.Words)-1] {
		if i == 0 && len(ds) > 0 || n.blank && i > 0 {
			p.empty()
		}
		p.remark(n, 0)
	}
	return p.out.String(), asks
}

// gap says whether the author left a line empty ahead of a line.
func (t *text) gap(at int) bool {
	if len(t.ahead[at]) > 0 {
		return t.ahead[at][0].blank
	}
	return t.blank[at]
}

// apart says whether an empty line goes between two declarations. The author
// groups lines of one kind, such as constants, fields and impls that run what
// spec.sa says, by empty lines.
func (t *text) apart(a, b *declaration) bool {
	kind := func(d *declaration) int {
		switch {
		case d.is("use"):
			return 1
		case d.is("const"):
			return 2
		case d.is("field"):
			return 3
		case d.is("represents", "invariant"):
			return 4
		case strings.Contains(d.name, ".") && !t.block(d):
			return 5
		case d.is("impl") && !t.block(d):
			return 6
		}
		return 0
	}
	switch k := kind(a); {
	case k == 0 || k != kind(b):
		return true
	case b.was == a.was+1:
		return t.gap(b.a)
	default:
		return len(t.ahead[b.a]) > 0
	}
}

// block says that a declaration has more than one line.
func (t *text) block(d *declaration) bool {
	for i := d.a + 1; i < d.b; i++ {
		if _, begins := t.Lines[i]; begins {
			return true
		}
	}
	return false
}

func (p *page) declaration(d *declaration) {
	to := d.b
	if len(d.members) > 0 {
		to = d.b
		for _, m := range d.members {
			to = min(to, m.a)
		}
	}
	p.lines(span{d.a, to})
	for i, m := range d.members {
		if i > 0 && p.apart(d.members[i-1], m) {
			p.empty()
		}
		p.lines(m.span)
	}
}

// beside says that the block which begins with the word b stays behind the
// colon, on the line that begins with a.
func (p *page) beside(a, b, end int) bool {
	if !p.Beside[b] {
		return false
	}
	to := b + 1
	for ; to < end; to++ {
		if _, begins := p.Lines[to]; begins {
			break
		}
	}
	all := span{a, to}
	return !p.broken(all) && p.Lines[a]*step+p.wide(all) <= width
}

// lines writes some whole lines of the file.
func (p *page) lines(s span) {
	for a := s.a; a < s.b; {
		b := a + 1
		for ; b < s.b; b++ {
			if _, begins := p.Lines[b]; begins && !p.beside(a, b, s.b) {
				break
			}
		}
		depth, hang := p.Lines[a], step
		if next, begins := p.Lines[b]; begins && next > depth {
			hang = 2 * step // so that the block stands out
		}
		w := p.Words[a].Text
		first := a == s.a || depth > p.depthBefore(a) || w == "else" || w == "elif"
		if !first && p.gap(a) {
			p.empty()
		}
		for i, n := range p.ahead[a] {
			if i > 0 && n.blank {
				p.empty()
			}
			p.remark(n, depth)
		}
		if len(p.ahead[a]) > 0 && p.blank[a] && w != "else" && w != "elif" {
			p.empty()
		}
		p.ahead[a] = nil
		p.line.WriteString(strings.Repeat(" ", depth*step))
		p.col = depth * step
		p.write(span{a, b}, depth*step, hang, 0)
		p.finish(depth)
		for _, n := range p.tail[b-1] {
			if n.blank {
				p.empty()
			}
			p.remark(n, n.depth)
		}
		a = b
	}
}

// moves lists the declarations that stand in another place in b than in a. Of
// all ways to get from one order to the other it takes one that moves the
// fewest.
func moves(a, b *frontend.Outline) []Move {
	type place struct {
		*declaration
		line int
	}
	list := func(o *frontend.Outline) (out []place, at map[string]int) {
		at = map[string]int{}
		count := map[string]int{}
		var add func(ds []*declaration)
		t := newText(o)
		add = func(ds []*declaration) {
			for _, d := range ds {
				if d.is("field", "represents", "invariant") {
					continue
				}
				count[d.shown()]++
				at[fmt.Sprint(count[d.shown()], " ", d.shown())] = len(out)
				out = append(out, place{d, o.Words[d.a].Pos.Line})
				add(d.members)
			}
		}
		add(t.declarations())
		return out, at
	}
	from, was := list(a)
	to, is := list(b)
	// before[i] is the place in a of the declaration at i in b.
	before := make([]int, len(to))
	for k, i := range is {
		before[i] = was[k]
	}
	// The longest row of declarations that stay in order does not move.
	best, prev := make([]int, len(to)), make([]int, len(to))
	end := -1
	for i := range to {
		best[i], prev[i] = 1, -1
		for j := range i {
			if before[j] < before[i] && best[j]+1 > best[i] {
				best[i], prev[i] = best[j]+1, j
			}
		}
		if end < 0 || best[i] > best[end] {
			end = i
		}
	}
	stays := make([]bool, len(to))
	for i := end; i >= 0; i = prev[i] {
		stays[i] = true
	}
	var out []Move
	for i, d := range to {
		if stays[i] {
			continue
		}
		m := Move{What: d.shown(), From: from[before[i]].line, To: d.line}
		if i > 0 {
			m.Below = to[i-1].shown()
		}
		out = append(out, m)
	}
	return out
}
