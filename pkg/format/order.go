package format

import (
	"cmp"
	"maps"
	"slices"
	"strings"
)

// declaration is something at the start of a line, or a member of a type, with
// the lines that belong to it.
type declaration struct {
	span
	word    string // what it is: use, const, type, storage, fn, impl, proof, lemma, law and so on
	name    string
	public  bool // whether pub stands before it
	members []*declaration
	was     int // its place in the file
}

// shown is how a message calls it.
func (d *declaration) shown() string {
	return strings.TrimSpace(strings.TrimSuffix(d.word, " of a type") + " " + d.name)
}

func (d *declaration) is(words ...string) bool { return slices.Contains(words, d.word) }

// declarations lists what a file declares.
func (t *text) declarations() []*declaration {
	out := t.within(span{0, len(t.Words) - 1}, 0)
	for _, d := range out {
		if d.is("type", storage, "interface") {
			d.members = t.within(d.span, 1)
			for _, m := range d.members {
				m.name = d.name + "." + m.name
			}
		}
	}
	return out
}

// storage is the word for the impl of a type.
const storage = "impl of a type"

// stores says whether the impl whose name is at this place is that of a type.
func (t *text) stores(at int) bool {
	at++
	if b := t.Brackets[at]; b != nil && t.Words[at].Text == "[" {
		at = b.Close + 1
	}
	return at >= len(t.Words) || t.Words[at].Text != "("
}

func (t *text) within(s span, depth int) []*declaration {
	var out []*declaration
	for i := s.a; i < s.b; i++ {
		if at, begins := t.Lines[i]; !begins || at != depth {
			continue
		}
		if len(out) > 0 {
			out[len(out)-1].b = i
		}
		d := &declaration{span: span{i, s.b}, was: len(out)}
		out = append(out, d)
		at := i
		word := func() string { return t.Words[min(at, len(t.Words)-1)].Text }
		if d.public = word() == "pub"; d.public {
			at++
		}
		if d.word = word(); d.word == "extern" {
			if at++; word() == "slow" {
				at++
			}
			d.word = word()
		} else if d.word == "opaque" {
			at++
			d.word = word()
		}
		if at++; d.word == "ghost" && word() == "fn" {
			at++
			d.word = "fn"
		} else if depth > 0 && !d.is("fn", "impl", "proof", "lemma", "law", "invariant", "represents", "ghost") {
			d.word = "field"
			at--
		} else if d.word == "ghost" {
			d.word = "field"
		} else if depth == 0 && d.word == "impl" && t.stores(at) {
			d.word = storage
		}
		if d.is("invariant", "represents") {
			continue
		}
		for d.name = word(); at+2 < len(t.Words) && (t.Words[at+1].Text == "." || t.Words[at+1].Text == "::"); {
			at += 2
			d.name += t.Words[at-1].Text + word()
		}
	}
	return out
}

// mentions lists the names that a declaration speaks of, but for its own
// parameters and variables, in the order in which it does.
func (t *text) mentions(d *declaration) []string {
	var out []string
	from := d.a
	for _, m := range d.members {
		if m.is("fn", "impl", "proof", "lemma", "law") {
			out = append(out, t.spoken(span{from, m.a})...)
			from = m.a
		}
	}
	return append(out, t.spoken(span{from, d.b})...)
}

// spoken does this for a function, whose names mean nothing outside of it.
func (t *text) spoken(s span) []string {
	text := func(i int) string {
		if i < 0 || i >= len(t.Words) {
			return ""
		}
		return t.Words[i].Text
	}
	own, functions := map[string]bool{}, map[string]bool{}
	for i := s.a; i < s.b; i++ {
		if t.Words[i].Declares {
			own[text(i)] = true
			if text(i+1) == ":" && text(i+2) == "fn" {
				functions[text(i)] = true
			}
		}
	}
	var out []string
	for i := s.a; i < s.b; i++ {
		w := t.Words[i]
		if w.Kind != 'n' || w.Declares || i > 0 && text(i-1) == "." {
			continue
		}
		if own[w.Text] && (functions[w.Text] || !t.called(i)) || text(i+1) == "=" {
			continue
		}
		out = append(out, w.Text)
	}
	return out
}

// called says that a name stands ahead of arguments.
func (t *text) called(i int) bool {
	if b := t.Brackets[i+1]; b != nil && t.Words[i+1].Text == "[" {
		i = b.Close
	}
	b := t.Brackets[i+1]
	return b != nil && t.Words[i+1].Text == "(" && !t.Words[i+1].Apart
}

// promises is what spec.sa says of the order of the other files.
type promises struct {
	spec bool              // whether the file at hand is spec.sa itself, which nothing but made is known of
	made map[string]bool   // the functions of which the other files have an impl, and whether with pub
	at   map[string]int    // the place of each fn, type and law, and of each method
	host map[string]string // the declaration that each law stands below, if any
}

// sorted gives the declarations of a file in their order. That of spec.sa,
// comes with what is asked of the other files. Where no rule
// says what comes first, the author does.
func (t *text) sorted(ds []*declaration, by *promises) ([]*declaration, *promises) {
	s := &sorter{text: t, by: by, named: map[string]*declaration{}, placed: map[*declaration]bool{}, helps: map[*declaration]bool{},
		laws: map[*declaration][]*declaration{}, host: map[*declaration]*declaration{}, spoken: map[*declaration][]string{}}
	if twice(ds) {
		s.out = ds
	} else {
		s.sort(ds)
	}
	if by.spec {
		by = promised(s.out, s.host)
	}
	for _, d := range s.out {
		s.members(d, by)
	}
	return s.out, by
}

// twice says that a name is declared twice. Nothing says then which of the two something is about,
// so they stay where they are until one of them is gone, which check asks for.
func twice(ds []*declaration) bool {
	seen := map[string]bool{}
	for _, d := range ds {
		if d.is("fn", "law", "proof", "lemma") {
			if seen[d.name] {
				return true
			}
			seen[d.name] = true
		}
	}
	return false
}

// members sorts what a type or a struct has: how it is stored, what is always
// true of it, the methods that spec.sa lists in its order, and the others.
func (s *sorter) members(d *declaration, by *promises) {
	if d.is("interface") {
		return
	}
	rank := func(m *declaration) int {
		switch at, ok := by.at[m.name]; {
		case m.is("field"):
			return -2
		case m.is("represents", "invariant"):
			return -1
		case ok && !m.is("proof", "lemma"):
			return at
		}
		return nowhere
	}
	slices.SortStableFunc(d.members, func(a, b *declaration) int { return cmp.Compare(rank(a), rank(b)) })
}

// nowhere is the place of what spec.sa does not declare.
const nowhere = 1 << 30

type sorter struct {
	*text
	by     *promises
	named  map[string]*declaration
	helps  map[*declaration]bool // what stands below its first use
	placed map[*declaration]bool
	laws   map[*declaration][]*declaration // what stands directly below each
	host   map[*declaration]*declaration   // the last declaration that each law mentions
	spoken map[*declaration][]string       // what each mentions
	out    []*declaration
}

func (s *sorter) sort(ds []*declaration) {
	pick := func(words ...string) (out []*declaration) {
		for _, d := range ds {
			if d.is(words...) {
				out = append(out, d)
			}
		}
		return out
	}
	uses := pick("use")
	slices.SortStableFunc(uses, func(a, b *declaration) int {
		return slices.Compare(strings.Split(a.name, "::"), strings.Split(b.name, "::"))
	})
	s.out = append(uses, pick("const")...)
	types := pick("type", storage, "interface")
	for _, d := range ds {
		if d.is("fn", "law", "proof", "lemma", "type", storage, "interface") {
			s.named[d.name] = d
		}
	}
	if !s.by.spec {
		s.code(types, pick("impl", "fn", "proof", "lemma"))
		return
	}
	for _, d := range types {
		for _, n := range s.cases(d) {
			s.named[n] = d
		}
	}
	fns := pick("fn")
	// Where nothing is for others, as in a program, all functions are alike.
	exports := slices.ContainsFunc(ds, func(d *declaration) bool { return d.public }) || slices.Contains(slices.Collect(maps.Values(s.by.made)), true)
	for _, d := range fns {
		used := slices.ContainsFunc(slices.Concat(types, fns), func(u *declaration) bool { return u != d && slices.Contains(s.mentions(u), d.name) })
		_, done := s.by.made[d.name]
		s.helps[d] = exports && used && !d.public && !done
	}
	// Without the laws, first, to know what the last is that each mentions.
	start := len(s.out)
	s.place(types)
	s.place(slices.DeleteFunc(slices.Clone(fns), func(d *declaration) bool { return s.helps[d] }))
	at := map[*declaration]int{}
	for i, d := range s.out {
		at[d] = i
	}
	free := len(s.out)
	laws := pick("law")
	for _, l := range laws {
		at[l] = free
		for _, n := range s.mentions(l) {
			if d := s.named[n]; d != nil && s.placed[d] && (s.host[l] == nil || at[d] > at[s.host[l]]) {
				s.host[l], at[l] = d, at[d]
			}
		}
		if h := s.host[l]; h != nil {
			s.laws[h] = append(s.laws[h], l)
		}
	}
	s.out, s.placed = s.out[:start], map[*declaration]bool{}
	s.place(types)
	s.place(slices.DeleteFunc(slices.Clone(fns), func(d *declaration) bool { return s.helps[d] }))
	s.place(slices.DeleteFunc(laws, func(l *declaration) bool { return s.host[l] != nil }))
	s.place(fns)
}

// code sorts a file that is not spec.sa, whose order it follows.
func (s *sorter) code(types, rest []*declaration) {
	rank := func(d *declaration) int {
		if at, ok := s.by.at[d.name]; ok && !d.is("fn", "type", "interface") {
			return at
		}
		return nowhere
	}
	follow := func(ds []*declaration) {
		slices.SortStableFunc(ds, func(a, b *declaration) int { return cmp.Compare(rank(a), rank(b)) })
	}
	follow(types)
	follow(rest)
	code := map[string]*declaration{}
	for _, d := range slices.Concat(types, rest) {
		if d.is(storage, "impl") {
			code[d.name] = d
		}
	}
	for _, d := range rest {
		if s.helps[d] = rank(d) == nowhere && d.word != "impl"; s.helps[d] {
			continue
		}
		if h := code[s.by.host[d.name]]; h != nil && d.is("proof") {
			s.laws[h] = append(s.laws[h], d)
		}
	}
	under := map[*declaration]bool{}
	for _, l := range s.laws {
		for _, d := range l {
			under[d] = true
		}
	}
	s.place(types)
	s.place(slices.DeleteFunc(slices.Clone(rest), func(d *declaration) bool { return s.helps[d] || under[d] }))
	// What nothing in this file uses stands at its end, with what it uses below
	// it.
	used := map[*declaration]bool{}
	for _, d := range rest {
		for _, n := range s.mentions(d) {
			if u := s.named[n]; u != nil && u != d {
				used[u] = true
			}
		}
	}
	s.place(slices.DeleteFunc(slices.Clone(rest), func(d *declaration) bool { return used[d] }))
	s.place(rest)
}

func (s *sorter) mentions(d *declaration) []string {
	if s.spoken[d] == nil {
		s.spoken[d] = s.text.mentions(d)
	}
	return s.spoken[d]
}

// place puts declarations at the end of the file, each with its laws or proofs
// below it, and then with the helpers that it is the first to use.
func (s *sorter) place(ds []*declaration) {
	for _, d := range ds {
		if s.placed[d] {
			continue
		}
		s.placed[d] = true
		s.below(d)
	}
}

func (s *sorter) below(d *declaration) {
	s.out = append(s.out, d)
	var mine []*declaration
	for _, n := range s.mentions(d) {
		if h := s.named[n]; h != nil && s.helps[h] && !s.placed[h] {
			s.placed[h] = true
			mine = append(mine, h)
		}
	}
	s.place(s.laws[d])
	for _, h := range mine {
		s.below(h)
	}
}

// cases lists the constructors of a type.
func (t *text) cases(d *declaration) []string {
	var out []string
	for i := d.a; i < d.b; i++ {
		if _, begins := t.Lines[i]; begins && i > d.a {
			break
		}
		if s := t.Words[i-min(i, 1)].Text; t.Words[i].Declares && (s == "=" || s == "|") {
			out = append(out, t.Words[i].Text)
		}
	}
	return out
}

// makes notes the functions that a file has an impl of.
func (t *text) makes(made map[string]bool) {
	for _, d := range t.declarations() {
		if d.is("impl") {
			made[d.name] = d.public
		}
	}
}

// promised says what spec.sa asks of the other files, from its declarations in
// order and what each law stands below.
func promised(ds []*declaration, host map[*declaration]*declaration) *promises {
	p := &promises{at: map[string]int{}, host: map[string]string{}}
	for _, d := range ds {
		p.at[d.name] = len(p.at)
		for _, m := range d.members {
			p.at[m.name] = len(p.at)
		}
		if h := host[d]; h != nil {
			p.host[d.name] = h.name
		}
	}
	return p
}
