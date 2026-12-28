package main

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// Module is what a module of the standard library offers.
type Module struct {
	Name string `json:"name"` // as a use line has it, without std
	// Type is the type of the language whose methods these are, which need no use line.
	Type string `json:"type,omitempty"`
	// Purpose is what the module is for, in one line.
	Purpose string `json:"purpose"`
	Doc     string `json:"doc"`
	File    string `json:"file"`
	// Items are in the order of spec.sa.
	Items []*Item `json:"items"`
}

// Item is something that has a name which other modules can use.
type Item struct {
	ID   string `json:"id"`   // its place on the page
	Name string `json:"name"` // without its type
	Of   string `json:"of,omitempty"`
	Kind string `json:"kind"`
	// Proof says that only promises and proofs can use it.
	Proof bool   `json:"proof,omitempty"`
	Doc   string `json:"doc,omitempty"`
	Line  int    `json:"line"`
	// Sig is the declaration on one line, as the promise has it.
	Sig []piece `json:"sig"`
	// Code is the same for code, if the impl takes or gives something else.
	Code     []piece `json:"code,omitempty"`
	Promises []piece `json:"promises,omitempty"`
	Body     []piece `json:"body,omitempty"`
	Gives    []piece `json:"gives,omitempty"`
	Members  []*Item `json:"members,omitempty"`
}

const (
	aFunction = "function"
	aMethod   = "method"
	aType     = "type"
	anInterf  = "interface"
	aConstant = "constant"
	aCase     = "case"
	aField    = "field"
	aLaw      = "law"
	specFile  = "spec.sa"
	ofLibrary = "std::"
)

// modules reads all that programs can use.
func modules() ([]*Module, error) {
	var out []*Module
	for _, name := range std.Modules() {
		if !std.Public(name) {
			continue
		}
		m, err := module(name)
		if err != nil {
			return nil, err
		}
		if m != nil {
			out = append(out, m)
		}
	}
	link(out)
	return out, nil
}

// module reads one, or gives nil if it has no promises.
func module(name string) (*Module, error) {
	at := strings.ReplaceAll(name, "::", "/")
	files := std.Module(at)
	text, ok := files[at+"/"+specFile]
	if !ok {
		return nil, nil
	}
	uses := map[string]string{}
	spec, promised, err := read(at+"/"+specFile, text, uses)
	if err != nil {
		return nil, err
	}
	code := map[string]*node{} // each impl by its name, with that of its type
	for n, text := range files {
		if isSpec(n) {
			continue
		}
		_, top, err := read(n, text, uses)
		if err != nil {
			return nil, err
		}
		for _, d := range top {
			if d.word != "impl" {
				continue
			}
			code[d.name] = d
			for _, q := range d.inside {
				if q.word == "impl" {
					code[d.name+"."+q.name] = q
				}
			}
		}
	}
	r := &reader{Module: &Module{Name: strings.TrimPrefix(name, ofLibrary), Type: frontend.TypeAt(at), Purpose: std.Purpose(name), Doc: spec.top(), File: at + "/" + specFile}, code: code, ids: map[string]int{}, made: frontend.Compiled(at)}
	for _, d := range promised {
		if i := r.item(d); i != nil {
			if r.Type != "" && !frontend.Reserved(i.Name) {
				i.Of = r.Type
				if i.Kind == aFunction && takesFirst(r.Type, plain(i.Sig)) {
					i.Kind = aMethod
				}
			}
			r.Items = append(r.Items, i)
		}
	}
	return r.Module, nil
}

// takesFirst says that a function takes a value of the type first, which makes it a method.
func takesFirst(of, sig string) bool {
	m := firstTaken.FindStringSubmatch(sig)
	return m != nil && m[1] == of
}

var firstTaken = regexp.MustCompile(`^[^(]*\((?:mut )?\w+: (?:view )?(\w+)`)

type reader struct {
	*Module
	code map[string]*node
	ids  map[string]int
	made bool // whether only the compiler has the code of its methods
}

// id gives a place on the page, and another one for a second method of that name.
func (r *reader) id(name string) string {
	r.ids[name]++
	if n := r.ids[name]; n > 1 {
		return fmt.Sprintf("%s-%d", name, n)
	}
	return name
}

// item gives a declaration of the promises, or nil if other modules cannot use it.
func (r *reader) item(d *node) *Item {
	impl := r.code[d.name]
	of, last, lent := cutLast(d.name) // a method for a type of the language or of another module
	runs := impl != nil && (impl.pub || lent)
	if d.word == "use" || !d.pub && !runs {
		return nil
	}
	switch d.word {
	case "fn":
		i := r.function(d, impl, runs)
		if lent {
			i.Kind, i.Of, i.Name = aMethod, of, last
		}
		if d.has("extern") {
			i.Proof = false
		}
		return i
	case "type":
		return r.typ(d, impl)
	case "interface":
		i := r.declared(d, d.name, anInterf)
		for _, q := range d.inside {
			if q.word == "fn" {
				m := r.function(q, nil, true)
				m.Kind, m.Of, m.Proof = aMethod, d.name, q.has("ghost")
				m.ID = r.id(d.name + "." + q.name)
				i.Members = append(i.Members, m)
			} else if q.word == "law" {
				m := r.function(q, nil, false)
				m.Kind, m.Of, m.ID = aLaw, d.name, r.id(d.name+"."+q.name)
				i.Members = append(i.Members, m)
			}
		}
		return i
	case "const":
		i := r.declared(d, d.name, aConstant)
		if i.Doc == "" {
			i.Doc = d.in.aside(i.Line)
		}
		for k := d.at + 1; k < d.end; k++ {
			switch d.in.Words[k].Text {
			case ":":
				continue
			case "=":
				if k > d.at+2 {
					i.Gives = d.in.flat(d.at+2, k)
				}
			default:
				continue
			}
			break
		}
		if line := plain(i.Sig); len(line) > 200 {
			i.Body = d.in.block(i.Line, d.in.until(d.end))
			i.Sig = d.in.flat(d.first, d.at+1)
		}
		return i
	case "law":
		i := r.function(d, nil, false)
		i.Kind = aLaw
		return i
	}
	return nil
}

func cutLast(name string) (of, last string, ok bool) {
	if i := strings.LastIndexByte(name, '.'); i >= 0 {
		return name[:i], name[i+1:], true
	}
	return "", name, false
}

// declared gives what all declarations have.
func (r *reader) declared(d *node, id, kind string) *Item {
	w := d.in.Words[d.first]
	return &Item{ID: r.id(id), Name: d.name, Kind: kind, Doc: d.in.said(d), Line: w.Pos.Line, Sig: d.in.signature(d)}
}

// signature gives the head of a declaration without pub and the colon at its end.
func (f *file) signature(d *node) []piece {
	from, to := d.first, d.head
	if d.pub {
		from++
	}
	if to > from && f.Words[to-1].Text == ":" {
		to--
	}
	return f.flat(from, to)
}

// function reads a function, a method or a law.
func (r *reader) function(d, impl *node, runs bool) *Item {
	i := r.declared(d, d.name, aFunction)
	i.Proof = !runs
	i.Gives = d.gives()
	if impl != nil {
		if code := impl.in.signature(impl); shape(impl) != shape(d) {
			i.Code = code
		}
	}
	r.said(i, d)
	return i
}

// asCode gives the head of a method that only the compiler has the code of as an impl would
// have it, or nothing if that says no more.
func (r *reader) asCode(d *node) []piece {
	promise := plain(d.in.signature(d))
	text := frontend.AsCode(d.name, promise)
	if text == promise {
		return nil
	}
	body := "pass"
	if d.gives() != nil {
		body = "return 0"
	}
	_, top, err := read("code.sa", "type A():\n    "+text+":\n        "+body+"\n", d.in.uses)
	if err != nil {
		panic(err) // the head of the promise was read, and this differs by a word
	}
	return top[0].in.signature(top[0].inside[0])
}

// shape gives what follows the name of a function, to compare a promise with its
// code. Only the code says how a value is handed over.
func shape(d *node) string {
	return strings.TrimSuffix(plain(d.in.flat(d.at+1, d.head)), ":")
}

// said takes the block of a function apart: what it promises, and how it says its
// answer.
func (r *reader) said(i *Item, d *node) {
	if len(d.inside) == 0 {
		return
	}
	// Names may stand among the promises that speak of them.
	last := -1
	for k, q := range d.inside {
		if q.word == "require" || q.word == "ensure" || q.word == "decreases" {
			last = k
		}
	}
	f := d.in
	line := func(q *node) int {
		n := f.Words[q.first].Pos.Line
		for n > 1 && strings.HasPrefix(strings.TrimSpace(f.lines[n-2]), "#") {
			n--
		}
		return n
	}
	if last >= 0 {
		i.Promises = f.block(line(d.inside[0]), f.until(d.inside[last].end))
	}
	if last+1 < len(d.inside) {
		i.Body = f.block(line(d.inside[last+1]), f.until(d.end))
	}
}

// gives reads what stands behind the arrow, without the names for it.
func (d *node) gives() []piece {
	w := d.in.Words
	depth, from := 0, 0
	for k := d.at; k < d.head; k++ {
		switch w[k].Text {
		case "(", "[":
			depth++
		case ")", "]":
			depth--
		case "->":
			if depth == 0 {
				from = k + 1
			}
		}
	}
	if from == 0 {
		return nil
	}
	to := d.head
	if w[to-1].Text == ":" {
		to--
	}
	for k := from; k < to; k++ {
		if w[k].Text == "from" {
			to = k
		}
	}
	if from+1 < to && w[from+1].Text == ":" {
		from += 2
	}
	return d.in.flat(from, to)
}

// typ reads a type with its methods, its cases and the fields that others can read.
func (r *reader) typ(d, impl *node) *Item {
	i := r.declared(d, d.name, aType)
	f := d.in
	w := f.Words
	k := d.at + 1
	if w[k].Text == "[" {
		k = f.Brackets[k].Close + 1
	}
	stored := impl == nil || !impl.stores()
	switch {
	case w[k].Text == "(":
		if stored {
			i.Members = append(i.Members, r.fields(f, d.name, k)...)
		}
		k = f.Brackets[k].Close + 1
	case w[k].Text == "=" && !strings.Contains("List int bool f64 bytes fn", w[k+1].Text) && !slices.Contains([]string{".", "["}, w[k+2].Text):
		for k++; k < d.head && w[k].Text != "implements" && w[k].Text != ":"; k++ {
			if w[k].Kind != 'n' || w[k-1].Text == "as" {
				continue
			}
			from, line := k, w[k].Pos.Line
			c := &Item{ID: r.id(w[k].Text), Name: w[k].Text, Of: d.name, Kind: aCase, Line: line}
			if w[k+1].Text == "(" {
				k = f.Brackets[k+1].Close
			}
			c.Sig = f.flat(from, k+1)
			if c.Doc = f.aside(line); c.Doc == "" && line > w[d.first].Pos.Line {
				c.Doc = f.above(line)
			}
			i.Members = append(i.Members, c)
		}
	}
	if impl != nil {
		for _, q := range impl.inside {
			if q.word == "" && q.pub {
				doc := q.in.said(q)
				if doc == "" {
					doc = q.in.aside(q.in.Words[q.first].Pos.Line)
				}
				// Its line is that of the type, because the page links to the promises.
				i.Members = append(i.Members, &Item{ID: r.id(d.name + "." + q.name), Name: q.name, Of: d.name, Kind: aField, Proof: q.has("ghost"), Doc: doc, Line: i.Line, Sig: q.in.flat(q.at, q.end), Gives: q.in.flat(q.at+2, q.end)})
			}
		}
	}
	implements := slices.ContainsFunc(w[d.first:d.head], func(w word) bool { return w.Text == "implements" })
	var always []*node
	for _, q := range d.inside {
		if q.word == "invariant" {
			always = append(always, q)
		}
		if q.word != "fn" {
			continue
		}
		impl := r.code[d.name+"."+q.name]
		runs := impl != nil && impl.pub
		operates := implements && slices.Contains(operators, q.name)
		if !q.pub && !runs && !operates && !r.made {
			continue
		}
		m := r.function(q, impl, runs || operates || r.made)
		if r.made {
			m.Code = r.asCode(q)
		}
		m.Kind, m.Of, m.ID = aMethod, d.name, r.id(d.name+"."+q.name)
		i.Members = append(i.Members, m)
	}
	if len(always) > 0 {
		i.Promises = f.block(w[always[0].first].Pos.Line, f.until(always[len(always)-1].end))
	}
	return i
}

// stores says that the impl of a type keeps its values in another way than the type
// describes, so that its fields and cases are for its own module.
func (n *node) stores() bool {
	return slices.ContainsFunc(n.inside, func(q *node) bool { return q.word == "" || q.word == "represents" }) ||
		slices.ContainsFunc(n.in.Words[n.at:n.head], func(w word) bool { return w.Text == "=" })
}

// operators has the methods that a sign calls, which anyone can do.
var operators = []string{"before", "plus", "minus", "times", "over", "quotient", "rest", "negative"}

// fields reads those of a record that is stored as it is declared.
func (r *reader) fields(f *file, of string, open int) (out []*Item) {
	from := open + 1
	end := func(k int) {
		if from >= k {
			return
		}
		ghost := f.Words[from].Text == "ghost"
		at := from
		if ghost {
			at++
		}
		name := f.Words[at].Text
		colon := at + 1
		for f.Words[colon].Text != ":" {
			colon++
		}
		line := f.Words[at].Pos.Line
		doc := f.aside(line)
		if line > f.Words[open].Pos.Line && doc == "" {
			doc = f.above(line)
		}
		if line == f.Words[f.Brackets[open].Close].Pos.Line {
			doc = "" // a comment behind several fields is for the type
		}
		out = append(out, &Item{ID: r.id(of + "." + name), Name: name, Of: of, Kind: aField, Proof: ghost, Doc: doc, Line: line, Sig: f.flat(from, k), Gives: f.flat(colon+1, k)})
		from = k + 1
	}
	depth := 0
	for k := open + 1; k < f.Brackets[open].Close; k++ {
		switch f.Words[k].Text {
		case "(", "[":
			depth++
		case ")", "]":
			depth--
		case ",":
			if depth == 0 {
				end(k)
			}
		}
	}
	end(f.Brackets[open].Close)
	return out
}

// link finds what the names in a module stand for.
func link(all []*Module) {
	at := map[string]string{} // module#name to the place of it
	for _, m := range all {
		page := strings.ReplaceAll(m.Name, "::", "/")
		each(m.Items, func(i *Item) {
			name := i.Name
			if i.Of != "" && i.Kind != aCase {
				name = i.Of + "." + i.Name
			}
			if key := ofLibrary + m.Name + "#" + name; at[key] == "" {
				at[key] = page + "#" + i.ID
			}
		})
	}
	// These belong to the language, and a module declares them.
	language := map[string]string{"string": "string", "char": "string", "Map": "map", "Set": "set"}
	for _, m := range all {
		resolve := func(ps []piece) {
			for k, p := range ps {
				if p.ref == "" {
					continue
				}
				of, name, _ := strings.Cut(p.ref, "#")
				if of == "" {
					of = ofLibrary + m.Name
					if in := language[name]; in != "" {
						of = ofLibrary + in
					}
				}
				ps[k].To = at[of+"#"+name]
			}
		}
		each(m.Items, func(i *Item) {
			for _, ps := range [][]piece{i.Sig, i.Code, i.Promises, i.Body, i.Gives} {
				resolve(ps)
			}
		})
	}
}

// each calls visit for the items and all within them.
func each(items []*Item, visit func(*Item)) {
	for _, i := range items {
		visit(i)
		each(i.Members, visit)
	}
}
