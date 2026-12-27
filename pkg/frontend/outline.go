package frontend

import (
	"fmt"
	"maps"
	"reflect"
	"slices"
	"strings"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
)

// Outline is a file as it is written: its words, its comments, and where the
// parser found lines, brackets and operators. It is what the layout of a file
// is made from. The parser takes note of all this while it reads, so that no
// second description of the grammar is needed.
type Outline struct {
	Words    []Word
	Comments []Comment
	// Lines has the words that begin a declaration, a member or a statement,
	// and how many blocks each is in.
	Lines map[int]int
	// Brackets has the pairs of brackets by the word that opens them.
	Brackets map[int]*Bracket
	// Chains has what operators join, by the first word and the one after the
	// last.
	Chains map[[2]int]*Chain
	// Beside has the words that begin a block of one line, which may stand
	// behind the colon.
	Beside map[int]bool

	module *module
	opened []*Bracket
	frozen int // how many nameless functions are being read
}

// Word is a word or a sign of a file.
type Word struct {
	Text string // as it is written
	Kind byte   // 'n' name, 'd' number, 'f' float, 's' symbol, 't' text, 'w' text with values, 'c' character, 'e' end
	Pos  core.Pos
	// Tight says that no space goes ahead of it, and Apart that an opening
	// bracket begins an expression, and calls and picks nothing.
	Tight, Apart bool
	// Declares says that it is a name which is given here.
	Declares bool
	// Needless says that the file means the same without it.
	Needless bool
	// Verbatim says that it belongs to a nameless function, which is known by
	// its text.
	Verbatim bool
}

// Bracket is a pair of brackets. Breaks has the words inside that may begin a
// line.
type Bracket struct {
	Open, Close int
	Breaks      []int
}

// Chain is what operators of one kind join. Breaks has the words that may
// begin a line. Chosen says that they are if and else.
type Chain struct {
	Breaks []int
	Chosen bool
}

// Sketch reads a file for its outline. It only looks at the grammar.
func Sketch(file, src string) (o *Outline, diag *core.Diagnostic) {
	defer core.Catch(&diag)
	o = &Outline{Lines: map[int]int{}, Brackets: map[int]*Bracket{}, Chains: map[[2]int]*Chain{}, Beside: map[int]bool{}}
	toks := scan(file, src, false, func(c Comment) { o.Comments = append(o.Comments, c) })
	for _, t := range toks {
		o.Words = append(o.Words, Word{Text: t.raw, Kind: t.kind, Pos: t.pos})
	}
	m := &module{hasText: declaresText(toks), form: true}
	m.names()
	o.module = m
	p := &parser{toks: toks, src: m, spec: isSpec(file), out: o}
	p.file()
	return o, nil
}

// Tree tells what the file means, whatever the order of its declarations. It is
// made each time, because that takes as long as reading the file.
func (o *Outline) Tree() []string { return o.module.tree() }

// The parser calls what follows. An Outline that is nil takes no notes.

func (o *Outline) line(at, depth int) {
	if o != nil {
		o.Lines[at] = depth
	}
}

func (o *Outline) short(at int) {
	if o != nil {
		o.Beside[at] = true
	}
}

func (o *Outline) open(at int) {
	if o != nil {
		b := &Bracket{Open: at}
		o.Brackets[at], o.opened = b, append(o.opened, b)
	}
}

func (o *Outline) close(at int) {
	if o != nil {
		last := len(o.opened) - 1
		o.opened[last].Close = at
		o.opened = o.opened[:last]
	}
}

func (o *Outline) mayBreak(at int) {
	if o != nil {
		b := o.opened[len(o.opened)-1]
		b.Breaks = append(b.Breaks, at)
	}
}

func (o *Outline) joined(from, to int, at []int) {
	if o != nil && len(at) > 0 {
		o.Chains[[2]int{from, to}] = &Chain{Breaks: at}
	}
}

// chosen notes a if c else b. Where b is another one, both are one chain.
func (o *Outline) chosen(from, to, cond, other int) {
	if o == nil {
		return
	}
	c := &Chain{Breaks: []int{cond, other}, Chosen: true}
	if rest := o.Chains[[2]int{other + 1, to}]; rest != nil && rest.Chosen {
		c.Breaks = append(c.Breaks, rest.Breaks...)
		delete(o.Chains, [2]int{other + 1, to})
	}
	o.Chains[[2]int{from, to}] = c
}

// whole notes an expression. Brackets around all of it are needless.
func (o *Outline) whole(from, to int) {
	if o == nil || o.frozen > 0 || !o.Words[from].Apart || o.Words[from].Text != "(" {
		return
	}
	if b := o.Brackets[from]; b.Close == to-1 && len(b.Breaks) == 0 { // and not several values
		o.Words[from].Needless, o.Words[to-1].Needless = true, true
	}
}

// needed takes back that the brackets at the start of a statement are needless,
// because (x) = y is not read as x = y is.
func (o *Outline) needed(at int) {
	if o != nil && o.Words[at].Needless {
		o.Words[at].Needless, o.Words[o.Brackets[at].Close].Needless = false, false
	}
}

func (o *Outline) needless(at int) {
	if o != nil && o.frozen == 0 {
		o.Words[at].Needless = true
	}
}

func (o *Outline) tight(at int) {
	if o != nil {
		o.Words[at].Tight = true
	}
}

// colon notes the one between the bounds of a slice.
func (o *Outline) colon(at int) {
	o.tight(at)
	o.tight(at + 1)
}

func (o *Outline) apart(at int) {
	if o != nil {
		o.Words[at].Apart = true
	}
}

func (o *Outline) declares(at int) {
	if o != nil {
		o.Words[at].Declares = true
	}
}

// verbatim begins what is to stay word by word, and thaw ends it.
func (o *Outline) verbatim() {
	if o != nil {
		o.frozen++
	}
}

func (o *Outline) thaw(from, to int) {
	if o != nil {
		o.frozen--
		for i := from; i < to; i++ {
			o.Words[i].Verbatim = true
		}
	}
}

// tree writes down what a module declares, without the positions. Declarations
// may stand in any order, so each is a text of its own and they are sorted. The
// order within a declaration counts.
func (m *module) tree() []string {
	var out []string
	add := func(kind string, v any) {
		var b strings.Builder
		b.WriteString(kind)
		describe(&b, reflect.ValueOf(v))
		out = append(out, b.String())
	}
	for kind, list := range map[string]any{"logic": m.logic, "machine": m.machine, "def": m.defs, "spec": m.specs, "fn": m.fns,
		"interface": m.interfaces, "extended": m.extended, "contract": m.contracts} {
		v := reflect.ValueOf(list)
		for i := range v.Len() {
			add(kind, v.Index(i).Interface())
		}
	}
	add("const", m.consts)
	add("typed", m.typed)
	add("use", m.uses)
	add("open", m.open)
	add("pub", slices.Sorted(maps.Keys(m.pubs)))
	slices.Sort(out)
	return out
}

var (
	posType    = reflect.TypeFor[core.Pos]()
	moduleType = reflect.TypeFor[*module]()
	tokenType  = reflect.TypeFor[token]()
)

// told is a field that describe writes down, and what it writes ahead of it.
type told struct {
	at   int
	name string
}

// toldOf keeps the fields of each type, because reflect makes them anew each time.
var toldOf sync.Map // of reflect.Type to []told

func fieldsOf(t reflect.Type) []told {
	if known, ok := toldOf.Load(t); ok {
		return known.([]told)
	}
	var out []told
	for i := range t.NumField() {
		if f := t.Field(i); f.Type != posType && (t != tokenType || f.Name == "text") {
			out = append(out, told{i, " " + f.Name + ":"})
		}
	}
	toldOf.Store(t, out)
	return out
}

func describe(b *strings.Builder, v reflect.Value) {
	switch v.Kind() {
	case reflect.Pointer:
		switch {
		case v.IsNil():
			b.WriteString("nil")
		case v.Type() == moduleType:
		default:
			describe(b, v.Elem())
		}
	case reflect.Struct:
		b.WriteByte('{')
		for _, f := range fieldsOf(v.Type()) {
			if in := v.Field(f.at); !in.IsZero() {
				b.WriteString(f.name)
				describe(b, in)
			}
		}
		b.WriteByte('}')
	case reflect.Slice:
		b.WriteByte('[')
		for i := range v.Len() {
			describe(b, v.Index(i))
			b.WriteByte(' ')
		}
		b.WriteByte(']')
	case reflect.Map:
		keys := v.MapKeys()
		slices.SortFunc(keys, func(x, y reflect.Value) int { return strings.Compare(x.String(), y.String()) })
		b.WriteByte('[')
		for _, k := range keys {
			fmt.Fprintf(b, "%q=", k.String())
			describe(b, v.MapIndex(k))
			b.WriteByte(' ')
		}
		b.WriteByte(']')
	case reflect.String:
		fmt.Fprintf(b, "%q", v.String())
	case reflect.Bool:
		fmt.Fprint(b, v.Bool())
	case reflect.Int:
		fmt.Fprint(b, v.Int())
	case reflect.Uint8, reflect.Uint:
		fmt.Fprint(b, v.Uint())
	default:
		panic("the outline of a file does not know " + v.Type().String())
	}
}
