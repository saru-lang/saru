package toolchain

import (
	"fmt"
	"slices"
	"strings"
)

// The programs that known_test.go describes, as trees that Go can run and write down.

type knownVar struct {
	id       int
	name     string // of a parameter that has to have one
	t        *knownType
	mut      bool
	owned    bool // it can move away
	frozen   int  // something looks into it, so it stays as it is
	block    *knownBlock
	reads    int
	writes   int    // how many statements change it
	last     bool   // the parameter that says how deep a function may still call itself
	constant any    // the value of one that the whole program knows
	says     string // and how it is written
}

// An expr says how it is written and what it gives. Where it goes wrong, as a sum that is too
// large does, mend gives what takes its place.
type expr struct {
	id    int
	t     *knownType
	args  []*expr
	v     *knownVar
	binds []*knownVar
	calls *knownRoutine
	place bool // it names what something else owns
	loose bool // what stands around it may have to say its type
	say   func(w *knownWriter, x *expr) string
	run   func(f *frame, x *expr) any
	mend  func() *expr
	put   func(f *frame, whole, part any) any // what a place is in, with another value there
}

type stmt struct {
	id       int
	exprs    []*expr
	blocks   []*knownBlock
	writes   []*knownVar // variables that are there already
	declares []*knownVar
	moves    []*knownVar
	leaves   bool // it may go elsewhere than behind itself
	changes  bool // what it reads of the one that it changes is for that alone
	bound    bool // it has to stay where it is, as what starts a coroutine
	guards   func(f *frame, s *stmt) bool
	guard    func(w *knownWriter, s *stmt) string
	guarded  bool
	gone     bool
	say      func(w *knownWriter, s *stmt)
	run      func(f *frame, s *stmt) knownLeaving
}

type knownBlock struct{ list []*stmt }

type knownLeaving int

const (
	knownGoesOn knownLeaving = iota
	breaks
	continues
	returns
)

// A frame has the variables of one call.
type frame struct {
	vars map[*knownVar]any
	gave any
	left *int // steps
}

type trapped struct {
	x *expr
	s *stmt
}

type knownTooLong struct{}

func (f *frame) step() {
	if *f.left--; *f.left < 0 {
		panic(knownTooLong{})
	}
}

func (f *frame) of(x *expr) any {
	f.step()
	return x.run(f, x)
}

func (f *frame) block(b *knownBlock) knownLeaving {
	for _, s := range b.list {
		if s.gone {
			continue
		}
		f.step()
		if s.guards != nil && !s.guards(f, s) {
			if !s.guarded {
				panic(trapped{s: s})
			}
			continue
		}
		if to := s.run(f, s); to != knownGoesOn {
			return to
		}
	}
	return knownGoesOn
}

// A routine is a function of the program. Its parameters are lent, moved or changed.
type knownRoutine struct {
	id     int // it calls only those with a smaller one, and itself
	name   string
	params []*knownVar
	modes  []string
	gives  *knownType
	body   *knownBlock
}

func (r *knownRoutine) call(left *int, args []any) (any, *frame) {
	f := &frame{vars: map[*knownVar]any{}, left: left}
	for i, p := range r.params {
		f.vars[p] = args[i]
	}
	f.step()
	f.block(r.body)
	return f.gave, f
}

// walk visits all that is in a statement, an expression with what it is made of.
func (s *stmt) walk(each func(*expr), of func(*stmt)) {
	if s.gone {
		return
	}
	if of != nil {
		of(s)
	}
	for _, x := range s.exprs {
		x.walk(each)
	}
	for _, b := range s.blocks {
		b.walk(each, of)
	}
}

func (b *knownBlock) walk(each func(*expr), of func(*stmt)) {
	for _, s := range b.list {
		s.walk(each, of)
	}
}

func (x *expr) walk(each func(*expr)) {
	each(x)
	for _, a := range x.args {
		a.walk(each)
	}
}

// outer gives the variables from outside that an expression reads.
func (x *expr) outer() (out []*knownVar) {
	var binds []*knownVar
	x.walk(func(x *expr) {
		if x.v != nil && x.v.constant == nil {
			out = append(out, x.v)
		}
		binds = append(binds, x.binds...)
	})
	return distinct(out, binds)
}

func distinct(vs, but []*knownVar) (out []*knownVar) {
	for _, v := range vs {
		if !slices.Contains(out, v) && !slices.Contains(but, v) {
			out = append(out, v)
		}
	}
	return out
}

// touches gives what a statement reads and changes of what was there before it, and what it makes.
func (s *stmt) touches() (reads, writes, makes []*knownVar) {
	var binds []*knownVar
	s.walk(func(x *expr) {
		if x.v != nil && x.v.constant == nil {
			reads = append(reads, x.v)
		}
		binds = append(binds, x.binds...)
	}, func(s *stmt) {
		writes = append(append(writes, s.writes...), s.moves...)
		binds = append(binds, s.declares...)
	})
	return distinct(reads, binds), distinct(writes, binds), s.declares
}

// isFree says that nothing within leaves it or has to stay with what is around it.
func (s *stmt) isFree() bool {
	free := true
	s.walk(func(*expr) {}, func(s *stmt) { free = free && !s.leaves && !s.bound && len(s.moves) == 0 })
	return free
}

// A knownWriter writes a program down. seed chooses between several ways to say the same, and 0
// takes the plainest. What it chooses for a part does not depend on what else is there.
type knownWriter struct {
	strings.Builder
	seed    uint64
	names   map[*knownVar]string
	scope   []string
	depth   int
	helpers []string // written below the functions
	count   int
	inner   int   // how deep helpers are within each other
	apart   bool  // in a nameless function
	bare    *expr // a value whose type stands beside it
	exact   bool  // it says the type of whatever does not tell its own
}

func (w *knownWriter) pick(id, salt, n int) int {
	if w.seed == 0 {
		return 0
	}
	h := (w.seed*0x9e3779b97f4a7c15 ^ uint64(id)*0xbf58476d1ce4e5b9 ^ uint64(salt)<<32) * 0x94d049bb133111eb
	h ^= h >> 31
	h *= 0x9e3779b97f4a7c15
	return int((h >> 33) % uint64(n))
}

func (w *knownWriter) line(format string, args ...any) {
	w.WriteString(strings.Repeat("    ", w.depth))
	fmt.Fprintf(w, format, args...)
	w.WriteString("\n")
}

func (w *knownWriter) of(x *expr) string {
	if x.loose && w.exact {
		return fmt.Sprintf("own%d(%s)", x.t.id, x.say(w, x))
	}
	return x.say(w, x)
}

func (w *knownWriter) all(xs []*expr) (out []string) {
	for _, x := range xs {
		out = append(out, w.of(x))
	}
	return out
}

var knownNames = strings.Fields("a b c d e g h k m n p q r s t u v w y z aa bb cc dd ee gg hh kk mm nn pp qq rr ss tt uu vv ww yy zz")

// name gives a new variable a name, which is that of another one that is no longer there, or a new one.
func (w *knownWriter) name(v *knownVar) string {
	if v.name == "" && w.seed%2 == 1 {
		for _, n := range knownNames {
			if !slices.Contains(w.scope, n) {
				w.names[v] = n
				w.scope = append(w.scope, n)
				return n
			}
		}
	}
	n := v.name
	if n == "" {
		n = fmt.Sprintf("v%d", v.id)
	}
	w.names[v] = n
	w.scope = append(w.scope, n)
	return n
}

func (w *knownWriter) nameOf(v *knownVar) string {
	if v.constant != nil {
		return v.name
	}
	return w.names[v]
}

// named is the name of something that need not have one, and then has none if nothing reads it.
func (w *knownWriter) named(v *knownVar, unread *[]*knownVar) string {
	if v.reads <= 0 {
		if w.pick(v.id, 1, 4) < 3 {
			return "_"
		}
		*unread = append(*unread, v)
	}
	return w.name(v)
}

func (w *knownWriter) read(vs []*knownVar) {
	for _, v := range vs {
		w.line("_ = see%d(%s)", v.t.id, w.names[v])
	}
}

func (w *knownWriter) block(b *knownBlock, unread ...*knownVar) {
	known := len(w.scope)
	w.depth++
	w.read(unread)
	w.statements(b)
	w.line("pass")
	w.depth--
	w.scope = w.scope[:known]
}

func (w *knownWriter) statements(b *knownBlock) {
	list := slices.DeleteFunc(slices.Clone(b.list), func(s *stmt) bool { return s.gone })
	if w.seed != 0 {
		list = w.exchanged(list)
	}
	for _, s := range list {
		if w.seed != 0 && w.pick(s.id, 2, 12) == 0 {
			w.dead(s.id)
		}
		if w.seed != 0 && w.inner < 2 && w.pick(s.id, 3, 5) == 0 && w.aside(s) {
			continue
		}
		w.statement(s)
	}
}

func (w *knownWriter) statement(s *stmt) {
	if s.guarded {
		w.line("if %s:", s.guard(w, s))
		w.depth++
		s.say(w, s)
		w.depth--
	} else {
		s.say(w, s)
	}
	for _, v := range s.declares {
		if v.reads <= 0 && w.names[v] != "" {
			w.line("_ = see%d(%s)", v.t.id, w.names[v])
		}
	}
}

// exchanged changes the places of neighbors that have nothing to do with each other.
func (w *knownWriter) exchanged(list []*stmt) []*stmt {
	meet := func(a, b []*knownVar) bool {
		return slices.ContainsFunc(a, func(v *knownVar) bool { return slices.Contains(b, v) })
	}
	for i := 1; i < len(list); i++ {
		a, b := list[i-1], list[i]
		if !a.isFree() || !b.isFree() || w.pick(b.id, 4, 2) == 0 {
			continue
		}
		reads, writes, makes := a.touches()
		reads2, writes2, _ := b.touches()
		if meet(writes, reads2) || meet(writes, writes2) || meet(reads, writes2) || meet(makes, reads2) || meet(makes, writes2) {
			continue
		}
		list[i-1], list[i] = b, a
	}
	return list
}

// dead writes something that nothing needs.
func (w *knownWriter) dead(id int) {
	n := "dead" + fmt.Sprint(id)
	switch w.pick(id, 5, 5) {
	case 0:
		w.line("%s = [k * k for k in range(%d)]", n, id%7)
		w.line("_ = len(%s)", n)
	case 1:
		w.line("mut %s = 0", n)
		w.line("for _ in range(%d):", id%5)
		w.line("    %s += 1", n)
		w.line("if %s > 5:", n)
		w.line("    %s = 7", n)
	case 2:
		w.line("mut %s: List[string] = []", n)
		w.line("for _ in range(%d):", id%4)
		w.line("    %s.push(\"dead\")", n)
		w.line("if len(%s) > 100:", n)
		w.line("    %s.clear()", n)
	case 3:
		w.line("if all(k < 0 for k in range(1, %d)) and %d > 9:", 2+id%5, id%9)
		w.line("    _ = 1")
	default:
		w.line("%s = Shared.new([%d])", n, id%9)
		w.line("_ = %s.value[0]", n)
	}
}

// apartFor writes a function of its own, whose body has the names that params give it.
func (w *knownWriter) apartFor(params []*knownVar, body func(names []string)) {
	names, scope, depth, was := w.names, w.scope, w.depth, w.String()
	w.names, w.scope, w.depth = map[*knownVar]string{}, nil, 0
	w.Reset()
	w.inner++
	var own []string
	for _, p := range params {
		own = append(own, w.name(p))
	}
	body(own)
	w.helpers = append(w.helpers, w.String())
	w.inner--
	w.Reset()
	w.WriteString(was)
	w.names, w.scope, w.depth = names, scope, depth
}

// aside puts a statement into a function, which gets what it changes to change it there.
func (w *knownWriter) aside(s *stmt) bool {
	if !s.isFree() || len(s.declares) > 0 {
		return false
	}
	reads, writes, _ := s.touches()
	all := distinct(append(slices.Clone(writes), reads...), nil)
	for _, v := range all {
		if v.t == nil || v.frozen < 0 {
			return false
		}
	}
	if len(all) == 0 || len(all) > 8 {
		return false
	}
	w.count++
	name := fmt.Sprintf("aside%d", w.count)
	var args []string
	for _, v := range all {
		if slices.Contains(writes, v) {
			args = append(args, "mut "+w.names[v])
		} else {
			args = append(args, w.names[v])
		}
	}
	w.apartFor(all, func(names []string) {
		var params []string
		for i, v := range all {
			change := ""
			if slices.Contains(writes, v) {
				change = "mut "
			}
			params = append(params, change+names[i]+": "+v.t.name)
		}
		w.line("fn %s(%s):", name, strings.Join(params, ", "))
		w.depth++
		w.statement(s)
		w.depth--
	})
	w.line("%s(%s)", name, strings.Join(args, ", "))
	return true
}

// helped writes an expression as a call of a function that has the body as its lines.
func (w *knownWriter) helped(x *expr, body func()) string {
	outer := x.outer()
	w.count++
	name := fmt.Sprintf("helper%d", w.count)
	var args []string
	for _, v := range outer {
		args = append(args, w.names[v])
	}
	w.apartFor(outer, func(names []string) {
		var params []string
		for i, v := range outer {
			params = append(params, names[i]+": "+v.t.name)
		}
		w.line("fn %s(%s) -> %s:", name, strings.Join(params, ", "), x.t.name)
		w.depth++
		body()
		w.depth--
	})
	return name + "(" + strings.Join(args, ", ") + ")"
}

// binding writes something in which some new names are known.
func (w *knownWriter) binding(vs []*knownVar, say func(names []string) string) string {
	known := len(w.scope)
	var names []string
	for _, v := range vs {
		names = append(names, w.name(v))
	}
	out := say(names)
	w.scope = w.scope[:known]
	return out
}
