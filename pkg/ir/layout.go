package ir

import (
	"maps"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// A value of any type is a row of words. Each has a size in memory, 1 to 8
// bytes. An enum has its tag first, and then as many words of either size as
// its largest variant needs.
type shape struct {
	sizes  []int
	fields [][][]int // by variant and field, the words that the field has
}

// spread is how the words of an element are placed in memory: the large ones
// first, so that no space is lost between them.
type spread struct {
	at     []int64
	stride int64
}

type layouts struct {
	prog    *core.Program
	shapes  map[string]*shape
	spreads map[string]*spread
}

func (l *layouts) shape(t *core.Type) *shape {
	key := t.String()
	if s := l.shapes[key]; s != nil {
		return s
	}
	s := &shape{}
	l.shapes[key] = s
	switch t.Kind {
	case core.U8, core.Bool:
		s.sizes = []int{1}
	case core.U16, core.U32:
		s.sizes = []int{t.Narrow() / 8}
	case core.I64, core.U64, core.Int, core.Float:
		s.sizes = []int{8}
	case core.Slice, core.List:
		s.sizes = []int{8, 8}
	case core.Vec:
		s.sizes = []int{8, 8, 8}
	case core.Lent:
		*s = *l.shape(t.Elem)
	case core.Coroutine, core.Sender, core.Receiver, core.Atomic:
		s.sizes = []int{8}
	case core.Named:
		d := l.prog.Type(t.Name)
		if !d.Struct {
			s.sizes = []int{tagSize(len(d.Machine))}
		}
		for _, v := range d.Machine {
			used := make([]bool, len(s.sizes))
			var fields [][]int
			for _, f := range v.Fields {
				var words []int
				sizes := []int{8}
				if !f.Boxed {
					sizes = l.shape(f.Type).sizes
				}
				for _, size := range sizes {
					at := -1
					for i := range used {
						if !used[i] && s.sizes[i] == size && (d.Struct || i > 0) {
							at = i
							break
						}
					}
					if at < 0 {
						at = len(used)
						used, s.sizes = append(used, false), append(s.sizes, size)
					}
					used[at] = true
					words = append(words, at)
				}
				fields = append(fields, words)
			}
			s.fields = append(s.fields, fields)
		}
	}
	return s
}

// tagSize is how many bytes the number of one of so many cases takes.
func tagSize(cases int) int {
	switch {
	case cases <= 1<<8:
		return 1
	case cases <= 1<<16:
		return 2
	}
	return 4
}

func (l *layouts) words(t *core.Type) int { return len(l.shape(t).sizes) }

func (l *layouts) spread(t *core.Type) *spread {
	key := t.String()
	if s := l.spreads[key]; s != nil {
		return s
	}
	sizes := l.shape(t).sizes
	s := &spread{at: make([]int64, len(sizes))}
	for _, size := range []int{8, 4, 2, 1} {
		for i, n := range sizes {
			if n == size {
				s.at[i] = s.stride
				s.stride += int64(n)
			}
		}
	}
	widest := int64(slices.Max(append(sizes, 1)))
	s.stride = (s.stride + widest - 1) &^ (widest - 1)
	l.spreads[key] = s
	return s
}

func scalar(t *core.Type) bool { return t.IsInt() || t.Kind == core.Bool || t.Kind == core.Float }

// recursive says whether f can run while it is running.
type callGraph struct {
	prog   *core.Program
	calls  map[string][]string
	sizes  map[string]int
	sites  map[string]int
	writes map[string]stores
	// ends has the drops that run when a function gives up what it has, and dropped those for the
	// values of a type. No code of the program calls them, so they are not among the calls.
	ends       map[string][]string
	dropped    map[string][]string
	endings    map[string]stores // by type, what these change
	circles    map[string]bool
	inside     map[string]bool
	passes     map[string]int // words that a call gives and takes back
	coroutines bool           // whether any call runs as a coroutine, or a channel or an Atomic is made
	// published has the types of the values that an Atomic may have.
	published map[string]bool
}

// graph looks at everything that entry can call.
func graph(prog *core.Program, entry *core.Fn, target string, forgets string) *callGraph {
	g := &callGraph{prog, map[string][]string{}, map[string]int{}, map[string]int{}, map[string]stores{}, map[string][]string{}, map[string][]string{}, map[string]stores{}, map[string]bool{}, map[string]bool{}, map[string]int{}, false, map[string]bool{}}
	talks := false
	shapes := &layouts{prog, map[string]*shape{}, map[string]*spread{}}
	var visit func(f *core.Fn)
	visit = func(f *core.Fn) {
		if g.writes[f.Name] != nil {
			return
		}
		g.writes[f.Name] = stores{}
		if f.Constant {
			return // no code is made of it
		}
		gone := func(t *core.Type) {
			if t != nil && prog.Owns(t) {
				g.ends[f.Name] = append(g.ends[f.Name], g.drops(t)...)
			}
		}
		size := 0
		if f.Extern {
			if _, ok := f.On[target]; f.On != nil && !ok {
				unsupported("%s cannot call %s, which says nothing of that system", target, f.Name)
			}
			for _, p := range f.Params {
				if p.Mode == core.MutRef {
					g.writes[f.Name][p.Type.Elem.String()] = p.Type.Elem
				}
			}
		}
		statements(f.Body, func(s *core.Stmt) {
			size++
			if s.Place != nil {
				g.changes(f, s.Place)
			}
			for _, t := range prog.GivesUp(f, s) {
				gone(t)
			}
		}, func(e *core.Expr) {
			size++
			g.coroutines = g.coroutines || e.Kind == core.Start || e.Kind == core.Channel || e.Kind == core.Publish
			if e.Kind == core.Publish {
				g.published[e.Type.Elem.String()] = true
			}
			talks = talks || e.Kind == core.Channel
			switch {
			case e.Kind == core.Call:
				g.calls[f.Name] = append(g.calls[f.Name], e.Name)
				g.sites[e.Name]++
			case e.Kind == core.Builtin && (e.Name == "push" || e.Name == "append" || e.Name == "swap" || e.Name == core.Turned || e.Name == takeOut):
				t := e.Args[0].Args[0].Type.Elem
				g.writes[f.Name][t.String()] = t
				size += 6
			case e.Kind == core.Each: // the list that it makes
				g.writes[f.Name][e.Type.Elem.String()] = e.Type.Elem
			}
			if e.Kind == core.Borrow && e.Mut {
				g.changes(f, e.Args[0])
			}
			if e.Apart { // the Shared may get another address, whatever is changed behind it
				g.changes(f, e.Args[0])
				gone(e.Args[0].Type)
			}
			if gone(e.Empties()); e.Kind == core.Start { // it gives back the ends that it borrows
				for _, p := range prog.Fn(e.Args[0].Name).Params {
					if p.Mode == core.Ref && prog.Ends(p.Type) {
						g.ends[f.Name] = append(g.ends[f.Name], g.drops(p.Type)...)
					}
				}
			}
		})
		g.sizes[f.Name] = size
		if f.Result != nil && !prog.Generic(f.Result) {
			g.passes[f.Name] = shapes.words(f.Result)
		}
		for _, p := range f.Params {
			if !p.Ghost && !prog.Generic(p.Type) {
				g.passes[f.Name] += shapes.words(p.Type)
			}
		}
		for _, n := range g.calls[f.Name] {
			visit(prog.Fn(n))
		}
	}
	visit(entry)
	for _, t := range prog.Types {
		if t.Drop == "" {
			continue
		}
		if f := prog.Fn(t.Drop); !prog.Generic(f.Params[0].Type) {
			visit(f)
		}
	}
	if g.coroutines {
		for _, n := range scheduling {
			visit(prog.Fn(prog.Coroutines + n))
		}
	}
	if talks {
		for _, n := range talking {
			visit(prog.Fn(prog.Coroutines + n))
		}
	}
	if len(g.published) > 0 {
		for _, n := range publishing {
			visit(prog.Fn(prog.Coroutines + n))
		}
	}
	if g.writes[forgets] != nil { // a test wants to see what comes of that
		clear(g.writes[forgets])
	}
	for n := range g.writes {
		seen := map[string]bool{}
		var reach func(m string) bool
		reach = func(m string) bool {
			for _, k := range g.calls[m] {
				if k == n {
					return true
				}
				if !seen[k] {
					seen[k] = true
					if reach(k) {
						return true
					}
				}
			}
			return false
		}
		g.circles[n] = reach(n)
	}
	weights := map[string]int{}
	var weigh func(n string) int
	weigh = func(n string) int {
		if w, ok := weights[n]; ok {
			return w
		}
		w := g.sizes[n]
		for _, m := range g.calls[n] {
			if g.circles[m] || prog.Fn(m).Extern {
				continue
			}
			if inner := weigh(m); g.small(m) && (g.sizes[m] <= smallFn || inner <= largeFn) || g.sites[m] == 1 && inner <= largeFn {
				g.inside[m] = true
				w += inner
			}
		}
		weights[n] = w
		return w
	}
	for n := range g.sizes {
		weigh(n)
	}
	return g
}

// spread adds to what a function changes what those do that it calls, or that run when it gives
// something up.
func (g *callGraph) spread() {
	clear(g.endings)
	for changed := true; changed; {
		changed = false
		add := func(n string, more stores) {
			for k, t := range more {
				if g.writes[n][k] == nil {
					g.writes[n][k], changed = t, true
				}
			}
		}
		for n, calls := range g.calls {
			for _, m := range calls {
				f := g.prog.Fn(m)
				add(n, g.writes[m])
				if other := g.gently(f); other != nil {
					add(n, g.writes[other.Name])
				}
			}
		}
		for n, ends := range g.ends {
			for _, m := range ends {
				add(n, g.writes[m])
			}
		}
	}
}

// drops lists the functions that run when a value of type t is given up, with all that is in it.
// Those of the scheduler are not among them, as they change no elements.
func (g *callGraph) drops(t *core.Type) []string {
	key := t.String()
	if out, ok := g.dropped[key]; ok {
		return out
	}
	var out []string
	g.within(t, func(t *core.Type) {
		if t.Kind == core.Named {
			if d := g.prog.Type(t.Name).Drop; d != "" {
				out = append(out, d)
			}
		}
	})
	g.dropped[key] = out
	return out
}

// within visits t and the types of all that is in a value of it, each once.
func (g *callGraph) within(t *core.Type, visit func(*core.Type)) {
	seen := map[string]bool{}
	var walk func(t *core.Type)
	walk = func(t *core.Type) {
		if seen[t.String()] {
			return
		}
		seen[t.String()] = true
		visit(t)
		if t.Elem != nil {
			walk(t.Elem)
		}
		if t.Kind == core.Named {
			for _, v := range g.prog.Type(t.Name).Machine {
				for _, f := range v.Fields {
					walk(f.Type)
				}
			}
			for _, a := range t.Args { // what a Shared has
				walk(a)
			}
		}
	}
	walk(t)
}

// quiet says that nobody can see when a value of type t is given up. Any drop can be seen,
// since one can call the system without a promise that says so.
func (g *callGraph) quiet(t *core.Type) bool {
	quiet := len(g.drops(t)) == 0
	g.within(t, func(t *core.Type) { quiet = quiet && !t.Coroutines() && !t.IsEnd() })
	return quiet
}

// ending is what changes when a value of type t is given up.
func (g *callGraph) ending(t *core.Type) stores {
	key := t.String()
	out := g.endings[key]
	if out == nil {
		out = stores{}
		for _, n := range g.drops(t) {
			maps.Copy(out, g.writes[n])
		}
		g.endings[key] = out
	}
	return out
}

// soon gives the test that a recursive function begins with, if all that it does where the
// test holds is to return a number.
func (g *callGraph) soon(f *core.Fn) *core.Stmt {
	if !g.circles[f.Name] || !scalar(f.Result) || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Mode == core.Own && !scalar(p.Type) }) {
		return nil
	}
	at := slices.IndexFunc(f.Body, runs)
	if at < 0 {
		return nil
	}
	s := f.Body[at]
	if s.Kind != core.If || len(s.Else) > 0 || !runnable(s.Expr) || slices.IndexFunc(s.Then, runs) != len(s.Then)-1 {
		return nil
	}
	if r := s.Then[len(s.Then)-1]; r.Kind != core.Return || len(r.Drops) > 0 || r.Expr == nil || !runnable(r.Expr) {
		return nil
	}
	return s
}

// runs says that a program does something for a statement, which is more than a proof.
func runs(s *core.Stmt) bool { return !s.Ghost && s.Kind != core.Assert }

// Every call of a small function is replaced by its code, and so is the only
// call of another one, unless with all that this brings along it is so large
// that a call is nothing beside it.
// small says whether f does so little that calling it costs about as much. Each
// word that a call gives or takes beyond the registers goes through memory on
// both sides, which costs about as much as some work. Such a function is put in
// place only while what it brings along stays below largeFn.
func (g *callGraph) small(f string) bool {
	return g.sizes[f] <= smallFn+16*max(0, g.passes[f]-Registers)
}

const (
	smallFn = 80
	largeFn = 4000
)

// changes records whose elements an assignment to a place writes. What leads to the place may
// change as well, where that is Apart: graph sees to that for each expression by itself.
func (g *callGraph) changes(f *core.Fn, e *core.Expr) {
	for e.Kind == core.Field {
		if in := g.prog.Type(e.Args[0].Type.Name); in.Machine[e.Variant].Fields[e.Index].Boxed {
			break
		}
		e = e.Args[0]
	}
	if e.Kind == core.Index || e.Kind == core.Field {
		g.writes[f.Name][e.Type.String()] = e.Type
	}
}

// statements visits the code in b that runs.
func statements(b []*core.Stmt, stmt func(*core.Stmt), expr func(*core.Expr)) {
	var walk func(e *core.Expr)
	walk = func(e *core.Expr) {
		expr(e)
		for _, a := range e.Args {
			walk(a)
		}
	}
	for _, s := range b {
		if s.Ghost {
			continue
		}
		stmt(s)
		for _, e := range []*core.Expr{s.Expr, s.Place} {
			if e != nil {
				walk(e)
			}
		}
		statements(s.Then, stmt, expr)
		statements(s.Else, stmt, expr)
		for _, a := range s.Arms {
			statements(a.Body, stmt, expr)
		}
	}
}
