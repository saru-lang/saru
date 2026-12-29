package ir

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A program copies a value by name, and gives it up at the end of its block. Often nobody would
// see it if there was no copy, or if the value went earlier, and then a Shared has one owner
// where it is changed. sparing rewrites the functions of a program so. All that it does rests
// on lives, and on what quiet says: that nobody can see when such a value is given up.
//
//   - A clone that is the last to read a value of one's own is that value.
//   - A clone that is only read is one more name for what it is a copy of, while that stays as
//     it is and is there.
//   - A match or a loop that looks into a value that nobody needs afterwards takes it apart, if
//     one of its parts would be copied otherwise. The same goes for one element of a list.
//   - A function that would copy what it is lent gets the value itself from whoever does not
//     need it any more. For these there is a second function, which owns that parameter.
//   - Each value is given up behind the statement that needs it last, on each way by itself.
//
// Wherever two ways meet, both have what is needed behind that, and nothing else that lives
// follows. So a value has one owner at each place whichever way led there, and what the
// lowering holds for a coroutine that fails is the same on both.
type sparing struct {
	prog     *core.Program
	graph    *callGraph // for quiet alone
	quiets   map[string]bool
	viewed   map[*core.Type]bool
	shared   map[string]bool
	owned    map[*core.Type]bool
	plain    map[string]*trimmed // by function
	taking   map[taker]*trimmed  // by a parameter that it would own
	made     map[string]bool     // those that own more parameters than the program text says
	names    map[string]string   // what these were called
	build    []func()            // what is left to do, to make these
	texts    map[string]*core.Fn // the functions as the program text has them
	sizes    map[string]int      // how large the functions are, as isSmall counts
	second   map[string][]int    // what the second function of a name owns more
	stirring map[string]bool     // the functions that change what is in a Shared, or wait
	useful   map[taker]bool      // whether a copy is spared if the function owns this parameter
	always   map[string][]int    // the parameters that a function owns in each call
}

// taker is the parameter of a function that would own it.
type taker struct {
	fn string
	at int
}

// trimmed is a function after the first look at it.
type trimmed struct {
	*lives
	own     []int                // the parameters that it owns more
	spares  bool                 // a value that it owns by own is not copied somewhere
	gives   map[*core.Expr][]int // what a call is lent that nobody needs behind it
	leads   []taker              // those among them that come from own
	moves   map[*core.Expr]bool  // what stands in the place of a clone of something from own
	origins map[string]bool      // variables that have what came from own
}

// takeOut is what takes an element out of a list of which nobody needs the rest. The last one
// takes its place.
const takeOut = ".out"

func spare(prog *core.Program, entry *core.Fn) (*core.Program, map[string]string) {
	s := &sparing{
		prog: prog, graph: &callGraph{prog: prog, dropped: map[string][]string{}}, quiets: map[string]bool{}, viewed: map[*core.Type]bool{}, shared: map[string]bool{},
		owned: map[*core.Type]bool{}, plain: map[string]*trimmed{}, taking: map[taker]*trimmed{}, made: map[string]bool{}, names: map[string]string{},
		texts: map[string]*core.Fn{}, always: map[string][]int{}, useful: map[taker]bool{},
		stirring: map[string]bool{}, sizes: map[string]int{}, second: map[string][]int{},
	}
	var reached []*core.Fn
	seen := map[string]bool{}
	var visit func(f *core.Fn)
	visit = func(f *core.Fn) {
		if seen[f.Name] || f.Constant {
			return
		}
		seen[f.Name] = true
		reached = append(reached, f)
		s.texts[f.Name] = f
		statements(f.Body, func(*core.Stmt) {}, func(e *core.Expr) {
			if e.Kind == core.Call {
				visit(prog.Fn(e.Name))
			}
		})
	}
	visit(entry)
	for _, t := range prog.Types {
		if f := prog.Fn(t.Drop); f != nil && !prog.Generic(f.Params[0].Type) {
			visit(f)
		}
	}
	for more := true; more; {
		more = false
		for _, f := range slices.Backward(reached) { // most come behind those that call them
			if s.stirring[f.Name] {
				continue
			}
			statements(f.Body, func(*core.Stmt) {}, func(e *core.Expr) { s.stirring[f.Name] = s.stirring[f.Name] || s.stirsItself(e) })
			more = more || s.stirring[f.Name]
		}
	}
	var asked []taker
	ask := func(t *trimmed) {
		for _, e := range slices.SortedFunc(maps.Keys(t.gives), byPlace) {
			for _, i := range t.gives[e] {
				asked = append(asked, taker{e.Name, i})
			}
		}
	}
	for _, f := range reached {
		if s.apt(f) {
			s.plain[f.Name] = s.trim(f, nil)
			ask(s.plain[f.Name])
		}
	}
	for i := 0; i < len(asked); i++ {
		if k := asked[i]; s.taking[k] == nil {
			s.taking[k] = s.trim(s.texts[k.fn], []int{k.at})
			ask(s.taking[k])
		}
	}
	s.settleOwners(reached, entry)
	at := map[string]int{}
	for i, f := range prog.Fns {
		at[f.Name] = i
	}
	for _, f := range reached {
		if t := s.plain[f.Name]; t != nil {
			if !t.finish() {
				t = s.atEnd(f, s.always[f.Name])
			}
			prog.Replace(at[f.Name], t.fn)
		}
	}
	for len(s.build) > 0 {
		next := s.build[0]
		s.build = s.build[1:]
		next()
	}
	return prog, s.names
}

// stirsItself says that an expression may change what is in a Shared, apart from its parts, or let
// others do so.
func (s *sparing) stirsItself(e *core.Expr) bool {
	switch e.Kind {
	case core.Call:
		return s.stirring[e.Name]
	case core.Start:
		return true
	case core.Builtin:
		if t := e.Args[0].Type; t != nil && (t.Kind == core.Coroutine || t.IsEnd() || t.Kind == core.Atomic) {
			return true
		}
	}
	return e.Apart
}

func (s *sparing) stirs(e *core.Expr) bool {
	return e != nil && (s.stirsItself(e) || slices.ContainsFunc(e.Args, s.stirs))
}

func byPlace(a, b *core.Expr) int {
	return strings.Compare(fmt.Sprintf("%s %08d %06d %d %s", a.Pos.File, a.Pos.Line, a.Pos.Col, a.Pos.Made, a.Name), fmt.Sprintf("%s %08d %06d %d %s", b.Pos.File, b.Pos.Line, b.Pos.Col, b.Pos.Made, b.Name))
}

// apt says that f is code whose values lives can follow. The scheduler knows addresses that no
// type tells of.
func (s *sparing) apt(f *core.Fn) bool {
	return !f.Extern && !f.Constant && !f.Proof && !strings.HasPrefix(f.Name, inner)
}

func (s *sparing) quiet(t *core.Type) bool {
	key := t.String()
	q, ok := s.quiets[key]
	if !ok {
		q = s.graph.quiet(t)
		s.quiets[key] = q
	}
	return q
}

// shares says that in a value of type t is one that others may own too.
func (s *sparing) shares(t *core.Type) bool {
	key := t.String()
	is, ok := s.shared[key]
	if !ok {
		s.graph.within(t, func(t *core.Type) {
			is = is || t.Kind == core.Atomic || t.Kind == core.Named && s.prog.Type(t.Name).Shared
		})
		s.shared[key] = is
	}
	return is
}

func (s *sparing) views(t *core.Type) bool {
	if t == nil {
		return false
	}
	v, ok := s.viewed[t]
	if !ok {
		v = s.prog.Views(t)
		s.viewed[t] = v
	}
	return v
}

func (s *sparing) owns(t *core.Type) bool {
	if t == nil {
		return false
	}
	v, ok := s.owned[t]
	if !ok {
		v = s.prog.Owns(t)
		s.owned[t] = v
	}
	return v
}

// copied gives statements and all in them once more, so that they can be changed.
func copied(b []*core.Stmt) []*core.Stmt {
	if b == nil {
		return nil
	}
	out := make([]*core.Stmt, 0, len(b))
	for _, s := range b {
		if s.Ghost {
			continue
		}
		c := *s
		c.Expr, c.Place, c.Then, c.Else, c.Arms = again(s.Expr), again(s.Place), copied(s.Then), copied(s.Else), nil
		for _, a := range s.Arms {
			arm := *a
			arm.Binds, arm.Body = slices.Clone(a.Binds), copied(a.Body)
			c.Arms = append(c.Arms, &arm)
		}
		out = append(out, &c)
	}
	return out
}

func again(e *core.Expr) *core.Expr {
	if e == nil {
		return nil
	}
	c := *e
	c.Args = make([]*core.Expr, len(e.Args))
	for i, a := range e.Args {
		c.Args[i] = again(a)
	}
	return &c
}

// trim copies a function and takes away what it copies for nothing. It then owns the parameters
// in own, which it is lent in the program text.
func (s *sparing) trim(f *core.Fn, own []int) *trimmed {
	g := *f
	g.Body, g.Locals, g.Params = copied(f.Body), maps.Clone(f.Locals), slices.Clone(f.Params)
	t := &trimmed{lives: &lives{sparing: s, fn: &g, taken: map[string]bool{}}, own: own, origins: map[string]bool{}, moves: map[*core.Expr]bool{}}
	for _, i := range own {
		p := g.Params[i]
		p.Mode, p.Type = core.Own, whole(p.Type)
		g.Params[i], g.Locals[p.Name], t.origins[p.Name], t.taken[p.Name] = p, p, true, true
		t.asList(p.Name)
	}
	t.look()
	t.open()
	t.spareAll()
	return t
}

// whole gives the type of what a view shows, and any other type as it is.
func whole(t *core.Type) *core.Type {
	switch t.Kind {
	case core.Slice:
		return &core.Type{Kind: core.Vec, Elem: t.Elem}
	case core.Lent:
		return t.Elem
	}
	return t
}

// asList has what names a variable say that it is no view of a list any more, but the list.
func (t *trimmed) asList(name string) {
	of := t.fn.Locals[name].Type
	if of.Kind != core.Vec {
		return
	}
	var fix func(e, in *core.Expr) *core.Expr
	fix = func(e, in *core.Expr) *core.Expr {
		if e == nil {
			return nil
		}
		for i, a := range e.Args {
			e.Args[i] = fix(a, e)
		}
		if e.Kind != core.Var || e.Name != name || e.Type.Kind != core.Slice {
			return e
		}
		list := *e
		list.Type = of
		if in != nil && (in.Kind == core.Index && e != in.Args[1] || in.Kind == core.Len || in.Kind == core.Borrow && in.Type != nil && in.Type.Kind == core.Slice) {
			return &list
		}
		return &core.Expr{Kind: core.Borrow, Pos: e.Pos, Type: e.Type, Args: []*core.Expr{&list}}
	}
	var walk func(b []*core.Stmt)
	walk = func(b []*core.Stmt) {
		for _, s := range b {
			s.Expr, s.Place = fix(s.Expr, nil), fix(s.Place, nil)
			walk(s.Then)
			walk(s.Else)
			for _, a := range s.Arms {
				walk(a.Body)
			}
		}
	}
	walk(t.fn.Body)
}

// final is a clone of a value of one's own that nobody needs any more.
type final struct {
	s    *core.Stmt
	e    *core.Expr // the clone
	path string     // the value, if it is no element
	list string     // the list of which it is an element
	of   *core.Expr // the only part with memory of the case at path, if the clone is one of that
}

// clones visits the clones in a function that are worked out once with their statement.
func (t *trimmed) clones(visit func(s *core.Stmt, way []step)) {
	statements(t.fn.Body, func(s *core.Stmt) {
		if s.Expr == nil || s.Kind == core.While {
			return
		}
		var walk func(e *core.Expr, at int, way []step)
		walk = func(e *core.Expr, at int, way []step) {
			if way = append(way[:len(way):len(way)], step{e, at}); isClone(e) && once(way) {
				visit(s, way)
			}
			if !isPlace(e) {
				for i, a := range e.Args {
					walk(a, i, way)
				}
			}
		}
		walk(s.Expr, 0, nil)
	}, func(*core.Expr) {})
}

// free says that nobody needs the cells of a path behind the place at the end of way, which is
// in s. But is the place itself.
func (t *trimmed) free(s *core.Stmt, way []step, but *core.Expr, path string) bool {
	at := t.at(path)
	if at.empty() || t.mid[s].meets(at) || s.Place != nil && !(s.Place.Kind == core.Var && t.followed(s.Place.Name)) && t.needs(s.Place).meets(at) {
		return false
	}
	ok := true
	t.spots(s.Expr, func(u *spot) {
		if u.cells.meets(at) && u.way[len(u.way)-1].e != but && !t.ahead(u.way, way) {
			ok = false
		}
	})
	return ok
}

// lasts lists the clones that read a value of one's own for the last time.
func (t *trimmed) lasts() (out []final) {
	t.clones(func(s *core.Stmt, way []step) {
		e := way[len(way)-1].e
		of := e.Args[0].Args[0]
		if !t.owns(e.Type) {
			return // only words are copied
		}
		if path, exact, _ := t.trace(of); exact && t.followed(rootOf(path)) && core.Same(t.type_(path), e.Type) {
			if t.free(s, way, of, path) {
				out = append(out, final{s: s, e: e, path: path})
			}
		} else if of.Kind == core.Index {
			list, exact, _ := t.trace(of.Args[0])
			if exact && t.followed(rootOf(list)) && t.type_(list).Kind == core.Vec && core.Same(t.type_(list).Elem, e.Type) && t.free(s, way, of, list) {
				out = append(out, final{s: s, e: e, list: list})
			}
		} else if path := t.only(of); path != "" && t.followed(rootOf(path)) && t.free(s, way, of, path) {
			out = append(out, final{s: s, e: e, path: path, of: of})
		}
	})
	return out
}

// spareAll has clones be the value itself, or one more name for it.
func (t *trimmed) spareAll() {
	for {
		found := t.lasts()
		if !t.name(found) {
			for _, x := range found {
				if t.origins[rootOf(x.path+x.list)] {
					t.spares, t.moves[x.e] = true, x.of == nil && t.isWhole(x.path)
				}
				if x.list != "" {
					at := x.e.Args[0].Args[0]
					from := t.place(x.list, x.e.Pos)
					*x.e = core.Expr{Kind: core.Builtin, Name: takeOut, Pos: x.e.Pos, Type: x.e.Type, Args: []*core.Expr{
						{Kind: core.Borrow, Mut: true, Pos: x.e.Pos, Type: from.Type, Args: []*core.Expr{from}}, at.Args[1],
					}}
					continue
				}
				if x.of != nil {
					part := *x.of
					part.Move, part.Args = true, []*core.Expr{t.place(x.path, x.e.Pos)}
					*x.e, t.taken[rootOf(x.path)] = part, true
					continue
				}
				*x.e = *t.moved(x.path, x.e.Pos)
			}
			break
		}
		t.look()
	}
	t.look()
	t.lend()
}

// name gives what is copied one more name where the copy is only read. It says whether it found
// one, and then all has to be looked at again.
func (t *trimmed) name(found []final) bool {
	moves := map[*core.Expr]bool{}
	for _, x := range found {
		moves[x.e] = true
	}
	type twin struct {
		s  *core.Stmt
		of map[string]bool
	}
	twins := map[string]*twin{}
	statements(t.fn.Body, func(s *core.Stmt) {
		if s.Kind == core.Let && s.Expr != nil && isClone(s.Expr) && !moves[s.Expr] && t.followed(s.Name) {
			twins[s.Name] = &twin{s, t.reaches(s.Expr.Args[0].Args[0])}
		}
	}, func(*core.Expr) {})
	if len(twins) == 0 {
		return false
	}
	// A twin that changes or moves is a value by itself.
	statements(t.fn.Body, func(s *core.Stmt) {
		if s.Place != nil {
			path, _, _ := t.trace(s.Place)
			delete(twins, rootOf(path))
		}
	}, func(e *core.Expr) {
		if e.Move && isPlace(e) || e.Kind == core.Borrow && e.Mut {
			if e.Kind == core.Borrow {
				e = e.Args[0]
			}
			path, _, _ := t.trace(e)
			delete(twins, rootOf(path))
		}
	})
	for _, x := range found {
		delete(twins, rootOf(x.path+x.list))
	}
	if len(twins) == 0 {
		return false
	}
	// Neither may what it is a copy of change or go while somebody reads the twin.
	names := slices.Sorted(maps.Keys(twins))
	statements(t.fn.Body, func(s *core.Stmt) {
		changed := t.changes(s, found)
		if len(changed) == 0 {
			return
		}
		live := t.after[s].with(t.needs(s.Expr)).with(t.needs(s.Place))
		if s.Kind == core.While || s.Kind == core.If || s.Kind == core.Match {
			live = t.mid[s]
			if live == nil {
				live = t.start[s]
			}
			live = live.with(t.needs(s.Expr))
		}
		for _, n := range names {
			w := twins[n]
			if w == nil || w.s == s || !live.meets(t.at(n)) {
				continue
			}
			for _, c := range changed {
				for p := range w.of {
					if touch(c, p) {
						delete(twins, n)
					}
				}
			}
		}
	}, func(*core.Expr) {})
	some := false
	for _, n := range names {
		w := twins[n]
		if w == nil {
			continue
		}
		// What itself is about to be a second name comes first.
		if slices.ContainsFunc(names, func(m string) bool { return m != n && twins[m] != nil && among(w.of, m) }) {
			continue
		}
		some = true
		of, p := w.s.Expr.Args[0].Args[0], t.fn.Locals[n]
		if of.Type.Kind == core.Slice && p.Type.Kind == core.Vec {
			of = &core.Expr{Kind: core.Borrow, Pos: of.Pos, Type: p.Type, Args: []*core.Expr{of}}
		}
		w.s.Expr, p.Mode = of, core.Ref
		t.fn.Locals[n] = p
	}
	return some
}

func among(paths map[string]bool, root string) bool {
	for p := range paths {
		if rootOf(p) == root {
			return true
		}
	}
	return false
}

// reaches gives all that the value of a place, or of a view, lies in.
func (t *trimmed) reaches(e *core.Expr) map[string]bool {
	out := t.shown(e)
	for _, p := range slices.Collect(maps.Keys(out)) {
		maps.Copy(out, t.looks[rootOf(p)])
	}
	return out
}

// changes lists what a statement itself changes or moves, with those that found moves.
func (t *trimmed) changes(s *core.Stmt, found []final) (out []string) {
	add := func(e *core.Expr) {
		path, _, _ := t.trace(e)
		if path == "" {
			return
		}
		out = append(out, path)
		out = slices.AppendSeq(out, maps.Keys(t.looks[rootOf(path)]))
	}
	if s.Place != nil {
		add(s.Place)
	}
	var walk func(e *core.Expr)
	walk = func(e *core.Expr) {
		if e.Move && isPlace(e) {
			add(e)
		} else if e.Kind == core.Borrow && e.Mut {
			add(e.Args[0])
		}
		for _, a := range e.Args {
			walk(a)
		}
	}
	if s.Expr != nil {
		walk(s.Expr)
	}
	for _, x := range found {
		if x.s == s {
			out = append(out, x.path+x.list)
		}
	}
	return out
}

// open has a match or a loop take a value apart that nobody needs behind it, where it would
// copy a part of it.
func (t *trimmed) open() {
	for n := 0; ; n++ {
		if found, ways, _ := t.opening(n); !found {
			return
		} else if len(ways) == 0 {
			continue
		}
		body, locals, origins, taken := t.fn.Body, t.fn.Locals, t.origins, t.taken
		t.taken = maps.Clone(taken)
		t.fn.Body, t.fn.Locals, t.origins = copied(body), maps.Clone(locals), maps.Clone(origins)
		_, ways, clone := t.opening(n)
		var gone []func() bool
		for _, m := range slices.Backward(ways) {
			gone = append(gone, m.open())
		}
		t.look()
		if !slices.ContainsFunc(gone, func(is func() bool) bool { return !is() }) && slices.ContainsFunc(t.lasts(), func(x final) bool { return x.e == clone }) {
			continue
		}
		t.fn.Body, t.fn.Locals, t.origins, t.taken = body, locals, origins, taken
		t.look()
	}
}

// opening gives the clone with a number, if there are so many, and what would have to be taken
// apart for it to be a value of one's own, the innermost first.
func (t *trimmed) opening(n int) (found bool, ways []*maker, clone *core.Expr) {
	var makers map[string]*maker
	i := 0
	t.clones(func(_ *core.Stmt, way []step) {
		if i++; i-1 != n {
			return
		}
		found, clone = true, way[len(way)-1].e
		path, exact, _ := t.trace(clone.Args[0].Args[0])
		if !exact || path == "" || t.followed(rootOf(path)) {
			return
		}
		makers = t.makers()
		var on []*maker
		for name := rootOf(path); makers[name] != nil && len(on) < 20; {
			on = append(on, makers[name])
			if name = rootOf(makers[name].from); t.followed(name) {
				ways = on
				return
			}
		}
	})
	return found, ways, clone
}

// maker is what gives a variable a part of another value. With open it takes the part out, and
// what that gives says whether nobody needs the other value any more.
type maker struct {
	from string
	open func() (gone func() bool)
}

func (t *trimmed) makers() map[string]*maker {
	out, uses, changed := map[string]*maker{}, map[string]int{}, map[string]bool{}
	statements(t.fn.Body, func(s *core.Stmt) {
		if s.Place != nil && s.Place.Kind == core.Var {
			changed[s.Place.Name] = true
		}
	}, func(e *core.Expr) {
		if e.Kind == core.Var {
			uses[e.Name]++
		}
	})
	var walk func(b []*core.Stmt)
	walk = func(b []*core.Stmt) {
		for i, s := range b {
			walk(s.Then)
			walk(s.Else)
			for _, a := range s.Arms {
				walk(a.Body)
			}
			switch {
			case s.Kind == core.Match && !s.Move:
				if path, exact, _ := t.trace(s.Expr); exact {
					m := &maker{path, func() func() bool { return t.apart(s, path) }}
					for _, a := range s.Arms {
						for _, n := range a.Binds {
							out[n] = m
						}
					}
				}
			case s.Kind == core.Let && s.Type != nil && s.Type.IsView() && s.Expr != nil && !changed[s.Name]:
				if from := lender(s.Expr); from != nil && out[s.Name] == nil {
					if path, exact, _ := t.trace(from); exact {
						out[s.Name] = &maker{path, func() func() bool { return t.keeps(s, path) }}
					}
				}
			}
			if name, m := t.loop(b[i:], uses); m != nil {
				out[name] = m
			}
		}
	}
	walk(t.fn.Body)
	return out
}

// lender gives the place of which e is a view, or nil.
func lender(e *core.Expr) *core.Expr {
	if e.Kind == core.Borrow {
		e = e.Args[0]
	}
	if !isPlace(e) {
		return nil
	}
	return e
}

// receives says that a variable owns from now on what the value at a path had.
func (t *trimmed) receives(name, path string, of *core.Type) {
	t.fn.Locals[name], t.taken[name] = core.Param{Name: name, Type: of}, true
	if t.origins[rootOf(path)] {
		t.origins[name] = true
	}
}

// moved gives the value at a path to a statement that has nothing else in it.
func (t *trimmed) moved(path string, pos core.Pos) *core.Expr {
	e := t.place(path, pos)
	e.Move, t.taken[rootOf(path)] = true, true
	return e
}

func (t *trimmed) unneeded(s *core.Stmt, path string) func() bool {
	return func() bool { at := t.at(path); return !at.empty() && !t.mid[s].meets(at) }
}

// keeps has a view be the value itself.
func (t *trimmed) keeps(s *core.Stmt, path string) func() bool {
	s.Expr = t.moved(path, s.Pos)
	s.Type = s.Expr.Type
	t.receives(s.Name, path, s.Type)
	t.asList(s.Name)
	return t.unneeded(s, path)
}

// apart has a match move the parts out of its subject.
func (t *trimmed) apart(s *core.Stmt, path string) func() bool {
	d := t.prog.Type(whole(s.Expr.Type).Name)
	name := t.fresh()
	for k, a := range s.Arms {
		for i, n := range a.Binds {
			f := d.Machine[a.Variant].Fields[i]
			if f.Mode == core.Ref || !t.owns(f.Type) {
				continue
			}
			if n == "_" {
				n = fmt.Sprintf("%s of %d.%d", name, k, i)
				a.Binds[i] = n
			}
			t.receives(n, path, f.Type)
		}
	}
	match := *s
	match.Move, match.Expr = true, t.place(path, s.Expr.Pos)
	let := &core.Stmt{Kind: core.Let, Pos: s.Pos, Name: name, Type: match.Expr.Type, Expr: t.moved(path, s.Expr.Pos)}
	t.receives(name, path, let.Type)
	match.Expr = &core.Expr{Kind: core.Var, Pos: s.Expr.Pos, Name: name, Type: let.Type}
	*s = core.Stmt{Kind: core.Block, Pos: s.Pos, Then: []*core.Stmt{let, &match}}
	return t.unneeded(let, path)
}

func (t *trimmed) fresh() string { return fmt.Sprintf(".whole%d", len(t.fn.Locals)) }

// loop finds a loop that shows the elements of a list one after the other, as for has it, and
// gives the name of the element.
func (t *trimmed) loop(b []*core.Stmt, uses map[string]int) (string, *maker) {
	if len(b) < 4 || b[0].Kind != core.Let || b[0].Expr == nil || b[1].Kind != core.Let || !b[1].Index || b[2].Kind != core.Let || b[2].Expr == nil ||
		b[3].Kind != core.While || len(b[3].Then) == 0 {
		return "", nil
	}
	list, at, end, show := b[0], b[1], b[2], b[3].Then[0]
	reads := func(e *core.Expr, n string) bool { return e.Kind == core.Var && e.Name == n }
	from := lender(list.Expr)
	if from == nil || list.Type.Kind != core.Slice || !strings.HasPrefix(list.Name, ".list") || uses[list.Name] != 2 ||
		end.Expr.Kind != core.Len || !reads(end.Expr.Args[0], list.Name) || show.Kind != core.Let || show.Expr == nil || show.Expr.Kind != core.Borrow {
		return "", nil
	}
	item := show.Expr.Args[0]
	if item.Kind != core.Index || !reads(item.Args[0], list.Name) || !reads(item.Args[1], at.Name) {
		return "", nil
	}
	path, exact, _ := t.trace(from)
	if !exact || t.type_(path) == nil || whole(t.type_(path)).Kind != core.Vec {
		return "", nil
	}
	return show.Name, &maker{path, func() func() bool {
		let := *list
		let.Expr = t.moved(path, list.Pos)
		let.Type = let.Expr.Type
		mine := func() *core.Expr {
			return &core.Expr{Kind: core.Borrow, Mut: true, Pos: let.Pos, Type: let.Type, Args: []*core.Expr{{Kind: core.Var, Pos: list.Pos, Name: let.Name, Type: let.Type}}}
		}
		turn := &core.Stmt{Kind: core.Do, Pos: list.Pos, Expr: &core.Expr{Kind: core.Builtin, Name: core.Turned, Pos: list.Pos, Type: &core.Type{Kind: core.Unit}, Args: []*core.Expr{mine()}}}
		*list = core.Stmt{Kind: core.Block, Pos: list.Pos, Then: []*core.Stmt{&let, turn}}
		show.Type = item.Type
		show.Expr = &core.Expr{Kind: core.Builtin, Name: core.Taken, Pos: show.Pos, Type: show.Type, Args: []*core.Expr{mine(), item.Args[1]}}
		t.receives(let.Name, path, let.Type)
		t.receives(show.Name, path, show.Type)
		t.asList(let.Name)
		t.asList(show.Name)
		return t.unneeded(&let, path)
	}}
}

// isWhole says that a path is a parameter that the function owns by own, and no part of one.
func (t *trimmed) isWhole(path string) bool {
	return slices.ContainsFunc(t.own, func(i int) bool { return t.fn.Params[i].Name == path })
}

// lend finds what calls are lent that nobody needs behind them.
func (t *trimmed) lend() {
	t.gives = map[*core.Expr][]int{}
	statements(t.fn.Body, func(s *core.Stmt) {
		if s.Expr == nil || s.Kind == core.While {
			return
		}
		var walk func(e *core.Expr, at int, way []step)
		walk = func(e *core.Expr, at int, way []step) {
			way = append(way[:len(way):len(way)], step{e, at})
			if e.Kind == core.Start {
				return // the coroutine is lent it for longer
			}
			if e.Kind == core.Call && once(way) && t.takes(t.prog.Fn(e.Name)) {
				f := t.prog.Fn(e.Name)
				for i, a := range e.Args {
					from := lender(a)
					if from == nil || a.Mut || a.Move || from.Move || f.Params[i].Mode != core.Ref {
						continue
					}
					path, exact, _ := t.trace(from)
					if !exact || !t.followed(rootOf(path)) || !core.Same(t.type_(path), whole(f.Params[i].Type)) || !t.owns(t.type_(path)) || !t.free(s, way, from, path) {
						continue
					}
					t.gives[e] = append(t.gives[e], i)
					if t.origins[rootOf(path)] {
						t.leads = append(t.leads, taker{f.Name, i})
					}
				}
			}
			if !isPlace(e) {
				for i, a := range e.Args {
					walk(a, i, way)
				}
			}
		}
		walk(s.Expr, 0, nil)
	}, func(*core.Expr) {})
}

// takes says that there can be another function that does the same as f and owns more of its
// parameters. One that gives a view may look into what it is lent.
func (t *trimmed) takes(f *core.Fn) bool {
	if !t.apt(f) || f.On != nil || t.views(f.Result) || f.Module == "std/math/bits" || f.Module == "std/internal/syscall" {
		return false
	}
	if _, ok := Skilled[f.Module+"."+f.Name[strings.LastIndexByte(f.Name, '.')+1:]]; ok {
		return false
	}
	return !slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Mode == core.MutRef && t.views(p.Type) })
}

// finish gives calls the values that they would copy, and puts the end of each value where
// nobody needs it any more.
func (t *trimmed) finish() bool {
	changed := t.hand()
	for _, e := range slices.SortedFunc(maps.Keys(t.gives), byPlace) {
		var own []int
		for _, i := range t.gives[e] {
			if k := t.taking[taker{e.Name, i}]; k != nil && t.useful[taker{e.Name, i}] && !slices.Contains(t.always[e.Name], i) {
				own = append(own, i)
			}
		}
		if own = t.beside(e.Name, own); len(own) == 0 {
			continue
		}
		for _, i := range own {
			path, _, _ := t.trace(lender(e.Args[i]))
			e.Args[i] = t.moved(path, e.Args[i].Pos)
		}
		e.Name, changed = t.owning(t.prog.Fn(e.Name), own), true
	}
	if changed {
		t.look()
	}
	return t.settle()
}

// owning gives the name of the function that does what f does and owns more parameters.
func (s *sparing) owning(f *core.Fn, own []int) string {
	f = s.texts[f.Name]
	name := f.Name + " owning"
	for _, i := range own {
		name += " " + f.Params[i].Name
	}
	if s.made[name] {
		return name
	}
	s.made[name], s.names[name], s.stirring[name] = true, f.Name, s.stirring[f.Name]
	g := *f // so that it is known by its name; its code comes with the others
	g.Name = name
	s.prog.AddFn(&g)
	at := len(s.prog.Fns) - 1
	s.build = append(s.build, func() {
		own := append(slices.Clone(own), s.always[f.Name]...)
		t := s.trim(f, own)
		if !t.finish() {
			t = s.atEnd(f, own)
		}
		t.fn.Name = name
		s.prog.Replace(at, t.fn)
	})
	return name
}

// atEnd has a function do all as its text says, and give up at its end what it owns more.
func (s *sparing) atEnd(f *core.Fn, own []int) *trimmed {
	g := *f
	g.Body, g.Locals, g.Params = copied(f.Body), maps.Clone(f.Locals), slices.Clone(f.Params)
	t := &trimmed{lives: &lives{sparing: s, fn: &g, taken: map[string]bool{}}, own: own}
	var names []string
	for _, i := range own {
		p := g.Params[i]
		p.Mode, p.Type = core.Own, whole(p.Type)
		g.Params[i], g.Locals[p.Name] = p, p
		t.asList(p.Name)
		names = append(names, p.Name)
	}
	statements(g.Body, func(s *core.Stmt) {
		if s.Kind == core.Return {
			s.Drops = append(slices.Clone(s.Drops), names...)
		}
	}, func(*core.Expr) {})
	if g.Result.Kind == core.Unit && len(names) > 0 {
		g.Body = append(g.Body, &core.Stmt{Kind: core.Free, Pos: g.Pos, Drops: names})
	}
	t.hand()
	return t
}
