package ir

import (
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// lives follows which values of one function are still needed. A value is followed if a
// variable owns it, it has memory, and nobody can see when it is given up. What the program
// text says of when it ends is then only one of many ways that do the same.
//
// A value is one cell, or several where a part of a record moves out by itself. A cell is
// named as in core.Stmt.Drops: "p", or "p/a" for the field a of p.
type lives struct {
	*sparing
	fn    *core.Fn        // a copy that belongs to this
	taken map[string]bool // the variables whose value goes elsewhere than the program text says
	cells []string
	of    map[string][]int // by variable, its cells
	parts map[string]bool  // what has fields that are cells of their own
	bound map[string]bool  // the names in a list made with for, or in all and any
	// looks says for a variable that may look into others which these are, as cells or parts of
	// such. It does not change with the place, so it has all that is so somewhere.
	looks map[string]map[string]bool
	seen  map[string]set
	// after is what is needed behind a statement, mid behind its expression, and start where a
	// loop, a branch or a case begins.
	after, mid map[*core.Stmt]set
	start      map[any]set
	reads      map[*core.Expr]set
	loops      []*core.Stmt
	led        map[string]set // what is needed where a Lead goes to
}

// set is one of cells.
type set []uint64

func (s set) has(i int) bool { return s[i/64]>>(i%64)&1 != 0 }
func (s set) put(i int)      { s[i/64] |= 1 << (i % 64) }

func (s set) with(t set) set {
	out := slices.Clone(s)
	for i := range t {
		out[i] |= t[i]
	}
	return out
}

func (s set) without(t set) set {
	out := slices.Clone(s)
	for i := range t {
		out[i] &^= t[i]
	}
	return out
}

func (s set) meets(t set) bool {
	for i := range t {
		if s[i]&t[i] != 0 {
			return true
		}
	}
	return false
}

func (s set) empty() bool { return !s.meets(s) }

func (l *lives) none() set { return make(set, len(l.cells)/64+1) }

// followed says that the variable owns a value that lives follows.
func (l *lives) followed(name string) bool {
	p, ok := l.fn.Locals[name]
	return ok && p.Mode == core.Own && !l.bound[name] && l.owns(p.Type) && l.quiet(p.Type)
}

// ends says that a variable gives its value up where nobody needs it any more. For most that is
// of no use, since only the owners of a Shared count, and it costs a little: to free memory is a
// call, and a few of them at the end of a function disturb less than one in its middle.
func (l *lives) ends(name string) bool {
	return l.followed(name) && (l.taken[name] || l.shares(l.fn.Locals[name].Type))
}

// record says that a value of type t is no more than its fields, one of which can go alone.
func (s *sparing) record(t *core.Type) bool {
	if t == nil || t.Kind != core.Named {
		return false
	}
	d := s.prog.Type(t.Name)
	return d.Struct && !d.Shared && !d.Mixed && d.Drop == "" && len(d.Machine) == 1
}

// trace names what a place belongs to: the variable and the fields that lead to the place.
// It is exact if that is the place itself, and otherwise what is named holds the memory in
// which the place lies. A part in memory of its own is as far as a name goes.
func (l *lives) trace(e *core.Expr) (path string, exact, closed bool) {
	switch e.Kind {
	case core.Var:
		return e.Name, true, false
	case core.Shown:
		return l.trace(e.Args[0])
	case core.Index:
		path, _, _ = l.trace(e.Args[0])
		return path, false, true
	case core.Field:
		path, exact, closed = l.trace(e.Args[0])
		in := seen(e.Args[0].Type)
		if path == "" || !exact || closed || !l.record(in) {
			return path, false, true
		}
		return path + core.PartOf + e.Name, true, l.prog.Type(in.Name).Machine[0].Fields[e.Index].Boxed
	}
	return "", false, true
}

// only gives the path of a value whose case has nothing with memory but the field e, such as
// x for the value of an Ok. If that goes, nothing is left to be given up.
func (l *lives) only(e *core.Expr) string {
	if e.Kind != core.Field {
		return ""
	}
	in := seen(e.Args[0].Type)
	if in == nil || in.Kind != core.Named {
		return ""
	}
	path, exact, closed := l.trace(e.Args[0])
	if d := l.prog.Type(in.Name); !exact || closed || d.Struct || d.Shared || d.Mixed || d.Drop != "" {
		return ""
	}
	for i, f := range l.prog.Type(in.Name).Machine[e.Variant].Fields {
		if (f.Mode != core.Ref && l.owns(f.Type)) != (i == e.Index) {
			return ""
		}
	}
	return path
}

func isPlace(e *core.Expr) bool {
	return e.Kind == core.Var || e.Kind == core.Field || e.Kind == core.Index || e.Kind == core.Shown
}

func rootOf(path string) string {
	root, _, _ := strings.Cut(path, core.PartOf)
	return root
}

// within says that path is of or a part of it.
func within(path, of string) bool {
	return strings.HasPrefix(path, of) && (len(path) == len(of) || path[len(of):][:1] == core.PartOf)
}

func touch(a, b string) bool { return within(a, b) || within(b, a) }

// at gives the cells that a path has something to do with.
func (l *lives) at(path string) set {
	out := l.none()
	for _, i := range l.of[rootOf(path)] {
		if touch(l.cells[i], path) {
			out.put(i)
		}
	}
	return out
}

// needs gives the cells that must be there for an expression to be worked out.
func (l *lives) needs(e *core.Expr) set {
	if e == nil {
		return l.none()
	}
	if s, ok := l.reads[e]; ok {
		return s
	}
	out := l.none()
	l.spots(e, func(s *spot) {
		for i, w := range s.cells {
			out[i] |= w
		}
	})
	l.reads[e] = out
	return out
}

// spot is a place that an expression names, with the way that leads to it.
type spot struct {
	path  string
	exact bool
	cells set
	way   []step
}

type step struct {
	e  *core.Expr
	at int // which part of the one before it this is
}

// spots visits the places in e. Of x.a[i] that is the whole, and i.
func (l *lives) spots(e *core.Expr, visit func(*spot)) { l.spotsIn(e, 0, nil, visit) }

func (l *lives) spotsIn(e *core.Expr, at int, way []step, visit func(*spot)) {
	way = append(way[:len(way):len(way)], step{e, at})
	if !isPlace(e) {
		for i, a := range e.Args {
			l.spotsIn(a, i, way, visit)
		}
		return
	}
	if path, exact, _ := l.trace(e); path != "" {
		visit(&spot{path, exact, l.uses(e, path, exact), way})
	}
	for in := e; isPlace(in) && len(in.Args) > 0; in = in.Args[0] {
		if in.Kind == core.Index {
			l.spotsIn(in.Args[1], 1, append(way[:len(way):len(way)], step{in, 0}), visit)
		}
		if !isPlace(in.Args[0]) {
			l.spotsIn(in.Args[0], 0, append(way[:len(way):len(way)], step{in, 0}), visit)
		}
	}
}

// uses gives the cells that a place needs. A number in a record, or a view, lies in the words
// of the variable, which stay when the memory of the record goes.
func (l *lives) uses(e *core.Expr, path string, exact bool) set {
	out := l.none()
	if s := l.seen[rootOf(path)]; s != nil {
		out = out.with(s)
	}
	if exact && !l.owns(e.Type) && l.type_(path) != nil && !l.owns(l.type_(path)) {
		return out
	}
	return out.with(l.at(path))
}

// type_ gives the type of what a path names, which may begin at a view, or nil.
func (l *lives) type_(path string) *core.Type {
	steps := strings.Split(path, core.PartOf)
	p, ok := l.fn.Locals[steps[0]]
	if !ok {
		return nil
	}
	t := p.Type
	for _, n := range steps[1:] {
		of := l.prog.Type(seen(t).Name).Machine[0].Fields
		t = of[slices.IndexFunc(of, func(q core.Param) bool { return q.Name == n })].Type
	}
	return t
}

// place writes a path as an expression.
func (l *lives) place(path string, pos core.Pos) *core.Expr {
	root, fields, _ := l.prog.Part(l.fn, path)
	e := &core.Expr{Kind: core.Var, Pos: pos, Name: root, Type: l.fn.Locals[root].Type}
	for _, i := range fields {
		f := l.prog.Type(e.Type.Name).Machine[0].Fields[i]
		e = &core.Expr{Kind: core.Field, Pos: pos, Name: f.Name, Index: i, Type: f.Type, Args: []*core.Expr{e}}
	}
	return e
}

// look finds out all that lives knows of a function, as its body is now.
func (l *lives) look() {
	l.cells, l.of, l.parts, l.bound = nil, map[string][]int{}, map[string]bool{}, map[string]bool{}
	l.looks, l.seen, l.reads = map[string]map[string]bool{}, map[string]set{}, map[*core.Expr]set{}
	l.after, l.mid, l.start = map[*core.Stmt]set{}, map[*core.Stmt]set{}, map[any]set{}
	parted := func(path string) {
		if !strings.Contains(path, core.PartOf) || !l.owns(l.type_(path)) {
			return
		}
		for i := range path {
			if path[i:i+1] == core.PartOf {
				l.parts[path[:i]] = true
			}
		}
	}
	statements(l.fn.Body, func(s *core.Stmt) {
		for _, n := range s.Drops {
			parted(n)
		}
	}, func(e *core.Expr) {
		switch {
		case e.Kind == core.All || e.Kind == core.Any || e.Kind == core.Each:
			l.bound[e.Name] = true
		case e.Kind == core.Field && e.Move:
			if path, exact, _ := l.trace(e); exact {
				parted(path)
			} else {
				parted(l.only(e))
			}
		case isClone(e):
			if path, exact, _ := l.trace(e.Args[0].Args[0]); exact {
				parted(path)
			} else {
				parted(l.only(e.Args[0].Args[0]))
			}
		case e.Kind == core.Call:
			for _, a := range e.Args {
				if a.Kind == core.Borrow && !a.Mut {
					if path, exact, _ := l.trace(a.Args[0]); exact {
						parted(path)
					}
				}
			}
		}
	})
	var add func(root, path string, t *core.Type)
	add = func(root, path string, t *core.Type) {
		if l.parts[path] && l.record(t) {
			for _, f := range l.prog.Type(t.Name).Machine[0].Fields {
				if f.Mode != core.Ref && l.owns(f.Type) {
					add(root, path+core.PartOf+f.Name, f.Type)
				}
			}
			return
		}
		l.of[root] = append(l.of[root], len(l.cells))
		l.cells = append(l.cells, path)
	}
	for _, n := range slices.Sorted(maps.Keys(l.fn.Locals)) {
		if l.followed(n) {
			add(n, n, l.fn.Locals[n].Type)
		}
	}
	l.lookers()
	l.loops = nil
	l.block(l.fn.Body, l.none())
}

func isClone(e *core.Expr) bool {
	return e.Kind == core.Builtin && e.Name == "clone" && e.Args[0].Kind == core.Borrow && !e.Args[0].Type.IsEnd() && e.Args[0].Type.Kind != core.Atomic
}

// lookers finds out where each variable may look.
func (l *lives) lookers() {
	into := func(name string, from map[string]bool) {
		if len(from) == 0 {
			return
		}
		if l.looks[name] == nil {
			l.looks[name] = map[string]bool{}
		}
		maps.Copy(l.looks[name], from)
	}
	looks := func(name string) bool {
		p, ok := l.fn.Locals[name]
		return ok && (p.Mode != core.Own || l.views(p.Type))
	}
	gets := func(name string) bool { // what a change puts into a value is only a view if its type has some
		p, ok := l.fn.Locals[name]
		return ok && l.views(p.Type)
	}
	statements(l.fn.Body, func(s *core.Stmt) {
		switch s.Kind {
		case core.Let:
			if s.Expr != nil && looks(s.Name) {
				into(s.Name, l.shown(s.Expr))
			}
		case core.Assign:
			if path, _, _ := l.trace(s.Place); path != "" && gets(rootOf(path)) {
				into(rootOf(path), l.shown(s.Expr))
			}
		case core.Match:
			for _, a := range s.Arms {
				for _, n := range a.Binds {
					if looks(n) {
						into(n, l.shown(s.Expr))
					}
				}
			}
		}
	}, func(e *core.Expr) {
		switch e.Kind {
		case core.All, core.Any, core.Each:
			if e.Args[0].Type.IsSeq() {
				into(e.Name, l.shown(e.Args[0]))
			}
		case core.Call, core.Builtin:
			for i, a := range e.Args {
				if !a.Mut || a.Kind != core.Borrow {
					continue
				}
				path, _, _ := l.trace(a.Args[0])
				if path == "" || !gets(rootOf(path)) {
					continue
				}
				for k, b := range e.Args {
					if k != i {
						into(rootOf(path), l.shown(b))
					}
				}
			}
		}
	})
	for more := true; more; {
		more = false
		for _, paths := range l.looks {
			n := len(paths)
			for _, p := range slices.Collect(maps.Keys(paths)) {
				maps.Copy(paths, l.looks[rootOf(p)])
			}
			more = more || len(paths) > n
		}
	}
	for n, paths := range l.looks {
		s := l.none()
		for p := range paths {
			s = s.with(l.at(p))
		}
		l.seen[n] = s
	}
}

// shown gives all that the value of an expression may look into. A value of a type that has no
// views looks nowhere, unless it is a place, which whoever is lent it reads there.
func (l *lives) shown(e *core.Expr) map[string]bool {
	out := map[string]bool{}
	var walk func(e *core.Expr)
	walk = func(e *core.Expr) {
		switch {
		case isPlace(e):
			if path, _, _ := l.trace(e); path != "" {
				out[path] = true
				return
			}
			for isPlace(e) {
				e = e.Args[0]
			}
			walk(e)
		case e.Kind == core.Borrow || e.Kind == core.SliceOf:
			walk(e.Args[0])
		case e.Kind == core.Start:
			for _, a := range e.Args[0].Args {
				walk(a)
			}
		case !l.views(e.Type):
		case e.Kind == core.Call && l.prog.Fn(e.Name).Looks != nil:
			f := l.prog.Fn(e.Name)
			for i, a := range e.Args {
				if p := f.Params[i].Name; slices.ContainsFunc(f.Looks[""], func(n string) bool { return strings.TrimPrefix(n, "^") == p }) {
					walk(a)
				}
			}
		default:
			for _, a := range e.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// ending gives what has to be there when the values are given up that lives does not follow: one
// may wait for a coroutine that still reads something, or have a drop that does.
func (l *lives) ending(names []string) set {
	out := l.none()
	for _, n := range names {
		if root := rootOf(n); l.seen[root] != nil && !l.quiet(l.fn.Locals[root].Type) {
			out = out.with(l.seen[root])
		}
	}
	return out
}

func skipped(s *core.Stmt) bool { return s.Ghost || s.Kind == core.Assert }

// block goes through statements from the last to the first. It is given what is needed behind
// them, and gives what is needed ahead of them.
func (l *lives) block(b []*core.Stmt, live set) set {
	for _, s := range slices.Backward(b) {
		if !skipped(s) {
			l.after[s] = live
			live = l.stmt(s, live)
		}
	}
	return live
}

func (l *lives) stmt(s *core.Stmt, live set) set {
	mine := func(name string) set { return l.at(name) }
	switch s.Kind {
	case core.Let:
		live = live.without(mine(s.Name))
	case core.Assign:
		if s.Place.Kind == core.Var && l.followed(s.Place.Name) {
			live = live.without(mine(s.Place.Name))
		} else {
			live = live.with(l.needs(s.Place))
		}
	case core.Free:
		live = live.with(l.ending(s.Drops))
	case core.Block:
		return l.block(s.Then, live)
	case core.If:
		l.start[&s.Else] = l.block(s.Else, live) // first, as a Lead asks for it
		if s.Leads {
			if l.led == nil {
				l.led = map[string]set{}
			}
			l.led[s.Name] = l.start[&s.Else]
		}
		l.start[&s.Then] = l.block(s.Then, live)
		if live = l.start[&s.Then]; !s.Leads {
			live = live.with(l.start[&s.Else])
		}
	case core.While:
		head := l.needs(s.Expr)
		if !s.Expr.Endless() {
			head = head.with(live)
		}
		l.loops = append(l.loops, s)
		for {
			l.start[s] = head
			begins := l.block(s.Then, head)
			l.start[&s.Then] = begins
			next := head.with(begins)
			if slices.Equal(next, head) {
				break
			}
			head = next
		}
		l.loops = l.loops[:len(l.loops)-1]
		return head
	case core.Match:
		live = l.none()
		for _, a := range s.Arms {
			begins := l.block(a.Body, l.after[s])
			l.start[a] = begins
			for _, n := range a.Binds {
				begins = begins.without(mine(n))
			}
			live = live.with(begins)
		}
	case core.Lead:
		live = l.led[s.Name].with(l.ending(s.Drops))
	case core.Break:
		live = l.after[l.loops[len(l.loops)-1]].with(l.ending(s.Drops))
	case core.Continue:
		live = l.start[l.loops[len(l.loops)-1]].with(l.ending(s.Drops))
	case core.Return:
		live = l.ending(s.Drops)
	}
	l.mid[s] = live
	return live.with(l.needs(s.Expr))
}

// ahead says that all of what u reads is done with before the value at o is worked out, in the
// order in which value goes through an expression. What u gives is done with where a value is
// made of it that does not look at it any more.
func (l *lives) ahead(u, o []step) bool {
	n := len(u) - 1
	for ; n >= 0 && !l.settled(u[n].e); n-- {
	}
	if n < 0 {
		return false
	}
	for i := 0; ; i++ {
		if i > n {
			return false // o is a part of what reads it
		}
		if i >= len(o) {
			return true // u is a part of o itself, such as the place in a list
		}
		if u[i] == o[i] {
			continue
		}
		if i == 0 {
			return false
		}
		in := u[i-1].e
		switch in.Kind {
		case core.Builtin: // the place that it changes comes last
			return u[i].at > 0 && u[i].at < o[i].at
		case core.Call:
			return u[i].at < o[i].at && l.prog.Fn(in.Name).Params[u[i].at].Mode != core.MutRef
		case core.Var, core.Field, core.Index, core.Shown:
			return false
		}
		return u[i].at < o[i].at
	}
}

func (l *lives) settled(e *core.Expr) bool {
	if e.Kind == core.Borrow || e.Kind == core.SliceOf || e.Kind == core.Start || l.views(e.Type) {
		return false
	}
	return !isPlace(e) || !l.owns(e.Type)
}

// once says that an expression at the end of this way is worked out exactly once with its
// statement.
func once(way []step) bool {
	for i, s := range way[:len(way)-1] {
		switch s.e.Kind {
		case core.Cond, core.And, core.Or:
			if way[i+1].at > 0 {
				return false
			}
		case core.All, core.Any, core.Each:
			return false
		}
	}
	return true
}
