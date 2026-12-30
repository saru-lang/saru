package ir

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// settle gives up values where nobody needs them any more, instead of where the program text has
// their end. It goes through the code as it runs, and knows of each cell whether it has its value
// there. What has one and is not needed behind a statement goes there, or where a way begins on
// which nobody needs it. So at each place there is what is needed and nothing else, and all ways
// that meet have the same.
type settling struct {
	*lives
	rings []*ring
	leads map[string]set // what is there where a Lead goes to
	wrong string
}

// ring is a loop with what is there at its head, and where it was left by a break.
type ring struct {
	s     *core.Stmt
	head  set
	own   set // what is declared within, and so ends with each round
	left  set
	isOut bool
}

// settle says whether the function has the new ends. If not, its text is not to be used.
func (l *lives) settle() bool {
	d := &settling{lives: l, leads: map[string]set{}}
	has := l.none()
	for _, p := range l.fn.Params {
		if l.ends(p.Name) {
			has = has.with(l.at(p.Name))
		}
	}
	begins := l.none()
	if at := slices.IndexFunc(l.fn.Body, func(s *core.Stmt) bool { return !skipped(s) }); at >= 0 {
		begins = l.block(l.fn.Body, l.none())
	}
	body, _, _ := d.begin(l.fn.Body, begins, has, l.fn.Pos)
	if d.wrong != "" {
		if Careful {
			panic(l.fn.Name + ": " + d.wrong)
		}
		return false
	}
	l.fn.Body = body
	return true
}

// free is a statement that gives up cells, or none.
func (d *settling) free(gone set, pos core.Pos) []*core.Stmt {
	if gone.empty() {
		return nil
	}
	return []*core.Stmt{{Kind: core.Free, Pos: pos, Drops: d.names(gone)}}
}

// names gives those of some cells, with one name for all that make up a value.
func (d *settling) names(gone set) (out []string) {
	var walk func(path string)
	walk = func(path string) {
		at := d.at(path)
		switch {
		case !at.meets(gone):
		case at.without(gone).empty():
			out = append(out, path)
		default:
			for _, f := range d.prog.Type(d.type_(path).Name).Machine[0].Fields {
				if f.Mode != core.Ref && d.owns(f.Type) {
					walk(path + core.PartOf + f.Name)
				}
			}
		}
	}
	var roots []string
	for i, c := range d.cells {
		if r := rootOf(c); gone.has(i) && !slices.Contains(roots, r) {
			roots = append(roots, r)
		}
	}
	for _, r := range roots {
		walk(r)
	}
	return out
}

// others are the names among those given that end where the program text says. A copy that has
// become one more name for something is given up by nobody.
func (d *settling) others(names []string) (out []string) {
	for _, n := range names {
		if r := rootOf(n); !d.ends(r) && d.fn.Locals[r].Mode == core.Own {
			out = append(out, n)
		}
	}
	return out
}

// has gives the cells of a variable, if it ends where nobody needs it any more.
func (d *settling) has(name string) set {
	if !d.ends(name) {
		return d.none()
	}
	return d.at(name)
}

// idle says that the next statement changes nothing that is in a Shared, and waits for no other
// coroutine that could. So nothing is copied there because a value has an owner more.
func (d *settling) idle(b []*core.Stmt) bool {
	at := slices.IndexFunc(b, func(s *core.Stmt) bool { return !skipped(s) })
	if at < 0 {
		return false
	}
	switch s := b[at]; s.Kind {
	case core.Let, core.Assign, core.Do, core.Return, core.Break, core.Continue:
		return !d.stirs(s.Expr) && !d.stirs(s.Place)
	}
	return false
}

func (d *settling) begin(b []*core.Stmt, needed, has set, pos core.Pos) (out []*core.Stmt, left set, falls bool) {
	gone := has.without(needed)
	if d.idle(b) {
		gone = d.none()
	}
	out, left, falls = d.block(b, has.without(gone))
	return append(d.free(gone, pos), out...), left, falls
}

func (d *settling) block(b []*core.Stmt, has set) (out []*core.Stmt, left set, falls bool) {
	for i, s := range b {
		if skipped(s) { // an assert still counts for how large a function is
			out = append(out, s)
			continue
		}
		var keep bool
		if has, keep, falls = d.stmt(s, has); keep {
			out = append(out, s)
		}
		if !falls {
			return out, has, false
		}
		if d.idle(b[i+1:]) {
			continue // what is given up here can go with what the next statement gives up
		}
		gone := has.without(d.after[s])
		out, has = append(out, d.free(gone, s.Pos)...), has.without(gone)
	}
	return out, has, true
}

// goes gives the cells that an expression moves away.
func (d *settling) goes(e *core.Expr) set {
	out := d.none()
	var walk func(e *core.Expr)
	walk = func(e *core.Expr) {
		if e.Move && isPlace(e) {
			if path, exact, _ := d.trace(e); exact && d.owns(d.type_(path)) {
				out = out.with(d.at(path))
			} else if path := d.only(e); path != "" {
				out = out.with(d.at(path))
			}
		}
		for _, a := range e.Args {
			walk(a)
		}
	}
	if e != nil {
		walk(e)
	}
	return out
}

func (d *settling) stmt(s *core.Stmt, has set) (left set, keep, falls bool) {
	has = has.without(d.goes(s.Expr))
	switch s.Kind {
	case core.Let:
		if !s.Later {
			has = has.with(d.has(s.Name))
		}
	case core.Assign:
		if s.Place.Kind != core.Var || !d.ends(s.Place.Name) {
			break
		}
		at := d.at(s.Place.Name)
		old := at.without(at.without(has))
		s.DropOld, s.Drops = false, nil
		if slices.Equal(old, at) {
			s.DropOld = true
		} else if !old.empty() {
			s.Drops = d.names(old)
		}
		has = has.with(at)
	case core.Free:
		s.Drops = d.others(s.Drops)
		return has, len(s.Drops) > 0, true
	case core.Block:
		s.Then, has, falls = d.block(s.Then, has)
		return has, len(s.Then) > 0, falls
	case core.If:
		if s.Leads {
			yes := d.way(s.Then, d.start[&s.Then], has, s.Pos)
			in := d.none() // nobody comes to Else
			if to, some := d.leads[s.Name]; some {
				in = to
			}
			ends := []way{yes, d.way(s.Else, d.start[&s.Else], in, s.Pos)}
			has, falls = d.meet(ends, s.Pos)
			s.Then, s.Else = ends[0].body, ends[1].body
			return has, true, falls
		}
		ends := []way{d.way(s.Then, d.start[&s.Then], has, s.Pos), d.way(s.Else, d.start[&s.Else], has, s.Pos)}
		has, falls = d.meet(ends, s.Pos)
		s.Then, s.Else = ends[0].body, ends[1].body
		return has, true, falls
	case core.Match:
		if s.Move && s.Expr.Kind == core.Var {
			has = has.without(d.at(s.Expr.Name))
		}
		var ends []way
		for _, a := range s.Arms {
			in := has
			if s.Move {
				for _, n := range a.Binds {
					if n != "_" {
						in = in.with(d.has(n))
					}
				}
			}
			ends = append(ends, d.way(a.Body, d.start[a], in, a.Pos))
		}
		has, falls = d.meet(ends, s.Pos)
		for i, a := range s.Arms {
			a.Body = ends[i].body
		}
		return has, true, falls
	case core.While:
		return d.loop(s, has)
	case core.Lead:
		gone := has.without(d.led[s.Name])
		s.Drops = append(d.others(s.Drops), d.names(gone)...)
		has = has.without(gone)
		if to, some := d.leads[s.Name]; some {
			d.same(has, to)
		}
		d.leads[s.Name] = has
		return has, true, false
	case core.Break, core.Continue:
		r := d.rings[len(d.rings)-1]
		to := d.after[r.s]
		if s.Kind == core.Continue {
			to = d.start[r.s]
		}
		gone := has.without(to.without(r.own))
		s.Drops = append(d.others(s.Drops), d.names(gone)...)
		has = has.without(gone)
		if s.Kind == core.Continue {
			d.same(has, r.head)
		} else if r.isOut {
			d.same(has, r.left)
		} else {
			r.left, r.isOut = has, true
		}
		return has, true, false
	case core.Return:
		s.Drops = append(d.others(s.Drops), d.names(has)...)
		return d.none(), true, false
	}
	return has, true, true
}

func (d *settling) same(a, b set) {
	if !slices.Equal(a, b) {
		d.wrong = fmt.Sprintf("a loop has %v at one place and %v at the other", d.names(a.without(b)), d.names(b.without(a)))
	}
}

func (d *settling) loop(s *core.Stmt, has set) (left set, keep, falls bool) {
	r := &ring{s: s, head: has, own: d.none()}
	statements(s.Then, func(in *core.Stmt) {
		if in.Kind == core.Let {
			r.own = r.own.with(d.has(in.Name))
		}
		for _, a := range in.Arms {
			for _, n := range a.Binds {
				r.own = r.own.with(d.has(n))
			}
		}
	}, func(*core.Expr) {})
	d.rings = append(d.rings, r)
	body, ends, falls := d.begin(s.Then, d.start[&s.Then], has, s.Pos)
	d.rings = d.rings[:len(d.rings)-1]
	if s.Then = body; falls {
		over := ends.without(ends.without(r.own))
		s.Then = append(s.Then, d.free(over, s.Pos)...)
		d.same(ends.without(over), has)
	}
	if s.Expr.Endless() {
		return r.left, true, r.isOut
	}
	gone := has.without(d.after[s])
	if r.isOut {
		s.Else = d.free(gone, s.Pos)
		has = has.without(gone)
		d.same(has, r.left)
	}
	return has, true, true
}

// way is one of several ways that begin and end at the same places.
type way struct {
	body  []*core.Stmt
	has   set
	falls bool
}

func (d *settling) way(b []*core.Stmt, needed, has set, pos core.Pos) way {
	body, left, falls := d.begin(b, needed, has, pos)
	return way{body, left, falls}
}

// meet has all ways that come to their end have the same there. One that has more had it given
// up at its end in the program text as well.
func (d *settling) meet(ends []way, pos core.Pos) (has set, falls bool) {
	for _, w := range ends {
		if !w.falls {
			continue
		}
		if !falls {
			has, falls = w.has, true
			continue
		}
		has = has.without(has.without(w.has))
	}
	if !falls {
		return d.none(), false
	}
	for i, w := range ends {
		if w.falls {
			ends[i].body = append(w.body, d.free(w.has.without(has), pos)...)
		}
	}
	return has, true
}
