package frontend

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A view may be stored and returned, so the compiler follows where each one
// looks. Whatever changes, moves or frees the memory behind a view ends it,
// and using it after that is refused. A view therefore always shows the value
// it had when it was made, which is what proofs take it for.
//
// Two things are known of a value: what it looks at itself, if it is a view, and where
// the views look that are in it, or in what it shows. A view that is read out of a
// list, a record or a choice is a copy. It looks where the views in there look, and
// not into what held it, so it stays when that goes.

// source is memory that a view may look into: a variable and the way from it
// to a part. The views that a parameter came in with look into memory of the
// caller, which outlives the call; their root is the name after a caret.
type source struct{ root, path string }

// sources is a set, and most have one or two. None is changed once it is made, so several
// places can hold the same one.
type sources []source

// nowhere is what add gives for two that have nothing. It is not nil, as nil is what a
// variable without coroutines has.
var nowhere = sources{}

func (s sources) add(t sources) sources {
	out := s[:len(s):len(s)] // so that append makes a new one
	for _, x := range t {
		if !slices.Contains(out, x) {
			out = append(out, x)
		}
	}
	if out == nil {
		return nowhere
	}
	return out
}

// into narrows sources to a part. All elements of a sequence count as one.
func (s sources) into(part string) sources {
	out := make(sources, 0, len(s))
	for _, x := range s {
		if !strings.HasSuffix(x.path, "*") {
			x.path += "." + part
		}
		if !slices.Contains(out, x) {
			out = append(out, x)
		}
	}
	return out
}

func (s sources) overlap(t sources) bool {
	for _, a := range s {
		if t.meets(a) {
			return true
		}
	}
	return false
}

func (s sources) meets(x source) bool {
	return slices.ContainsFunc(s, x.overlaps)
}

// overlaps says that one of two is the other or a part of it.
func (a source) overlaps(b source) bool {
	if a.root != b.root {
		return false
	}
	if len(a.path) > len(b.path) {
		a, b = b, a
	}
	return strings.HasPrefix(b.path, a.path) && (len(a.path) == len(b.path) || b.path[len(a.path)] == '.')
}

// looks says where a value looks: at what itself, if it is a view, and where the
// views in it do. Views in views are not told apart further.
type looks struct{ at, in sources }

// all gives everything that has to stay for the value to be of use.
func (l looks) all() sources { return l.at.add(l.in) }

func (l looks) add(m looks) looks { return looks{l.at.add(m.at), l.in.add(m.in)} }

// tracker follows the views of one function.
type tracker struct {
	prog  *core.Program
	calls map[string][]string
	fn    *core.Fn
	// views says where a variable looks, base where the memory is that a match lets
	// a variable stand for.
	views map[string]looks
	base  map[string]sources
	// kept has what the parameters that change look at where the function ends, and
	// what it gives.
	kept map[string]sources
	// coroutines says what is lent to the coroutines in a variable.
	coroutines map[string]sources
	// ended says why a variable can no longer be used.
	ended map[string]string
	// gone has the memory whose value was moved away or freed. The checker refuses
	// what reads it in the order of the program text, and this in the order in which
	// the code runs, where a value that is only lent is made ahead of its statement.
	gone map[source]string
	// moves has what the statement at hand has moved so far.
	moves  []sources
	breaks []*breakPoint
}

// breakPoint joins the ways out of a loop.
type breakPoint struct {
	*tracker
	reached bool
	next    *breakPoint // joins the ways to the next round that a continue takes
}

func newBreakPoint(t *tracker) *breakPoint {
	return &breakPoint{tracker: &tracker{views: map[string]looks{}, base: maps.Clone(t.base), coroutines: map[string]sources{}, ended: map[string]string{}, gone: map[source]string{}}}
}

func (c *checker) borrows() {
	order := slices.DeleteFunc(slices.Clone(c.prog.Fns), func(f *core.Fn) bool { return f.Proof || f.Extern })
	slices.SortStableFunc(order, func(a, b *core.Fn) int { return a.Group - b.Group })
	for len(order) > 0 {
		n := 1
		for n < len(order) && order[n].Group == order[0].Group {
			n++
		}
		c.borrowsOf(order[:n])
		order = order[n:]
	}
}

// borrowsOf checks functions that may call each other. What a call of one of them can
// look into is taken for as little as possible at first, and all are checked
// again for as long as one turns out to give more. So it is known in the end for
// a call that has some depth if it is known for those that are less deep.
func (c *checker) borrowsOf(fs []*core.Fn) {
	for _, f := range fs {
		f.Looks = map[string][]string{}
	}
	wrong := map[*core.Fn]bool{}
	for more := true; more; {
		more = false
		for _, f := range fs {
			if wrong[f] {
				continue
			}
			wrong[f] = !c.tried(func() {
				if looks := c.looksOf(f); !maps.EqualFunc(looks, f.Looks, slices.Equal) {
					f.Looks, more = looks, true
				}
			})
		}
	}
}

// looksOf checks one function, and gives what a call of it can look into.
func (c *checker) looksOf(f *core.Fn) map[string][]string {
	prog := c.prog
	t := &tracker{prog: prog, calls: c.calls, fn: f, views: map[string]looks{}, base: map[string]sources{}, coroutines: map[string]sources{}, ended: map[string]string{}, kept: map[string]sources{}, gone: map[source]string{}}
	for _, p := range f.Params {
		if p.Ghost || !prog.Views(p.Type) {
			continue
		}
		// A name alone is the memory that the caller lends, and one after a caret
		// where the views in there look.
		l := looks{in: sources{{"^" + p.Name, ""}}}
		if p.Type.IsView() {
			l.at = sources{{p.Name, ""}}
			if !prog.Views(p.Type.Elem) {
				l.in = nil
			}
		}
		t.views[p.Name] = l
	}
	if t.block(f.Body) {
		t.leave(f.Pos)
	}
	out := map[string][]string{}
	for n, s := range t.kept {
		var roots []string
		for _, x := range s {
			roots = append(roots, x.root)
		}
		slices.Sort(roots)
		out[n] = slices.Compact(roots)
	}
	return out
}

func (t *tracker) fork() *tracker {
	u := *t
	u.views, u.base, u.coroutines, u.ended, u.gone = maps.Clone(t.views), maps.Clone(t.base), maps.Clone(t.coroutines), maps.Clone(t.ended), maps.Clone(t.gone)
	return &u
}

// join adds what may hold on another way to the same place. It says whether
// that is news.
func (t *tracker) join(u *tracker) (news bool) {
	for n, l := range u.views {
		old := t.views[n]
		if more := old.add(l); len(more.at) > len(old.at) || len(more.in) > len(old.in) {
			t.views[n] = more
			news = true
		}
	}
	for n, s := range u.coroutines {
		if old := t.coroutines[n]; len(old.add(s)) > len(old) {
			t.coroutines[n] = old.add(s)
			news = true
		}
	}
	for n, why := range u.ended {
		if _, ok := t.ended[n]; !ok {
			t.ended[n] = why
			news = true
		}
	}
	for s, why := range u.gone {
		if _, ok := t.gone[s]; !ok {
			t.gone[s] = why
			news = true
		}
	}
	return news
}

func (t *tracker) become(u *tracker) {
	t.views, t.base, t.coroutines, t.ended, t.gone = u.views, u.base, u.coroutines, u.ended, u.gone
}

// fresh says that a variable has a new value.
func (t *tracker) fresh(name string) {
	delete(t.ended, name)
	maps.DeleteFunc(t.gone, func(s source, _ string) bool { return s.root == name })
}

func (t *tracker) local(name string) core.Param { return t.fn.Locals[name] }

// storage gives the memory that a place is in, or that a view looks into.
func (t *tracker) storage(e *core.Expr) sources {
	switch e.Kind {
	case core.Var, core.Field, core.Index:
		if e.Type.IsView() {
			return t.sees(e).at
		}
	case core.Shown:
		return t.sees(e.Args[0]).at
	}
	switch e.Kind {
	case core.Var:
		if b, ok := t.base[e.Name]; ok {
			return b
		}
		return sources{{e.Name, ""}}
	case core.Field:
		return t.storage(e.Args[0]).into(t.part(e))
	case core.Index:
		return t.storage(e.Args[0]).into("*")
	}
	return t.held(e)
}

// part names the part of a value that a field is, as match does it for that of
// a case.
func (t *tracker) part(e *core.Expr) string {
	if d := t.prog.Type(e.Args[0].Type.Name); d != nil && !d.Struct {
		return fmt.Sprintf("%d:%d", e.Variant, e.Index)
	}
	return fmt.Sprint(e.Index)
}

// cell gives the memory that a place itself takes, even when it holds a view.
func (t *tracker) cell(e *core.Expr) sources {
	if e.Type.IsView() {
		switch e.Kind {
		case core.Var:
			if t.local(e.Name).Mode == core.MutRef {
				return t.views[e.Name].at
			}
			return sources{{e.Name, ""}}
		case core.Field:
			return t.storage(e.Args[0]).into(t.part(e))
		case core.Index:
			return t.storage(e.Args[0]).into("*")
		}
	}
	return t.storage(e)
}

// changed gives the memory that a change of a place reaches. One that goes through
// a Shared may give that another value, and the one before may be gone then.
func (t *tracker) changed(e *core.Expr) sources {
	if s := through(e); s != nil {
		return t.storage(s)
	}
	return t.cell(e)
}

// through gives the value of the first share on the way to a place that changes,
// or nil.
func through(e *core.Expr) (out *core.Expr) {
	for ; e.Kind == core.Field || e.Kind == core.Index || e.Kind == core.Shown; e = e.Args[0] {
		if e.Apart {
			out = e
		}
	}
	return out
}

// held gives everything that a value looks at.
func (t *tracker) held(e *core.Expr) sources { return t.sees(e).all() }

// out gives what a value of type ty looks at that is read out of something whose
// views look into s.
func (t *tracker) out(ty *core.Type, s sources) looks {
	switch {
	case !t.prog.Views(ty):
		return looks{}
	case !ty.IsView():
		return looks{in: s}
	case !t.prog.Views(ty.Elem):
		return looks{at: s}
	}
	return looks{s, s}
}

// sees gives where a value looks.
func (t *tracker) sees(e *core.Expr) looks {
	if !t.prog.Views(e.Type) {
		return looks{}
	}
	switch e.Kind {
	case core.Var:
		return t.views[e.Name]
	case core.Shown, core.Field, core.Index:
		return t.out(e.Type, t.sees(e.Args[0]).in)
	case core.SliceOf, core.Borrow:
		in := e.Args[0]
		if !e.Type.IsView() {
			return looks{in: t.held(in)}
		}
		return looks{t.storage(in), t.sees(in).in}
	case core.Call:
		f := t.prog.Fn(e.Name)
		if f.Looks != nil {
			return t.out(e.Type, t.after(e, f, ""))
		}
		var out sources
		for i, p := range f.Params {
			if slices.Contains(f.From, p.Name) {
				lent, in := t.argument(e.Args[i])
				out = out.add(lent).add(in)
			}
		}
		return t.out(e.Type, out)
	case core.Start:
		var out sources
		for i, p := range t.prog.Fn(e.Args[0].Name).Params {
			if p.Type.IsEnd() {
				continue // the coroutine has it like the variable, however long that lives
			}
			if p.Mode == core.Own || t.prog.Owns(p.Type) || t.prog.Views(p.Type) { // the rest is copied
				out = out.add(t.read(e.Args[0].Args[i]))
			}
		}
		return looks{in: out}
	case core.Builtin:
		of := e.Args[0]
		if !awaits(e) {
			of = of.Args[0]
		}
		l := t.sees(of)
		if (e.Name == "clone" || e.Name == "replace") && e.Type.IsView() {
			return l // the clone of a view is one like it, and what was replaced is the view
		}
		return t.out(e.Type, l.in)
	case core.Cond:
		return t.sees(e.Args[1]).add(t.sees(e.Args[2]))
	case core.Each: // walk has said where the name looks that an element has in it
		return looks{in: t.held(e.Args[len(e.Args)-1])}
	case core.Make, core.ListOf:
		var out sources
		for _, a := range e.Args {
			if a.Kind == core.Borrow { // a nameless function holds it
				out = out.add(t.storage(a.Args[0])).add(t.held(a.Args[0]))
			}
			out = out.add(t.held(a))
		}
		return looks{in: out}
	}
	return looks{}
}

// after gives where the views look that are in what a call gives, or in one of the
// parameters that it changes.
func (t *tracker) after(e *core.Expr, f *core.Fn, name string) (out sources) {
	for i, p := range f.Params {
		if p.Ghost {
			continue
		}
		lent, in := t.argument(e.Args[i])
		if slices.Contains(f.Looks[name], p.Name) {
			out = out.add(lent)
		}
		if slices.Contains(f.Looks[name], "^"+p.Name) {
			out = out.add(in)
		}
	}
	return out
}

// argument gives the memory that a call can look into through an argument, and where
// the views look that are in there.
func (t *tracker) argument(a *core.Expr) (lent, in sources) {
	if a.Kind == core.Borrow {
		return t.storage(a.Args[0]), t.sees(a.Args[0]).in
	}
	l := t.sees(a)
	return l.at, l.in
}

// read gives all memory that a call may read through an argument.
func (t *tracker) read(a *core.Expr) sources {
	out := t.held(a)
	if a.Kind == core.Borrow {
		out = out.add(t.storage(a.Args[0])).add(t.held(a.Args[0]))
	}
	return out
}

// end marks the views into memory that is about to change.
func (t *tracker) end(s sources, pos core.Pos, why string) {
	t.lent(s, pos, why)
	for n, v := range t.views {
		if _, ok := t.ended[n]; !ok && t.local(n).Mode != core.MutRef && s.overlap(v.all()) {
			t.ended[n] = fmt.Sprintf("%s at line %d", why, pos.Line)
		}
	}
	for n, v := range t.base {
		if _, ok := t.ended[n]; !ok && s.overlap(v) {
			t.ended[n] = fmt.Sprintf("%s at line %d", why, pos.Line)
		}
	}
}

// plain gives a variable the name that the program text has for it.
func plain(name string) string {
	name = strings.TrimSuffix(name, partOfIt)
	if of, field, ok := strings.Cut(name, partOfIt); ok {
		return plain(of) + "." + strings.ReplaceAll(field, partOfIt, ".")
	}
	name = strings.TrimLeft(strings.Split(name, "'")[0], "^")
	if of, called, ok := strings.Cut(name, " "); ok && strings.HasPrefix(of, ".part") {
		if called == unwanted {
			return "this part"
		}
		return called
	}
	return name
}

// mentioned is plain for a message, where a value may have no name in the program text.
func mentioned(name string) string {
	if name = plain(name); strings.HasPrefix(name, ".held") || strings.HasPrefix(name, ".made") {
		return "a value made here"
	}
	return name
}

func shown(s sources) string {
	var names []string
	for _, x := range s {
		names = append(names, plain(x.root))
	}
	slices.Sort(names)
	return names[0]
}

func isPlace(e *core.Expr) bool {
	return e.Kind == core.Var || e.Kind == core.Field || e.Kind == core.Index || e.Kind == core.Shown
}

func (t *tracker) walk(e *core.Expr) {
	if isPlace(e) {
		t.present(e)
	}
	t.walkIn(e)
}

// present requires that nothing of what a place has was moved or freed.
func (t *tracker) present(e *core.Expr) {
	if n := core.Root(e); n == nil || n.Type.IsView() || t.base[n.Name] != nil {
		return // walk says when what it looks into has ended
	}
	if len(t.gone) == 0 {
		return
	}
	at := t.cell(e)
	for s, why := range t.gone {
		if at.meets(s) {
			core.Fail(e.Pos, "moved", "%s %s before this reads it", plain(s.root), why)
		}
	}
}

// walkIn is walk for what may be a part of a place.
func (t *tracker) walkIn(e *core.Expr) {
	if e.Kind == core.Var {
		if why, ok := t.ended[e.Name]; ok {
			if strings.HasPrefix(e.Name, listed) {
				core.Fail(e.Pos, "ended-view", "this loop goes over a list that %s; go over the indexes with range(len(...)) to change it meanwhile", why)
			}
			core.Fail(e.Pos, "ended-view", "%s looks into memory that %s", plain(e.Name), why)
		}
	}
	t.walkAll(e)
	switch {
	case e.Kind == core.Start:
		t.coroutines[starting] = t.coroutines[starting].add(t.held(e))
	case e.Kind == core.Var && e.Move:
		delete(t.coroutines, e.Name)
		t.leaves(e, sources{{e.Name, ""}})
	case e.Kind == core.Field && e.Move:
		for in := e.Args[0]; in.Kind == core.Field; in = in.Args[0] {
			if t.prog.Type(in.Args[0].Type.Name).Machine[in.Variant].Fields[in.Index].Boxed {
				core.Fail(e.Pos, "moved", "%s lies in memory of its own, because it can have a %s in it, and a part cannot be moved out of that; move it as a whole first, as in part = %s", asText(in), in.Args[0].Type, asText(in))
			}
		}
		t.leaves(e, t.storage(e))
	case e.Kind == core.Call:
		t.changes(e, t.prog.Fn(e.Name))
	case e.Kind == core.Builtin && e.Args[0].Mut:
		place := e.Args[0].Args[0]
		s := t.changed(place)
		for _, a := range e.Args[1:] {
			if s.overlap(t.held(a)) && !(e.Repeats() && through(place) == nil) {
				core.Fail(a.Pos, "aliasing", "%s is read and changed by one call", shown(s))
			}
		}
		if e.Name == "clear" && t.coroutines[place.Name] != nil {
			delete(t.views, place.Name) // it has waited for all of them
			delete(t.coroutines, place.Name)
		}
		h := sources(nil)
		for _, a := range e.Args[1:] {
			if e.Name == "append" { // the elements are copied, and not where they lie
				h = h.add(t.sees(a).in)
			} else {
				h = h.add(t.held(a))
			}
		}
		t.end(s, e.Pos, "was changed")
		t.gain(place, h)
	}
}

// leaves says that a value moves out of the memory at s.
func (t *tracker) leaves(e *core.Expr, s sources) {
	t.moves = append(t.moves, s)
	t.goes(s, e.Pos, "was moved away")
}

func (t *tracker) goes(s sources, pos core.Pos, why string) {
	t.end(s, pos, why)
	for _, x := range s {
		t.gone[x] = fmt.Sprintf("%s at line %d", why, pos.Line)
	}
}

// walkAll walks the parts of e. What one of them reads is still needed when the
// others have their values, so none of these can move it.
func (t *tracker) walkAll(e *core.Expr) {
	reads, moved := make([]sources, len(e.Args)), make([]sources, len(e.Args))
	for i, a := range e.Args {
		if t.prog.Unseen(e, i) {
			continue
		}
		if i == 1 && (e.Kind == core.Each || e.Kind == core.All || e.Kind == core.Any) {
			t.names(e)
		}
		before := len(t.moves)
		if i == 0 && isPlace(e) {
			t.walkIn(a)
		} else {
			t.walk(a)
		}
		for _, s := range t.moves[before:] {
			moved[i] = moved[i].add(s)
		}
		if reads[i] = t.read(a); !a.Move && isPlace(a) && t.prog.Owns(a.Type) {
			reads[i] = reads[i].add(t.storage(a))
		}
	}
	for i, s := range moved {
		if len(s) == 0 {
			continue // a table has thousands of parts, and most often none moves
		}
		for k, r := range reads {
			if i != k && s.overlap(r) {
				core.Fail(e.Args[k].Pos, "moved", "%s is read and moved by one expression; give what this reads or what the move gives a name in a line of its own", shown(s))
			}
		}
	}
}

// names says where the name looks that each element has in all, any or a list made with for: where
// it would look if it were read out of the list there.
func (t *tracker) names(e *core.Expr) {
	list, of := e.Args[0], t.fn.Locals[e.Name].Type
	if !list.Type.IsSeq() || !t.prog.Views(of) {
		return // a number of a range, or a value without views
	}
	t.fresh(e.Name)
	if in := t.sees(list).in; core.Same(of, list.Type.Elem) {
		t.views[e.Name] = t.out(of, in)
	} else {
		t.views[e.Name] = looks{t.storage(list).into("*"), in}
	}
}

// asks finds a function of the system that a function may call.
func (t *tracker) asks(name string, seen map[string]bool) string {
	if f := t.prog.Fn(name); f.Extern {
		return name
	} else if f.Talks {
		return "a channel in " + name
	} else if f.Varies {
		return "an Atomic in " + name
	}
	seen[name] = true
	for _, n := range t.calls["fn "+name] {
		if !seen[n] {
			if s := t.asks(n, seen); s != "" {
				return s
			}
		}
	}
	return ""
}

// gain records that a place now also holds views of s.
func (t *tracker) gain(place *core.Expr, s sources) {
	if len(s) > 0 && t.prog.Views(place.Type) {
		n := core.Root(place).Name
		t.views[n] = t.views[n].add(looks{in: s})
		t.hold(n)
	}
}

// hold takes note of what is lent to the coroutines that a variable now has.
func (t *tracker) hold(n string) {
	if p, ok := t.fn.Locals[n]; ok && p.Type.Coroutines() {
		t.coroutines[n] = t.views[n].all()
	}
}

func (t *tracker) changes(e *core.Expr, f *core.Fn) {
	reads := make([]sources, len(e.Args))
	var all sources
	for i, a := range e.Args {
		if f.Params[i].Ghost {
			continue
		}
		reads[i] = t.read(a)
		all = all.add(reads[i])
	}
	for i, p := range f.Params {
		if p.Mode != core.MutRef {
			continue
		}
		place := e.Args[i].Args[0]
		s, all := t.cell(place), t.changed(place)
		for k, a := range e.Args {
			// Two that change find the same value of a Shared.
			if k != i && (s.overlap(reads[k]) || !a.Mut && all.overlap(reads[k])) {
				core.Fail(e.Args[k].Pos, "aliasing", "%s is read and changed by one call", shown(s))
			}
		}
	}
	for i, p := range f.Params {
		if p.Mode == core.MutRef {
			t.end(t.changed(e.Args[i].Args[0]), e.Pos, "was changed")
		}
	}
	for i, p := range f.Params {
		if p.Mode != core.MutRef {
			continue
		}
		place, got := e.Args[i].Args[0], all
		if f.Looks != nil {
			got = t.after(e, f, p.Name)
		} else if into, sure := t.unknown(place.Type); !sure {
			got = nil
			for _, a := range e.Args {
				from, _ := t.unknown(a.Type)
				if slices.ContainsFunc(from, func(n string) bool { return slices.Contains(into, n) }) {
					_, in := t.argument(a)
					got = got.add(in)
				}
			}
		}
		t.gain(place, got)
	}
}

// unknown lists the types in a type of which nothing is known, and says whether
// a view is certain to be in it. If none is, all that it may come to hold are
// values of those types, which can only come from what speaks of them as well.
func (t *tracker) unknown(of *core.Type) (names []string, sure bool) {
	seen := map[string]bool{}
	var visit func(ty *core.Type)
	visit = func(ty *core.Type) {
		if ty == nil || seen[ty.String()] {
			return
		}
		seen[ty.String()] = true
		sure = sure || ty.IsView() && ty != of
		visit(ty.Elem)
		if ty.Kind != core.Named {
			return
		}
		d := t.prog.Type(ty.Name)
		if d.Opaque && !d.Owned {
			names = append(names, d.Name)
		}
		for _, x := range d.Speaks {
			visit(x)
		}
		for _, v := range d.Machine {
			for _, f := range v.Fields {
				if !f.Ghost {
					sure = sure || f.Mode == core.Ref
					visit(f.Type)
				}
			}
		}
	}
	visit(of)
	return names, sure
}

// block says whether the end of b can be reached.
func (t *tracker) block(b []*core.Stmt) bool {
	for _, s := range b {
		if s.Ghost {
			continue
		}
		if !t.stmt(s) {
			return false
		}
	}
	return true
}

func (t *tracker) stmt(s *core.Stmt) bool {
	free := func() {
		for _, n := range s.Drops {
			delete(t.coroutines, n)
			root, fields, _ := t.prog.Part(t.fn, n)
			at := source{root, ""}
			for _, i := range fields {
				at.path += fmt.Sprintf(".%d", i)
			}
			t.goes(sources{at}, s.Pos, "was freed")
		}
	}
	delete(t.coroutines, starting)
	t.moves = nil
	switch s.Kind {
	case core.Let:
		if s.Runs != nil {
			return t.block(s.Runs)
		}
		delete(t.views, s.Name)
		if !s.Later {
			t.walk(s.Expr)
			t.views[s.Name] = t.sees(s.Expr)
		}
		t.hold(s.Name)
		delete(t.base, s.Name)
		t.fresh(s.Name)
	case core.Assign:
		t.walk(s.Expr)
		h := t.sees(s.Expr)
		if s.Place.Kind != core.Var {
			t.walk(s.Place)
		}
		if h.all().overlap(t.changed(s.Place)) {
			core.Fail(s.Expr.Pos, "ended-view", "%s would look into memory that belongs to its value until now, which is freed here; give that value a name of its own first, or use a copy made with clone()", asText(s.Place))
		}
		t.end(t.changed(s.Place), s.Pos, "was changed")
		if n := s.Place.Name; s.Place.Kind == core.Var && t.local(n).Mode == core.Own {
			t.views[n] = h
			t.hold(n)
			t.fresh(n)
		} else if s.Place.Kind == core.Var && t.local(n).Mode == core.Ref {
			t.views[n] = h
			delete(t.ended, n)
		} else {
			t.gain(s.Place, h.all())
		}
	case core.Do:
		t.walk(s.Expr)
	case core.Free:
		free()
	case core.Block:
		return t.block(s.Then)
	case core.If:
		t.walk(s.Expr)
		no := t.fork()
		yes, other := t.block(s.Then), no.block(s.Else)
		if !yes {
			t.become(no)
		} else if other {
			t.join(no)
		}
		return yes || other
	case core.While:
		return t.loop(s)
	case core.Match:
		return t.match(s)
	case core.Lead:
		return false
	case core.Break:
		free()
		t.breaks[len(t.breaks)-1].leads(t)
		return false
	case core.Continue:
		free()
		t.breaks[len(t.breaks)-1].next.leads(t)
		return false
	case core.Return:
		if s.Expr != nil {
			t.walk(s.Expr)
		}
		if s.Expr != nil && !t.fn.Constant { // whose value lies in the program and is never freed
			h := t.held(s.Expr)
			t.kept[""] = t.kept[""].add(h)
			for _, x := range h {
				t.escapes(s.Pos, x)
			}
		}
		t.leave(s.Pos)
		return false
	}
	return true
}

func (b *breakPoint) leads(t *tracker) {
	b.reached = true
	b.join(t)
}

func (t *tracker) loop(s *core.Stmt) bool {
	after := newBreakPoint(t)
	after.next = newBreakPoint(t)
	t.breaks = append(t.breaks, after)
	for {
		delete(t.coroutines, starting)
		t.walk(s.Expr)
		body := t.fork()
		ends := body.block(s.Then)
		delete(body.coroutines, starting)
		more := ends && t.join(body)
		if after.next.reached {
			delete(after.next.coroutines, starting)
			more = t.join(after.next.tracker) || more
		}
		if !more {
			break
		}
	}
	t.breaks = t.breaks[:len(t.breaks)-1]
	if s.Expr.Endless() {
		t.become(after.tracker)
		return after.reached
	}
	t.join(after.tracker)
	return true
}

func (t *tracker) match(s *core.Stmt) bool {
	in, storage := t.sees(s.Expr).in, t.storage(s.Expr)
	t.walk(s.Expr)
	var end *tracker
	for _, a := range s.Arms {
		arm := t.fork()
		for i, n := range a.Binds {
			p, ok := t.fn.Locals[n]
			if n == "_" || !ok {
				continue
			}
			arm.fresh(n)
			delete(arm.base, n)
			delete(arm.views, n)
			if t.prog.Views(p.Type) {
				arm.views[n] = t.out(p.Type, in)
			}
			if p.Mode == core.Ref && !p.Type.IsView() {
				arm.base[n] = storage.into(fmt.Sprintf("%d:%d", a.Variant, i))
			}
		}
		if !arm.block(a.Body) {
			continue
		}
		if end == nil {
			end = arm
		} else {
			end.join(arm)
		}
	}
	if end == nil {
		return false
	}
	t.become(end)
	return true
}

// escapes requires that a view which leaves the function looks into memory
// that the caller has.
func (t *tracker) escapes(pos core.Pos, x source) {
	name := strings.TrimPrefix(x.root, "^")
	for _, p := range t.fn.Params {
		if p.Name != name || p.Mode == core.Own && x.root == name && !p.Type.IsView() {
			continue
		}
		if !slices.Contains(t.fn.From, name) {
			core.Fail(pos, "ended-view", "this returns a view of %s, which %s does not say; add it to its from clause", name, t.fn.Name)
		}
		return
	}
	if of := t.fn.Result; of.IsSeq() && of.Elem.IsView() {
		core.Fail(pos, "ended-view", "this returns views of %s, whose memory is freed here; give a List[%s] with a copy of each, made with clone()", mentioned(name), strings.TrimPrefix(of.Elem.Shown(), "view "))
	}
	core.Fail(pos, "ended-view", "this returns a view of %s, whose memory is freed here; return a copy made with clone()", mentioned(name))
}

// leave requires that nothing the caller gets back looks into memory that ends
// with the call.
func (t *tracker) leave(pos core.Pos) {
	for _, p := range t.fn.Params {
		if p.Mode != core.MutRef || !t.prog.Views(p.Type) {
			continue
		}
		t.kept[p.Name] = t.kept[p.Name].add(t.views[p.Name].all())
		for _, x := range t.views[p.Name].all() {
			name := strings.TrimPrefix(x.root, "^")
			ok := slices.ContainsFunc(t.fn.Params, func(q core.Param) bool {
				return q.Name == name && (q.Mode != core.Own || x.root != name || q.Type.IsView())
			})
			if !ok {
				core.Fail(pos, "ended-view", "%s would keep a view of %s, whose memory is freed here", p.Name, mentioned(name))
			}
		}
	}
}
