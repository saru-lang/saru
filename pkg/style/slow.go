package style

import (
	"fmt"
	"math/big"
	"path"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Slow gives the hints for functions that a program runs, or that the package gives to
// code, and that take far more steps than they need, as far as their form shows it for
// certain. One without an impl runs as spec.sa says it. mine tells the files to look at.
func Slow(prog *core.Program, mine func(file string) bool) (out []Hint) {
	seen := map[core.Pos]bool{}
	for _, f := range prog.Fns {
		if f.Proof || f.Extern || f.Constant || seen[f.Pos] || !mine(f.Pos.File) {
			continue
		}
		seen[f.Pos] = true
		s := &steps{fn: f, lists: map[string]*core.Expr{}, said: map[string]bool{}}
		s.block(f.Body, nil)
		if len(s.hints) == 0 { // one thing at a time
			s.again()
		}
		out = append(out, s.hints...)
	}
	slices.SortStableFunc(out, func(a, b Hint) int {
		if a.Pos.File != b.Pos.File {
			return strings.Compare(a.Pos.File, b.Pos.File)
		}
		return a.Pos.Line - b.Pos.Line
	})
	return out
}

// few is how many elements are searched as fast as a Set is asked.
const few = 8

type steps struct {
	fn    *core.Fn
	lists map[string]*core.Expr // what a loop goes over, by the name that it has there
	said  map[string]bool
	hints []Hint
}

// round is what happens for each element of a list.
type round struct {
	of    *core.Expr
	bound map[string]bool // the variables that are new in each round
	body  []*core.Stmt    // of a loop
}

func (s *steps) say(at core.Pos, what, instead string, more ...any) {
	text := fmt.Sprintf(what, more...)
	if s.said[text] {
		return
	}
	s.said[text] = true
	name, _, _ := strings.Cut(core.PlainName(s.fn.Name), "[")
	if path.Base(at.File) == "spec.sa" { // also with an impl that has no body
		name, instead = name+" runs as spec.sa says it, and", "write an impl: "+instead
	}
	s.hints = append(s.hints, Hint{at, Slowness, fmt.Sprintf("%s %s; %s (saru doc guide performance)", name, text, instead)})
}

func (s *steps) block(b []*core.Stmt, within []round) {
	for i, t := range b {
		if t.Ghost {
			continue
		}
		if t.Kind == core.Let && t.Expr != nil && strings.HasPrefix(t.Name, ".") {
			s.lists[t.Name] = t.Expr
		}
		s.look(t.Place, within)
		s.look(t.Expr, within)
		in := within
		if of := s.over(b, i); of != nil {
			r := round{of, map[string]bool{}, t.Then}
			names(t.Then, r.bound)
			for _, l := range b[:i] {
				if l.Kind == core.Let && l.Index {
					r.bound[l.Name] = true
				}
			}
			in = append(slices.Clip(within), r)
		}
		s.block(t.Then, in)
		s.block(t.Else, within)
		s.block(t.Runs, within)
		for _, a := range t.Arms {
			s.look(a.Guard, within)
			s.block(a.Body, within)
		}
	}
}

// over gives the list that the loop at a place goes over, or nil if it is none or goes on
// otherwise.
func (s *steps) over(b []*core.Stmt, at int) *core.Expr {
	if b[at].Kind != core.While || !slices.ContainsFunc(b[:at], func(l *core.Stmt) bool { return l.Kind == core.Let && l.Index }) {
		return nil
	}
	for _, l := range b[:at] {
		if l.Kind == core.Let && (strings.HasPrefix(l.Name, ".end") || strings.HasPrefix(l.Name, ".until")) && l.Expr != nil && l.Expr.Kind == core.Len {
			return s.list(l.Expr.Args[0])
		}
	}
	return nil
}

// names finds the variables that a block declares.
func names(b []*core.Stmt, into map[string]bool) {
	for _, t := range b {
		if t.Kind == core.Let {
			into[t.Name] = true
		}
		names(t.Then, into)
		names(t.Else, into)
		names(t.Runs, into)
		for _, a := range t.Arms {
			for _, n := range a.Binds {
				into[n] = true
			}
			names(a.Body, into)
		}
	}
}

// list gives the list itself for a view of it, or for the name that a loop has for it.
func (s *steps) list(e *core.Expr) *core.Expr {
	for {
		switch {
		case e.Kind == core.Borrow || e.Kind == core.Shown:
			e = e.Args[0]
		case e.Kind == core.Var && s.lists[e.Name] != nil:
			e = s.lists[e.Name]
		default:
			return e
		}
	}
}

// goes takes apart what goes over a list, or over the places in one: the list, or nil, the
// place or the element, and what is asked of each.
func (s *steps) goes(e *core.Expr) (of *core.Expr, body []*core.Expr, ok bool) {
	switch e.Kind {
	case core.All, core.Any, core.Total, core.Each:
	default:
		return nil, nil, false
	}
	n := len(e.Args) - 1
	if e.Filters() && (e.Kind == core.Total || e.Kind == core.Each) {
		n--
	}
	switch {
	case n == 1:
		of = s.list(e.Args[0])
	case n == 2 && e.Args[1].Kind == core.Len:
		of = s.list(e.Args[1].Args[0])
	}
	return of, e.Args[max(n, 0):], true
}

func (s *steps) look(e *core.Expr, within []round) {
	if e == nil {
		return
	}
	of, body, ok := s.goes(e)
	if ok {
		if of != nil && (e.Kind == core.All || e.Kind == core.Any) && asks(body[0], e.Name) {
			s.searches(e.Pos, of, body[0], within)
		}
		for _, a := range e.Args[:len(e.Args)-len(body)] {
			s.look(a, within)
		}
		if of != nil {
			within = append(slices.Clip(within), round{of: of, bound: map[string]bool{e.Name: true}})
		}
		for _, a := range body {
			s.look(a, within)
		}
		return
	}
	if e.Kind == core.Call && (strings.HasPrefix(e.Name, "List.index[") || strings.HasPrefix(e.Name, "List.count[")) {
		s.searches(e.Pos, s.list(e.Args[0]), e.Args[1], within)
	}
	for _, a := range e.Args {
		s.look(a, within)
	}
	for _, a := range e.Arms {
		s.look(a.Result, within)
	}
}

// asks says that a condition compares the element with something else, so that a Set or a
// Map has the answer.
func asks(e *core.Expr, element string) bool {
	switch e.Kind {
	case core.And, core.Or, core.Not:
		return slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return asks(a, element) })
	case core.Eq, core.Ne:
		return e.Args[0].Reads(element) != e.Args[1].Reads(element)
	}
	return false
}

// searches says that a list is searched for something, which is slow if that happens for
// each element of another list, or of the same one, and the list is there for all of them.
func (s *steps) searches(at core.Pos, of, wanted *core.Expr, within []round) {
	if of.Type == nil || !of.Type.IsSeq() || of.Table() {
		return
	}
	if k := of.Type.Elem; k.Kind == core.U8 || k.Octet || k.Kind == core.Bool {
		return // there are few that differ
	}
	list := of
	if of.Kind == core.SliceOf {
		// A part whose ends both move may be short.
		if from, to := of.Args[1], of.Args[2]; from.Fixed() == nil && to.Kind != core.Len {
			return
		}
		list = s.list(of.Args[0])
	}
	for i := len(within) - 1; i >= 0; i-- {
		r := within[i]
		reads := func(e *core.Expr) bool {
			for n := range r.bound {
				if e.Reads(n) {
					return true
				}
			}
			return false
		}
		if !reads(list) && reads(wanted) && called(list) != "" && !s.isShort(list) && !reorders(r.body, list) {
			each := called(r.of)
			if each == "" {
				each = "another list"
			}
			s.say(at, "goes through %s for each of %s", "fill a Set or a Map once and ask that", called(list), each)
			return
		}
	}
}

// isShort says that a require lets a list have so few elements that no other way is faster.
func (s *steps) isShort(list *core.Expr) bool {
	var limits func(e *core.Expr) bool
	limits = func(e *core.Expr) bool {
		if e.Kind == core.And {
			return slices.ContainsFunc(e.Args, limits)
		}
		return (e.Kind == core.Lt || e.Kind == core.Le) && e.Args[0].Kind == core.Len && called(e.Args[0].Args[0]) == called(list) &&
			e.Args[1].Fixed() != nil && e.Args[1].Fixed().Cmp(big.NewInt(few)) <= 0
	}
	said := s.fn.Requires
	if s.fn.Implements != nil {
		said = slices.Concat(said, s.fn.Implements.Requires)
	}
	return slices.ContainsFunc(said, limits)
}

// reorders says that a loop does more to a list than to add to it, such as sorting it, so
// that it needs the list.
func reorders(b []*core.Stmt, list *core.Expr) bool {
	var does func(e *core.Expr) bool
	does = func(e *core.Expr) bool {
		if e == nil {
			return false
		}
		if e.Kind == core.Call && slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return a.Kind == core.Borrow && a.Mut && called(a) == called(list) }) {
			return true
		}
		return slices.ContainsFunc(e.Args, does)
	}
	return slices.ContainsFunc(b, func(t *core.Stmt) bool {
		return !t.Ghost && (does(t.Expr) || reorders(t.Then, list) || reorders(t.Else, list) ||
			slices.ContainsFunc(t.Arms, func(a *core.Arm) bool { return reorders(a.Body, list) }))
	})
}

// called writes a list as the program does, or gives "" for what has no name.
func called(e *core.Expr) string {
	switch e.Kind {
	case core.Var:
		name, _, _ := strings.Cut(e.Name, "'")
		return strings.TrimPrefix(name, ".")
	case core.Field:
		if of := called(e.Args[0]); of != "" && e.Name != "" {
			return of + "." + e.Name
		}
	case core.Borrow, core.Shown, core.SliceOf:
		return called(e.Args[0])
	}
	return ""
}

// again looks for two calls of the function itself, one after the other, for nearly as much
// as it was given. They ask for much of the same if nothing else tells them apart, as they
// do in fib(n - 1) + fib(n - 2). That is no waste where each does something, or where what
// they give is built from both, as a tree is, and not certain where only one may run.
func (s *steps) again() {
	if r := s.fn.Result; r == nil || !r.IsInt() && r.Kind != core.Bool && r.Kind != core.Float ||
		s.fn.Acts != core.Quiet || s.fn.Output().Type != nil || starts(s.fn.Body) {
		return
	}
	var one *core.Expr
	most, _ := s.calls(s.fn.Body, func(e *core.Expr) bool {
		moves := false
		for _, a := range e.Args {
			if s.isNearly(a) {
				moves = true
			} else if !s.isGiven(a) {
				return false
			}
		}
		if moves && one == nil {
			one = e
		}
		return moves
	})
	if most > 1 {
		s.say(one.Pos, "calls itself twice for nearly as much as it is given", "keep the results that come again in a list, or in variables of a loop")
	}
}

// starts says that a block makes a coroutine, so that parts of the work go on at once.
func starts(b []*core.Stmt) bool {
	var has func(e *core.Expr) bool
	has = func(e *core.Expr) bool { return e != nil && (e.Kind == core.Start || slices.ContainsFunc(e.Args, has)) }
	return slices.ContainsFunc(b, func(t *core.Stmt) bool {
		return has(t.Expr) || starts(t.Then) || starts(t.Else) || slices.ContainsFunc(t.Arms, func(a *core.Arm) bool { return starts(a.Body) })
	})
}

// isGiven says that e is a parameter as it is.
func (s *steps) isGiven(e *core.Expr) bool {
	for e.Kind == core.Borrow || e.Kind == core.Shown {
		e = e.Args[0]
	}
	return e.Kind == core.Var && slices.ContainsFunc(s.fn.Params, func(p core.Param) bool { return p.Name == e.Name })
}

// isNearly says that e is a number that is given and so much more or less, or a list that is
// given without some elements at an end.
func (s *steps) isNearly(e *core.Expr) bool {
	for e.Kind == core.Borrow || e.Kind == core.Shown || e.Kind == core.Fit {
		e = e.Args[0]
	}
	switch e.Kind {
	case core.SliceOf:
		from, to := e.Args[1], e.Args[2]
		return from.Fixed() != nil && s.isGiven(e.Args[0]) &&
			(to.Kind == core.Len || to.Kind == core.Sub && to.Args[0].Kind == core.Len && to.Args[1].Fixed() != nil)
	case core.Sub, core.Add:
		return e.Args[1].Fixed() != nil && s.isGiven(e.Args[0])
	}
	return false
}

// calls counts the calls of the function itself on the way through a block that has the
// most of them, once for all that return there and once for all that go on.
func (s *steps) calls(b []*core.Stmt, counts func(*core.Expr) bool) (most, on int) {
	for _, t := range b {
		if t.Ghost {
			continue
		}
		on += s.inside(t.Place, counts) + s.inside(t.Expr, counts)
		if t.Kind == core.Return {
			return max(most, on), -1
		}
		ways := [][]*core.Stmt{}
		switch t.Kind {
		case core.If:
			ways = append(ways, t.Then, t.Else)
		case core.Match:
			for _, a := range t.Arms {
				ways = append(ways, a.Body)
			}
		default:
			ways = append(ways, append(slices.Clip(t.Then), t.Runs...))
		}
		further := -1
		for _, w := range ways {
			m, o := s.calls(w, counts)
			most = max(most, on+m)
			further = max(further, o)
		}
		if further < 0 {
			return most, -1
		}
		on += further
	}
	return max(most, on), on
}

func (s *steps) inside(e *core.Expr, counts func(*core.Expr) bool) (n int) {
	if e == nil {
		return 0
	}
	switch e.Kind {
	case core.Cond:
		return s.inside(e.Args[0], counts) + max(s.inside(e.Args[1], counts), s.inside(e.Args[2], counts))
	case core.And, core.Or: // the second is not always asked
		return max(s.inside(e.Args[0], counts), s.inside(e.Args[1], counts))
	}
	if e.Kind == core.Call && e.Name == s.fn.Name && counts(e) {
		n++
	}
	for _, a := range e.Args {
		n += s.inside(a, counts)
	}
	most := 0
	for _, a := range e.Arms {
		most = max(most, s.inside(a.Result, counts))
	}
	return n + most
}
