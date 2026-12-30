package ir

import (
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// A function that copies all of what it is lent on each way through it can as well own that. Whoever
// needs the value for longer then makes the copy, which is one either way, and all others make
// none. So it stays one function. The same goes for one that all calls can give the value to.
// Of any other function there are two, if it is small.

// settleOwners finds out which parameters functions own from now on.
func (s *sparing) settleOwners(reached []*core.Fn, entry *core.Fn) {
	fixed := map[string]bool{entry.Name: true}
	for _, t := range s.prog.Types {
		fixed[t.Drop] = true
	}
	for _, f := range reached {
		statements(f.Body, func(*core.Stmt) {}, func(e *core.Expr) {
			if e.Kind == core.Start {
				fixed[e.Args[0].Name] = true
			} else if e.Kind == core.Call && !s.apt(f) {
				fixed[e.Name] = true
			}
		})
	}
	s.uses(func(taker) bool { return true })
	surely := map[taker]bool{}
	for k := range s.taking {
		surely[k] = s.useful[k] && !fixed[k.fn]
	}
	for more := true; more; {
		more = false
		for k, is := range surely {
			if is && !s.taking[k].copies(surely) {
				surely[k], more = false, true
			}
		}
	}
	calls, given := map[string]int{}, map[taker]int{}
	for _, f := range reached {
		statements(f.Body, func(*core.Stmt) {}, func(e *core.Expr) {
			if e.Kind == core.Call {
				calls[e.Name]++
			}
		})
		if t := s.plain[f.Name]; t != nil {
			for e, at := range t.gives {
				for _, i := range at {
					given[taker{e.Name, i}]++
				}
			}
		}
	}
	for _, f := range reached {
		for i := range f.Params {
			k := taker{f.Name, i}
			if s.useful[k] && !fixed[f.Name] && (given[k] > 0 && surely[k] || given[k] == calls[f.Name]) {
				s.always[f.Name] = append(s.always[f.Name], i)
			}
		}
		if own := s.always[f.Name]; len(own) > 0 {
			s.plain[f.Name] = s.trim(f, own)
		}
	}
	s.uses(func(k taker) bool { return slices.Contains(s.always[k.fn], k.at) || s.isSmall(k.fn) })
}

// uses finds out for which parameters a function spares a copy if it owns them: one of its own, or
// one of a function that it hands the value on to, if that can own it.
func (s *sparing) uses(can func(taker) bool) {
	clear(s.useful)
	for more := true; more; {
		more = false
		for k, t := range s.taking {
			if !s.useful[k] && (t.spares || slices.ContainsFunc(t.leads, func(k taker) bool { return s.useful[k] && can(k) })) {
				s.useful[k], more = true, true
			}
		}
	}
}

// copies says that on each way through the function all of what it owns more was copied, or goes
// to a function of which surely has the same.
func (t *trimmed) copies(surely map[taker]bool) bool {
	does := func(e *core.Expr) bool {
		if e == nil {
			return false
		}
		found := false
		var walk func(e *core.Expr)
		walk = func(e *core.Expr) {
			switch e.Kind {
			case core.Cond, core.And, core.Or:
				walk(e.Args[0])
				return
			case core.All, core.Any, core.Each:
				return
			case core.Call:
				for _, i := range t.gives[e] {
					path, _, _ := t.trace(lender(e.Args[i]))
					found = found || t.isWhole(path) && surely[taker{e.Name, i}]
				}
			}
			found = found || t.moves[e]
			for _, a := range e.Args {
				walk(a)
			}
		}
		walk(e)
		return found
	}
	ends := true // whether each way that has ended so far had a copy
	var left []bool
	led := map[string]bool{} // where one can come to without one
	// block says whether one can come to the end of b without one.
	var block func(b []*core.Stmt) (without bool)
	block = func(b []*core.Stmt) bool {
		for _, s := range b {
			if does(s.Expr) {
				return false
			}
			switch s.Kind {
			case core.Return:
				ends = false
				return false
			case core.Break:
				left[len(left)-1] = true
				return false
			case core.Continue:
				return false
			case core.Lead:
				led[s.Name] = true
				return false
			case core.Block:
				if !block(s.Then) {
					return false
				}
			case core.If:
				if yes, no := block(s.Then), (!s.Leads || led[s.Name]) && block(s.Else); !yes && !no {
					return false
				}
			case core.Match:
				without := false
				for _, a := range s.Arms {
					without = block(a.Body) || without
				}
				if !without {
					return false
				}
			case core.While:
				left = append(left, !s.Expr.Endless())
				block(s.Then)
				out := left[len(left)-1]
				if left = left[:len(left)-1]; !out {
					return false
				}
			}
		}
		return true
	}
	return !block(t.fn.Body) && ends
}

// hand gives functions what they own in each call: the value, or a copy where it is still needed.
func (t *trimmed) hand() (changed bool) {
	statements(t.fn.Body, func(*core.Stmt) {}, func(e *core.Expr) {
		if e.Kind != core.Call {
			return
		}
		f := t.texts[e.Name]
		for _, i := range t.always[e.Name] {
			changed = true
			of := whole(f.Params[i].Type)
			if a := e.Args[i]; slices.Contains(t.gives[e], i) {
				path, _, _ := t.trace(lender(a))
				e.Args[i] = t.moved(path, a.Pos)
			} else {
				if a.Kind == core.Borrow {
					a = a.Args[0]
				}
				if a.Type.Kind == core.Lent {
					a = &core.Expr{Kind: core.Shown, Pos: a.Pos, Type: a.Type.Elem, Args: []*core.Expr{a}}
				}
				e.Args[i] = &core.Expr{Kind: core.Builtin, Name: "clone", Pos: a.Pos, Type: of, Args: []*core.Expr{{Kind: core.Borrow, Pos: a.Pos, Type: a.Type, Args: []*core.Expr{a}}}}
			}
		}
	})
	return changed
}

// largest is how large a function may be to be there twice.
const largest = 60

// beside gives those of some parameters that a second function of this name owns, or none if
// there is to be none. It is the same function in all calls.
func (s *sparing) beside(name string, own []int) []int {
	if len(own) == 0 || !s.isSmall(name) {
		return nil
	}
	if s.second[name] == nil {
		s.second[name] = own
	}
	for _, i := range s.second[name] {
		if !slices.Contains(own, i) {
			return nil
		}
	}
	return s.second[name]
}

func (s *sparing) isSmall(name string) bool {
	if s.sizes[name] == 0 {
		s.sizes[name] = 1
		statements(s.texts[name].Body, func(*core.Stmt) { s.sizes[name]++ }, func(*core.Expr) { s.sizes[name]++ })
	}
	return s.sizes[name] <= largest
}
