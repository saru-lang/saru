package prover

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/kernel"
)

// Lack is a kind of step that nobody has written and that Written does not take by itself.
type Lack uint8

const (
	NothingKnown Lack = iota
	Computing         // Of has no variables, but By in it has only a promise
	Multiplying       // Of is a product of two unknowns
	Opening           // Of is a call that the meaning of another one leads to
	Choosing          // Of says that one of several holds
)

// Lacking says what may be missing where Written shows nothing.
type Lacking struct {
	Kind Lack
	Of   *kernel.Term
	By   string
}

// Lacks says where Written stops for a claim that it does not show, as far as that tells what to
// write. It is advice: another step may do as well, and the claim may be false. Where the claim is
// shown in some cases, in gives what leads to the first in which it is not.
func Lacks(env *kernel.Env, sq kernel.Sequent, names ...*kernel.Term) (out Lacking, in []*kernel.Term) {
	s := prepared(newSaid(), env, sq, names)
	s.stuck = func() {
		if out.Kind == NothingKnown {
			out = s.lacking(sq.Goal)
		}
	}
	s.most = writtenMost
	if s.goes() != nil || out.Kind != NothingKnown && out.Kind != Opening {
		return out, nil
	}
	s = closer(newSaid(), env, sq, names)
	s.stuck = func() {
		if in == nil {
			in = s.path
		}
	}
	s.goes()
	return out, in
}

// lacking looks at what is known where nothing new follows.
func (s *search) lacking(goal *kernel.Term) Lacking {
	for _, k := range slices.Backward(s.terms) { // the outer ones come after what they are given
		if t := k.t; t.Op == kernel.OpApp && len(t.Free()) == 0 && s.speaksInClaim(t) && s.fact(t) == nil {
			by, been := "", map[string]bool{}
			t.Calls(func(name string) {
				if by == "" {
					by = s.promised(name, been)
				}
			})
			if by != "" {
				return Lacking{Kind: Computing, Of: t, By: by}
			}
		}
	}
	for _, key := range sortedKeys(s.nonlinear) {
		t := s.nonlinear[key].t
		if s.native[t.Key()] && !slices.ContainsFunc(t.Factors(), func(f *kernel.Term) bool { return s.eq.rootOf(f).Op == kernel.OpNum }) {
			return Lacking{Kind: Multiplying, Of: t}
		}
	}
	inside := map[string]bool{} // what the calls of the claim lead to
	has(goal, func(t *kernel.Term) bool {
		if d := s.env.Defs[t.Name]; t.Op == kernel.OpApp && d != nil && d.Body != nil {
			d.Body.Calls(func(name string) { inside[name] = true })
		}
		return false
	})
	for _, k := range s.terms {
		d := s.env.Defs[k.t.Name]
		if k.t.Op == kernel.OpApp && inside[k.t.Name] && d != nil && d.Body != nil && !d.Nameless && !s.goal[k.t.Key()] && !s.native[k.t.Key()] {
			return Lacking{Kind: Opening, Of: k.t}
		}
	}
	about := map[int]bool{} // which the cases have to speak of to say anything for the claim
	spokenOf(goal, about, map[int]bool{})
	for _, id := range s.ors {
		if f := s.scope[id]; !s.closed[id] && id < s.givens && f.Op == kernel.OpOr && has(f, func(t *kernel.Term) bool { return about[t.Key()] }) {
			return Lacking{Kind: Choosing, Of: f}
		}
	}
	return Lacking{}
}

// spokenOf adds the values that a claim compares and those that it gives to functions, by their keys.
func spokenOf(t *kernel.Term, into, been map[int]bool) {
	if been[t.Key()] {
		return
	}
	been[t.Key()] = true
	switch t.Op {
	case kernel.OpNum, kernel.OpTrue, kernel.OpFalse:
		return
	case kernel.OpApp:
		into[t.Key()] = true
	case kernel.OpAnd, kernel.OpOr, kernel.OpNot, kernel.OpLe, kernel.OpEq, kernel.OpIte, kernel.OpAdd, kernel.OpMul, kernel.OpDiv, kernel.OpMod,
		kernel.OpTag, kernel.OpLen, kernel.OpForall, kernel.OpPush, kernel.OpConcat, kernel.OpCon:
	default:
		into[t.Key()] = true
		return
	}
	for _, a := range t.Args {
		spokenOf(a, into, been)
	}
}

// speaksInClaim says that the claim itself has the call.
func (s *search) speaksInClaim(t *kernel.Term) bool { return s.goal[t.Key()] && s.native[t.Key()] }

// promised gives the first def on the way through what a call means that has no meaning itself.
func (s *search) promised(name string, been map[string]bool) (by string) {
	d := s.env.Defs[name]
	if op, is := strings.CutPrefix(name, "float "); is && strings.Contains("+-*/", op) {
		return name // nothing is known of this but that it gives one result
	}
	if d == nil || been[name] || strings.HasPrefix(name, "float") { // the kernel computes the others
		return ""
	}
	been[name] = true
	if d.Body == nil {
		return name
	}
	d.Body.Calls(func(called string) {
		if by == "" {
			by = s.promised(called, been)
		}
	})
	return by
}
