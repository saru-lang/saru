package prover

import "github.com/saltbo/attest/pkg/kernel"

// fewRounds is how often a call may repeat itself that is worked out although
// some of its arguments are not known.
const fewRounds = 8

// computable says that a call can be worked out, however deep its recursion
// goes: all its arguments are numbers, or one of them is that counts a few
// rounds, so that no condition of this round is left open.
func (s *search) computable(t *kernel.Term) bool {
	if ground(t) {
		return true
	}
	few := false
	for _, a := range t.Args {
		n := kernel.Constant(a)
		few = few || n != nil && n.Sign() >= 0 && n.IsInt64() && n.Int64() <= fewRounds
	}
	if !few {
		return false
	}
	is, known := s.counts[t.Key()]
	if !known {
		is = repeats(s.env.Defs[t.Name].Body, t.Name) && !undecided(s.round(t))
		s.counts[t.Key()] = is
	}
	return is
}

// repeats says whether a call of name is in t.
func repeats(t *kernel.Term, name string) bool {
	if t.Op == kernel.OpApp && t.Name == name {
		return true
	}
	for _, a := range t.Args {
		if repeats(a, name) {
			return true
		}
	}
	return false
}

// round gives what a call is by its definition, with all worked out that can be.
func (s *search) round(call *kernel.Term) *kernel.Term {
	def := s.env.Defs[call.Name]
	args := map[string]*kernel.Term{}
	for i, p := range def.Params {
		args[p.Name] = call.Args[i]
	}
	return kernel.Reduce(def.Body.Subst(args))
}

// follow marks the calls that the value of one depends on, so that they are
// unfolded without counting against the depth limit. It gives up when a
// condition cannot be decided, because the recursion may then never end.
func (s *search) follow(call *kernel.Term) {
	body := s.round(call)
	if undecided(body) {
		return
	}
	var visit func(t *kernel.Term)
	visit = func(t *kernel.Term) {
		if key := t.Key(); t.Op == kernel.OpApp && (ground(t) || t.Name == call.Name && s.computable(t)) && !s.needed[key] {
			s.needed[key] = true
			s.undo = append(s.undo, func() { delete(s.needed, key) })
		}
		for _, a := range t.Args {
			visit(a)
		}
	}
	visit(body)
}

func undecided(t *kernel.Term) bool {
	switch t.Op {
	case kernel.OpIte, kernel.OpAnd, kernel.OpOr, kernel.OpForall:
		return true
	}
	for _, a := range t.Args {
		if undecided(a) {
			return true
		}
	}
	return false
}

func ground(t *kernel.Term) bool {
	for _, a := range t.Args {
		if kernel.Constant(a) == nil {
			return false
		}
	}
	return true
}
