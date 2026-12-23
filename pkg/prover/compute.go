package prover

import "github.com/saltbo/attest/pkg/kernel"

// A call whose arguments are all numbers can be worked out, however deep its
// recursion goes. follow marks the calls that its value depends on, so that
// they are unfolded without counting against the depth limit. It gives up when
// a condition cannot be decided, because the recursion may then never end.
func (s *search) follow(call *kernel.Term) {
	def := s.env.Defs[call.Name]
	args := map[string]*kernel.Term{}
	for i, p := range def.Params {
		args[p.Name] = call.Args[i]
	}
	body := kernel.Reduce(def.Body.Subst(args))
	if undecided(body) {
		return
	}
	var visit func(t *kernel.Term)
	visit = func(t *kernel.Term) {
		if key := t.Key(); t.Op == kernel.OpApp && ground(t) && !s.needed[key] {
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
