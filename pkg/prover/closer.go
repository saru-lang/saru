package prover

import (
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// Where hundreds of facts are known, or the claim leads through functions that say much of one value,
// the rules can take all that they may without coming to the few facts that decide the claim. So
// where they show nothing, they are tried once more with only what the claim speaks of. There are few
// such facts, so they may then go a bit further with each:
//
//   - What a known fact says by the function that the claim is about too is taken for what it means,
//     as the claim is.
//   - Each if of a sum that is known, and each that says where a list of the claim is cut, gives two
//     cases, as those of the claim do.
//   - A list that the claim cuts is cut in what it is made from too, see cutAlike.

// closeMost is how many steps that may take where nothing else has shown the claim. Before anything else
// is tried it may take fewer, since few claims need more and those that the search shows would pay for it.
const (
	closeMost  = 40000
	closeEarly = 9000
)

func writtenAgain(said *said, env *kernel.Env, sq kernel.Sequent, names []*kernel.Term, most int) *kernel.Step {
	s := closer(said, env, sq, names)
	s.mostClose = most
	return s.goes()
}

// closer gives the search of writtenAgain.
func closer(said *said, env *kernel.Env, sq kernel.Sequent, names []*kernel.Term) *search {
	s := prepared(said, env, sq, names)
	about := s.spokenOf(sq.Goal)
	s.close, s.later, s.most, s.mostClose = true, [][]int{about}, standMost, closeMost
	s.spoken, s.byPieces, s.claimedBy = map[int]bool{}, map[int]bool{}, map[string]bool{}
	has(sq.Goal, func(t *kernel.Term) bool {
		if t.Op == kernel.OpApp {
			s.spoken[t.Key()] = true
			s.claimedBy[t.Name] = t.Sort == kernel.Bool
		}
		return false
	})
	is := s.opened(sq.Goal)
	s.sums(is)
	s.words = map[string]bool{}
	s.wordsOf(sq.Goal)
	s.wordsOf(is)
	s.sayAlike = slices.ContainsFunc(about, func(i int) bool { return i < s.givens-1 && s.saysAlike(s.facts[i]) })
	return s
}

// putsTogether says that a claim is about a list that a call puts together from parts of others, as put
// does, by a function that goes through it. The search knows no better way for such a one.
func (s *search) putsTogether(goal *kernel.Term) bool {
	joins := func(t *kernel.Term) bool {
		return s.givesList(t) && has(s.env.Defs[t.Name].Body, func(t *kernel.Term) bool { return t.Op == kernel.OpSlice })
	}
	is := func(t *kernel.Term) bool {
		if t.Op != kernel.OpApp || s.givesList(t) || !slices.ContainsFunc(t.Args, joins) {
			return false
		}
		d := s.env.Defs[t.Name]
		return s.goesThrough(t) >= 0 || s.saysOfPieces(t) || d != nil && d.Body != nil && has(d.Body, func(t *kernel.Term) bool { return t.Op == kernel.OpForall })
	}
	return has(goal, is) || has(s.opened(goal), is)
}

// alsoCuts takes the cuts in what a call of the claim gives for some of the claim itself. An if that
// says which list that is, or where a list is cut, is one too, as where put leaves the entry out that
// it replaces, and so is the call that says which case it is, and one that gives a list in it.
func (s *search) alsoCuts(is *kernel.Term) {
	cuts := s.cutParts()
	choice := func(t *kernel.Term) {
		if t.Op != kernel.OpIte || !t.Closed() || s.lastIfs == mostLast || s.claimed[t.Key()] {
			return
		}
		s.lastIfs++
		s.undo = append(s.undo, func() { s.lastIfs-- })
		s.claims(t)
		has(t.Args[0], func(c *kernel.Term) bool {
			if c.Op == kernel.OpApp && c.Closed() {
				s.asks(c)
			}
			return false
		})
	}
	if is.Sort.Elem() != "" {
		choice(is)
	}
	has(is, func(t *kernel.Term) bool {
		if s.givesList(t) && !s.spoken[t.Key()] {
			key, was := t.Key(), s.lists
			s.spoken[key] = true
			s.lists = append(was[:len(was):len(was)], t)
			s.undo = append(s.undo, func() { delete(s.spoken, key); s.lists = was })
			if s.stage >= withCuts {
				s.asks(t)
			}
		}
		if key := t.Key(); t.Op == kernel.OpSlice && t.Closed() && !cuts[key] {
			cuts[key] = true
			s.undo = append(s.undo, func() { delete(cuts, key) })
			for _, at := range t.Args[1:] {
				has(at, func(t *kernel.Term) bool { choice(t); return false })
			}
		}
		return false
	})
}

// givesList says that a call puts a list together from others, without calling itself, as put does.
func (s *search) givesList(t *kernel.Term) bool {
	if t.Op != kernel.OpApp || !t.Closed() || t.Sort.Elem() == "" {
		return false
	}
	d := s.env.Defs[t.Name]
	return d != nil && d.Body != nil && !s.isRun(t) && s.goesThrough(t) < 0 && !s.circular(t.Name)
}

// origins is how often what a value is equal to leads to more that is spoken of.
const origins = 3

// spokenOf gives the facts that say something of a value that the claim speaks of, or of one that it
// leads to where its calls are taken for what they mean, or that one of these is equal to. The claim
// is among them. A record of which it only reads fields is no such value, but each of these is. Of one that
// it speaks of as a whole, what is known of a field counts too.
func (s *search) spokenOf(goal *kernel.Term) (out []int) {
	of := map[int]bool{}
	note := func(t *kernel.Term) {
		values(t, func(t *kernel.Term) bool { of[t.Key()] = true; return false })
	}
	spoken := func(t *kernel.Term) bool {
		return values(t, func(t *kernel.Term) bool {
			return of[t.Key()] || t.Op == kernel.OpField && t.Args[0].Op == kernel.OpVar && of[t.Args[0].Key()]
		})
	}
	note(goal)
	note(s.opened(goal))
	taken := make([]bool, len(s.facts))
	for range origins {
		more := false
		for i, f := range s.facts {
			if taken[i] || f.Op != kernel.OpEq || !of[f.Args[0].Key()] && !of[f.Args[1].Key()] {
				continue
			}
			taken[i], more = true, true
			note(f)
		}
		if !more {
			break
		}
	}
	for i, f := range s.facts {
		if taken[i] || i == s.givens-1 || spoken(f) || spoken(s.opened(f)) {
			out = append(out, i)
		}
	}
	return out
}

// wordsOf notes the functions by which a term says something: that are true or not, or give a number, or
// go through a list. Those that only give a record or put a list together say nothing by themselves.
func (s *search) wordsOf(t *kernel.Term) {
	has(t, func(t *kernel.Term) bool {
		if t.Op == kernel.OpApp && !s.isRun(t) && (t.Sort == kernel.Bool || t.Sort == kernel.Int || s.saysOfPieces(t)) {
			s.words[t.Name] = true
		}
		return false
	})
}

// saysAlike says that something is said by one of the functions by which the claim is, or that a call in
// it leads to that.
func (s *search) saysAlike(f *kernel.Term) bool {
	by := func(t *kernel.Term) bool { return t.Op == kernel.OpApp && s.words[t.Name] }
	return has(f, by) || has(s.opened(f), by)
}

// values goes through the values that a term speaks of, until see says that it is enough.
func values(t *kernel.Term, see func(t *kernel.Term) bool) bool {
	been := map[*kernel.Term]bool{}
	var in func(t *kernel.Term) bool
	in = func(t *kernel.Term) bool {
		if been[t] || len(t.Free()) == 0 {
			return false
		}
		been[t] = true
		if t.Closed() && t.Sort != kernel.Bool && t.Op != kernel.OpAdd && t.Op != kernel.OpMul && see(t) {
			return true
		}
		if t.Op == kernel.OpField && t.Args[0].Op == kernel.OpVar {
			return false
		}
		return slices.ContainsFunc(t.Args, in)
	}
	return in(t)
}

// takesFurther notes of a known fact what the second try goes further with: that it is said by the
// function that the claim is about, or that it is a sum with an if.
func (s *search) takesFurther(f *kernel.Term, gen int) {
	call, denied := f, f.Op == kernel.OpNot
	if denied {
		call = call.Args[0]
	}
	if call.Op == kernel.OpApp && s.claimedBy[call.Name] && (denied && !s.saysOfPieces(call) || !slices.ContainsFunc(call.Args, func(a *kernel.Term) bool {
		return a.Sort.Elem() != "" && !s.native[a.Key()] // a list that only the steps have cut
	})) {
		s.asks(call)
	}
	if f.Op != kernel.OpEq || f.Args[0].Sort != kernel.Int || gen > 0 {
		return
	}
	has(f, func(t *kernel.Term) bool {
		if t.Op == kernel.OpIte && t.Closed() && t.Args[1].Op == kernel.OpNum && t.Args[2].Op == kernel.OpNum && s.lastIfs < mostLast && !s.claimed[t.Key()] {
			s.lastIfs++
			s.undo = append(s.undo, func() { s.lastIfs-- })
			s.claims(t)
		}
		return false
	})
}

// opened writes a term with each call as what it means, once, and with a field of a value that is
// written out as what it is there.
func (s *search) opened(t *kernel.Term) *kernel.Term {
	been := map[*kernel.Term]*kernel.Term{}
	var in func(t *kernel.Term) *kernel.Term
	in = func(t *kernel.Term) *kernel.Term {
		if len(t.Args) == 0 || t.Op == kernel.OpForall {
			return t
		}
		if is := been[t]; is != nil {
			return is
		}
		args := make([]*kernel.Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = in(a)
		}
		out := &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Variant: t.Variant, Index: t.Index, Args: args}
		d := s.env.Defs[t.Name]
		switch {
		case t.Op == kernel.OpApp && d != nil && d.Body != nil && !s.isRun(t) && !s.circular(t.Name):
			at := map[string]*kernel.Term{}
			for i, p := range d.Params {
				at[p.Name] = args[i]
			}
			out = d.Body.Subst(at)
		case t.Op == kernel.OpField && args[0].Op == kernel.OpCon && args[0].Variant == t.Variant:
			out = args[0].Args[t.Index]
		}
		been[t] = out
		return out
	}
	return in(t)
}

// saysOfPieces says that a def has lemmas that tell all of a list that is joined.
func (s *search) saysOfPieces(t *kernel.Term) bool {
	d := s.env.Defs[t.Name]
	return d != nil && slices.ContainsFunc(d.Lemmas, func(l *kernel.Lemma) bool { return l.Tells })
}

// The second try begins with what is known as it stands. Then it cuts lists where the claim does, and
// at last it takes sums apart round by round.
const (
	asItStands = iota
	withCuts
	byRounds
)

// standMost is how many steps the first of these may take.
const standMost = 4000

// goesOn has the second try begin with the next of these, where one ends.
func (s *search) goesOn() bool {
	if !s.close || s.inCase || s.stage == byRounds {
		return false
	}
	s.stage++
	s.most = s.mostClose
	s.undo = append(s.undo, func() { s.stage-- })
	for _, t := range s.lists { // what is known of these as a whole may be enough
		s.asks(t)
	}
	return !s.tooLong()
}

// further takes the steps that only writtenAgain has, where nothing else follows.
func (s *search) further() (added bool, end *result) {
	if s.stage < withCuts {
		return false, nil
	}
	if added, end = s.evenIfs(); added || end != nil {
		return added, end
	}
	try := func(name string, gen int, step *kernel.Step) *result {
		if !s.once(name) {
			return nil
		}
		added = true
		return s.take(step, gen)
	}
	terms := s.terms[:len(s.terms):len(s.terms)]
	if end = s.cutAlike(terms, try); end == nil {
		end = s.inTwo(terms, try)
	}
	if end == nil {
		end = s.cutWithin(terms, try)
	}
	return added, end
}
