package verify

import (
	"fmt"
	"math"
	"math/big"
	"regexp"
	"slices"
	"sort"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// way is how the claims of a function came about, so that they can be stated
// again with the ranges of its loops.
type way struct {
	g   *gen
	fn  *core.Fn
	env *kernel.Env
	// ways is how many of them through the function were looked at one by one.
	ways int
	// sought is how many steps went into what holds where ways meet.
	sought int
	// need is what a function has to be allowed for so many ways, or 0 if the limits do.
	need int
}

// loops looks for the ranges that the variables of a function's loops keep to.
// They are proved like any invariant, so nothing rests on how they are found.
type loops struct {
	// effort is what the search may still spend. What is found must not depend on
	// how fast a machine is.
	effort *prover.Effort
	spent  int
	// about names the variables whose ranges may be of use, or is nil for all.
	about map[string]bool
	// known has what was found when a loop was last looked at, which with other
	// facts is mostly the same.
	known map[*core.Stmt][]guess
	found []*Obligation
	// shown has the claims of all of found if they were proved in the search, or is nil.
	shown []*claim
	// by has, for each of found, the loop and which of its ranges it is about.
	by [][2]int
	// depth is how many loops are being gone through in the search.
	depth int
	// asking says that claims are only listed, so no loop is looked at.
	asking int
	// following says that what the claims ask of the heads of loops is looked for as well.
	following bool
	// asks has the places of the claims that are asked in a brief search, which looks only in ways that
	// take few steps, or is nil if it is none.
	asks map[core.Pos]bool
	// took has the facts that the proofs of questions took, by the key of what was asked.
	took map[int][]map[int]bool
	// memory is what the kernel said of the terms that were asked about.
	memory prover.Memory
	// patient is how many steps are left for questions that take longer than most.
	patient int
	// help has the lemmas that these may rest on though no step calls them.
	help *help
	// credulous is Options.Credulous.
	credulous bool
	// list has the ranges of each loop, in the order of the claims. If given is
	// set, it came from an earlier check and is not looked for.
	list  [][]guess
	given bool
	next  int
	// grown tells of each variable at the head of a loop how far it can go.
	grown map[string]*growth
	// kept says it all in words.
	kept []Kept
}

func (l *loops) brief() bool { return l.asks != nil }

// rangesLimit is how many steps the search for the ranges of a function may take.
const rangesLimit = 250000

// followingLimit is how many it may take with what the claims ask of the heads of loops.
const followingLimit = 600000

// followingProofs is how many the proofs of that and of the claims with it may take together.
const followingProofs = FunctionLimit

// guess is a range that a variable of a loop may keep to.
type guess struct {
	Name string
	Kind guessKind
	// By is how much the variable grows or falls in a round.
	By *big.Int
	// At tells the parts of the condition of the loop apart.
	At int
}

type guessKind uint8

const (
	notNegative guessKind = iota
	untilEnd              // what the condition of the loop says, or one step beyond
	grows
	falls
	// ofSmaller is not a range. It chooses the smaller case of a lemma that has
	// the number At. By has a bit for each require that is a condition of it.
	ofSmaller
	// follows is what a claim after the loop or within it asks of its head. It has the number At.
	follows
)

// growth is what is known of a variable at the head of a loop.
type growth struct {
	loop   *core.Stmt
	name   string
	from   *kernel.Term
	hyps   []*kernel.Term
	rounds *kernel.Term // nil if nothing counts them
	by     map[guessKind]*big.Int
	// itself says that a round makes the variable from itself, as in x = x * 2, so what
	// it grows by has no limit but that of its type.
	itself bool
	// whole is what a product of it with rest always is, as an invariant says, or "".
	whole, rest string
}

// again states the claims of the function once more, in the same order, and
// with them those about the ranges that it found, or about those that an earlier
// check noted.
func (w *way) again(noted *note, of []*claim, following bool, asks map[core.Pos]bool, credulous bool, h *help) (same []*Obligation, l *loops) {
	g := w.g.apart(w.env)
	g.ways, g.asks = w.ways, true
	g.most = math.MaxInt // its facts were counted when it was stated first
	limit := rangesLimit
	if g.alone(w.fn) {
		limit = casesLimit
	}
	if following {
		limit = followingLimit
	}
	g.loops = &loops{following: following, asks: asks, credulous: credulous, patient: patientLimit, help: h, effort: prover.NewEffort(limit), known: map[*core.Stmt][]guess{}, took: map[int][]map[int]bool{}, grown: map[string]*growth{}}
	if noted != nil {
		g.loops.list, g.loops.given = noted.Ranges, true
	} else if !following {
		g.loops.about = about(w.fn, of)
	}
	g.loops.effort.Memory = &g.loops.memory
	g.function(w.fn)
	g.loops.spent = limit - g.loops.effort.Left
	return g.out, g.loops
}

// about names the variables that some claims speak of, and those that go into what
// these are set to.
func about(f *core.Fn, claims []*claim) map[string]bool {
	out := map[string]bool{}
	for _, c := range claims {
		for n := range c.Sequent.Goal.Free() {
			n, _, _ = strings.Cut(n, "@")
			out[n] = true
		}
	}
	var in func(e *core.Expr)
	in = func(e *core.Expr) {
		if e == nil {
			return
		}
		if e.Kind == core.Var && e.Type != nil && e.Type.IsInt() {
			out[e.Name] = true
		}
		for _, a := range e.Args {
			in(a)
		}
	}
	sets := func(s *core.Stmt) bool {
		if s.Kind == core.Assign {
			return out[core.Root(s.Place).Name]
		}
		return s.Kind == core.Let && out[s.Name] || s.Expr != nil && slices.ContainsFunc(s.Expr.Args, func(a *core.Expr) bool {
			return a != nil && a.Kind == core.Borrow && a.Mut && out[core.Root(a.Args[0]).Name]
		})
	}
	var walk func(b []*core.Stmt)
	walk = func(b []*core.Stmt) {
		for _, s := range b {
			if sets(s) {
				in(s.Expr)
			}
			if s.Kind == core.While {
				in(s.Expr) // what ends a loop limits what it counts
			}
			walk(s.Then)
			walk(s.Else)
			for _, a := range s.Arms {
				walk(a.Body)
			}
		}
	}
	for before := -1; before != len(out); {
		before = len(out)
		walk(f.Body)
	}
	return out
}

// unspoken notes the variables that some loop changes and no invariant of it speaks of, so that nothing
// is known of them at its head.
func unspoken(b []*core.Stmt, names map[string]bool) {
	for _, s := range b {
		if s.Kind == core.While && !s.Ghost {
			own := map[string]bool{}
			declares(s.Then, own)
			eachAssigned(s.Then, func(name string) {
				is := func(e *core.Expr) bool { return e.Kind == core.Var && e.Name == name }
				if !own[name] && !slices.ContainsFunc(s.Invariants, func(e *core.Expr) bool { return inside(e, is) }) {
					names[name] = true
				}
			})
		}
		unspoken(s.Then, names)
		unspoken(s.Else, names)
		for _, a := range s.Arms {
			unspoken(a.Body, names)
		}
	}
}

// declares notes the variables that begin within some statements.
func declares(b []*core.Stmt, names map[string]bool) {
	for _, s := range b {
		if s.Kind == core.Let {
			names[s.Name] = true
		}
		declares(s.Then, names)
		declares(s.Else, names)
		for _, a := range s.Arms {
			for _, name := range a.Binds {
				names[name] = true
			}
			declares(a.Body, names)
		}
	}
}

func (g *gen) holds(hyps []*kernel.Term, goal *kernel.Term) bool {
	sq := kernel.Sequent{Hyps: hyps, Goal: goal}
	if g.loops.brief() {
		return g.finds(g.asking(), briefLimit, func(e *prover.Effort) *kernel.Step { return prover.GlanceFirst(g.env, sq, e) }) != nil
	}
	return prover.Glance(g.env, sq, g.loops.effort) != nil
}

// heads gives what is known at the head of each round of a loop if some ranges
// hold there, and then what is known where the round goes on and after the loop.
type heads = func(ranges []func(env) *kernel.Term) (at, body, after *state)

// ofOrder says whether a claim compares numbers by their size. The range of a
// variable is of no use to others.
func ofOrder(goal *kernel.Term) bool {
	switch goal.Op {
	case kernel.OpLe:
		return true
	case kernel.OpAnd, kernel.OpOr, kernel.OpNot:
		return slices.ContainsFunc(goal.Args, ofOrder)
	}
	return false
}

// ranging is a loop whose ranges are looked for.
type ranging struct {
	*gen
	loop  *core.Stmt
	start *state
	// names has what the loop changes, in the order in which that stands in it.
	names []string
	// at is what the head knows the variables as, while claims are looked at.
	at env
	// left is what gets smaller with each round, if it is one number.
	left  *core.Expr
	conds []func(env) *kernel.Term
}

// rounds is how many rounds went by at most.
func (r *ranging) rounds(at env) *kernel.Term {
	return kernel.Sub(r.meaning(r.left, r.start.env), r.meaning(r.left, at))
}

func (r *ranging) says(x guess, at env) *kernel.Term {
	n, from := at[x.Name], r.start.env[x.Name]
	switch x.Kind {
	case notNegative:
		return kernel.Le(kernel.Num(0), n)
	case untilEnd, follows:
		return r.conds[x.At](at)
	}
	most := kernel.Num(0)
	if x.By.Sign() > 0 {
		most = kernel.Mul(kernel.BigNum(x.By), r.rounds(at))
	}
	if x.Kind == grows {
		return kernel.Le(n, kernel.Add(from, most))
	}
	return kernel.Le(kernel.Sub(from, most), n)
}

// ends says what the condition of the loop leaves for its variables: i < n
// becomes i <= n.
func (r *ranging) ends(e *core.Expr, ints []string) (out []guess) {
	switch e.Kind {
	case core.And:
		return append(r.ends(e.Args[0], ints), r.ends(e.Args[1], ints)...)
	case core.Lt, core.Le:
		for _, v := range e.Args {
			if v.Kind == core.Var && slices.Contains(ints, v.Name) {
				out = append(out, guess{Name: v.Name, Kind: untilEnd, At: len(r.conds)})
				r.conds = append(r.conds, func(at env) *kernel.Term {
					return kernel.Le(r.meaning(e.Args[0], at), r.meaning(e.Args[1], at))
				})
			}
		}
	}
	return out
}

// keeps finds the ranges of a loop that begins at start.
func (g *gen) keeps(s *core.Stmt, start *state, head heads, rest func(*state)) []func(env) *kernel.Term {
	if g.loops.asking > 0 {
		return nil
	}
	r := &ranging{gen: g, loop: s, start: start.fork()}
	changed := map[string]bool{}
	assigned(s.Then, changed)
	var ints []string
	for _, n := range sortedNames(changed) {
		if v := start.env[n]; n != core.EffectsName && v != nil && v.Sort == kernel.Int {
			ints = append(ints, n)
		}
	}
	if len(ints) == 0 && !g.loops.following {
		return nil
	}
	if len(s.Decreases) == 1 && !s.Hears {
		r.left = s.Decreases[0]
	}
	conds := r.ends(s.Expr, ints)
	var asked []guess
	if g.loops.following && r.asks() {
		asked = r.follows(changed, head, rest)
	}
	// Up to here all goes as it did when a note was written, which counts loops and
	// conditions.
	if g.loops.given {
		some := r.noted(ints)
		if g.loops.depth == 0 {
			r.tells(some)
		}
		return r.all(some)
	}
	other := func(n string) bool { return g.loops.about != nil && !g.loops.about[n] }
	ints = slices.DeleteFunc(ints, other)
	conds = slices.DeleteFunc(conds, func(x guess) bool { return other(x.Name) })
	var some []guess
	for _, x := range conds {
		if g.holds(start.hyps, r.says(x, start.env)) {
			some = append(some, x)
		}
	}
	for _, x := range asked {
		if g.showsAt(start.hyps, r.says(x, start.env), false) && !g.trite(r.says(x, r.at)) {
			some = append(some, x)
		}
	}
	for _, n := range ints {
		if x := (guess{Name: n}); g.holds(start.hyps, r.says(x, start.env)) {
			some = append(some, x)
		}
	}
	some = r.inOrder(some)
	before := g.loops.known[s]
	var at env
	var ends []*state
	for settled := false; !settled; {
		if g.loops.effort.Left <= 0 {
			some = nil
			break
		}
		var rounds []*state
		at, rounds = r.round(some, head)
		ends = rounds
		kept := slices.DeleteFunc(slices.Clone(some), func(x guess) bool {
			return slices.ContainsFunc(rounds, func(end *state) bool {
				if x.Kind == follows {
					return !g.showsAt(end.hyps, r.says(x, end.env), true)
				}
				return !g.holds(end.hyps, r.says(x, end.env))
			})
		})
		if settled = len(kept) == len(some); settled {
			for _, n := range ints {
				for _, kind := range []guessKind{grows, falls} {
					if slices.ContainsFunc(some, func(x guess) bool { return x.Name == n && x.Kind == kind }) {
						continue
					}
					if by := r.least(n, kind, at, rounds, before); by != nil {
						kept = append(kept, guess{Name: n, Kind: kind, By: by})
						settled = false
					}
				}
			}
		}
		some = r.inOrder(kept)
	}
	some = r.needed(some)
	g.loops.known[s] = some
	if g.loops.depth == 0 {
		g.loops.list = append(g.loops.list, some)
		r.tells(some)
	}
	for _, n := range ints {
		if at == nil || r.left != nil && counts(r.left, n) {
			continue
		}
		x := &growth{loop: s, name: n, from: start.env[n], hyps: r.start.hyps, by: map[guessKind]*big.Int{}, itself: itself(n, ints, at, ends)}
		for _, e := range s.Invariants {
			if whole, rest := product(n, e); whole != nil {
				x.whole, x.rest = r.written(whole, at), r.written(rest, at)
			}
		}
		if r.left != nil {
			x.rounds = g.meaning(r.left, start.env)
		}
		for _, k := range some {
			if k.Name == n && k.By != nil {
				x.by[k.Kind] = k.By
			}
		}
		g.loops.grown[at[n].Name] = x
	}
	return r.all(some)
}

// inOrder puts the limits of numbers ahead of what else holds at the head of a loop, since a
// search looks first at what stands nearest to the goal.
func (r *ranging) inOrder(some []guess) (out []guess) {
	var rest []guess
	for _, x := range some {
		if x.Kind != follows || r.says(x, r.start.env).Op == kernel.OpLe {
			out = append(out, x)
		} else {
			rest = append(rest, x)
		}
	}
	return append(out, rest...)
}

// asks says whether the claims are to be asked about the loop at all: not if nothing is left of
// the allowance, and not if an earlier check noted nothing that came from them.
func (r *ranging) asks() bool {
	l := r.gen.loops
	if !l.given {
		return l.effort.Left > 0
	}
	return l.next < len(l.list) && slices.ContainsFunc(l.list[l.next], func(x guess) bool { return x.Kind == follows })
}

// howLong is how many parts a term has when it is written out, up to one more than most. Terms
// share parts, so without a limit a small one could take for ever.
func howLong(t *kernel.Term, most int) int {
	n := 1
	for _, a := range t.Args {
		if n > most {
			break
		}
		n += howLong(a, most-n)
	}
	return n
}

// needed leaves out what follows from the rest, the longest first, since a search takes longer
// the more is known.
func (r *ranging) needed(some []guess) []guess {
	if r.at == nil {
		return some
	}
	says := make([]*kernel.Term, len(some))
	order := make([]int, len(some))
	for i, x := range some {
		says[i], order[i] = r.says(x, r.at), i
	}
	slices.SortStableFunc(order, func(a, b int) int { return howLong(says[b], mostWritten) - howLong(says[a], mostWritten) })
	gone := make([]bool, len(some))
	for _, i := range order {
		hyps := slices.Clone(r.start.hyps)
		for k, f := range says {
			if k != i && !gone[k] {
				hyps = append(hyps, f)
			}
		}
		gone[i] = r.gen.holds(hyps, says[i]) ||
			!r.gen.loops.brief() && says[i].Op != kernel.OpLe && r.gen.showsWithin(kernel.Sequent{Hyps: hyps, Goal: says[i]}, r.gen.asking(), followsLimit)
	}
	var out []guess
	for i, x := range some {
		if !gone[i] {
			out = append(out, x)
		}
	}
	return out
}

func (r *ranging) all(some []guess) []func(env) *kernel.Term {
	out := make([]func(env) *kernel.Term, len(some))
	for i, x := range some {
		out[i] = func(at env) *kernel.Term { return r.says(x, at) }
	}
	return out
}

// round goes through the loop once and gives the values at its head, and what is
// known wherever another round begins.
func (r *ranging) round(some []guess, head heads) (env, []*state) {
	g := r.gen
	by := g.loops.by
	out, count, doubts, returns, rounds, found := g.out, g.count, g.doubts, g.returns, g.rounds, g.loops.found
	few := some
	if !g.loops.brief() { // to find out takes longer than to do with all of them
		few = r.needed(some)
	}
	at, body, _ := head(r.all(few))
	g.loops.depth++
	var ends []*state
	next := func(st *state) {
		if g.loops.asking > 0 { // a loop within this one asks what is claimed after it
			for _, x := range some {
				if x.Kind == follows {
					g.prove(st, r.loop.Pos, "", r.says(x, st.env))
				}
			}
			return
		}
		ends = append(ends, st)
	}
	g.rounds = append(rounds[:len(rounds):len(rounds)], round{next, func(*state) {}})
	g.block(r.loop.Then, body, next)
	g.out, g.count, g.doubts, g.returns, g.rounds, g.loops.found = out, count, doubts, returns, rounds, found
	g.loops.by = by
	g.loops.depth--
	return at.env, ends
}

// noted gives what an earlier check found, if it is for this loop.
func (r *ranging) noted(ints []string) []guess {
	l := r.loops
	if l.next++; l.next > len(l.list) {
		return nil
	}
	return slices.DeleteFunc(slices.Clone(l.list[l.next-1]), func(x guess) bool {
		grown := x.Kind == grows || x.Kind == falls
		if x.Kind == follows {
			return x.At < 0 || x.At >= len(r.conds)
		}
		return !slices.Contains(ints, x.Name) || x.Kind > falls || x.At < 0 || x.Kind == untilEnd && x.At >= len(r.conds) ||
			grown && (x.By == nil || x.By.Sign() < 0 || x.By.Sign() > 0 && r.left == nil)
	})
}

// least finds the least number that a variable grows or falls by at most in each
// round, or gives nil.
func (r *ranging) least(n string, kind guessKind, at env, rounds []*state, before []guess) *big.Int {
	enough := func(by *big.Int) bool {
		return !slices.ContainsFunc(rounds, func(end *state) bool {
			from, to := at[n], end.env[n]
			if kind == falls {
				from, to = to, from
			}
			return from.Key() != to.Key() && !r.holds(end.hyps, kernel.Le(to, kernel.Add(from, kernel.BigNum(by))))
		})
	}
	if by := steady(at[n], n, kind, rounds); by != nil {
		if by.Sign() > 0 && (r.left == nil || counts(r.left, n)) {
			return nil // it counts the rounds itself, and its end is known
		}
		return by
	}
	if enough(new(big.Int)) {
		return new(big.Int)
	}
	if r.left == nil || counts(r.left, n) {
		return nil
	}
	low, high := new(big.Int), new(big.Int).Lsh(big.NewInt(1), 62) // low is not enough, and high is
	for _, x := range before {
		if x.Name != n || x.Kind != kind || x.By.Sign() == 0 || !enough(x.By) {
			continue
		}
		if less := new(big.Int).Sub(x.By, big.NewInt(1)); !enough(less) {
			return x.By
		}
		high = x.By
	}
	if high.BitLen() == 63 && !enough(high) {
		return nil
	}
	// The number is mostly a product of numbers that the program has.
	likely := slices.DeleteFunc(products(rounds), func(x *big.Int) bool { return x.Cmp(low) <= 0 || x.Cmp(high) >= 0 })
	i := sort.Search(len(likely), func(i int) bool { return enough(likely[i]) })
	if i > 0 {
		low = likely[i-1]
	}
	if i < len(likely) {
		high = likely[i]
		if less := new(big.Int).Sub(high, big.NewInt(1)); less.Cmp(low) > 0 {
			if !enough(less) {
				return high
			}
			high = less
		}
	}
	for {
		by := new(big.Int).Add(low, high)
		if by.Rsh(by, 1); by.Cmp(low) == 0 {
			return high
		}
		if enough(by) {
			high = by
		} else {
			low = by
		}
	}
}

// itself says whether a round adds to a variable what depends on that variable.
func itself(n string, ints []string, at env, ends []*state) bool {
	return slices.ContainsFunc(ends, func(end *state) bool {
		now, self := end.env[n].Free(), at[n].Name
		more := slices.ContainsFunc(kernel.Sub(end.env[n], at[n]).Poly().Parts, func(p kernel.Part) bool { return p.Atom.Free()[self] })
		return now[self] && more || slices.ContainsFunc(ints, func(m string) bool {
			return m != n && now[at[m].Name] && end.env[m].Free()[self]
		})
	})
}

// steady gives by how much a variable grows or falls at most if each round changes it
// by a number that stands in the program, and nil otherwise.
func steady(from *kernel.Term, n string, kind guessKind, rounds []*state) *big.Int {
	most := new(big.Int)
	for _, end := range rounds {
		by := kernel.Sub(end.env[n], from)
		if kind == falls {
			by = kernel.Sub(from, end.env[n])
		}
		sum := by.Poly()
		if len(sum.Parts) > 0 {
			return nil
		}
		if sum.Const.Cmp(most) > 0 {
			most = sum.Const
		}
	}
	return most
}

// products gives the numbers that the facts speak of and the product of any two,
// and the powers of 2, by their size.
func products(rounds []*state) []*big.Int {
	seen := map[*kernel.Term]bool{}
	var given []*big.Int
	var look func(t *kernel.Term)
	look = func(t *kernel.Term) {
		if seen[t] {
			return
		}
		seen[t] = true
		if t.Op == kernel.OpNum && len(given) < mostNumbers {
			n := new(big.Int).Abs(t.Num)
			for _, x := range []*big.Int{n, new(big.Int).Sub(n, big.NewInt(1))} {
				if x.Sign() > 0 && !slices.ContainsFunc(given, func(y *big.Int) bool { return x.Cmp(y) == 0 }) {
					given = append(given, x)
				}
			}
		}
		for _, a := range t.Args {
			look(a)
		}
	}
	given = append(given, big.NewInt(1))
	for _, st := range rounds {
		for _, h := range st.hyps {
			look(h)
		}
	}
	var out []*big.Int
	for i, x := range given {
		for _, y := range given[i:] {
			out = append(out, new(big.Int).Mul(x, y))
		}
	}
	for k := range uint(62) {
		out = append(out, new(big.Int).Lsh(big.NewInt(1), k))
	}
	slices.SortFunc(out, (*big.Int).Cmp)
	return slices.CompactFunc(out, func(a, b *big.Int) bool { return a.Cmp(b) == 0 })
}

const mostNumbers = 60

func counts(e *core.Expr, n string) bool {
	return e.Kind == core.Var && e.Name == n || slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return a != nil && counts(a, n) })
}

// missing says what a claim lacks that a number stays in the range of a type, if
// a loop is the reason.
func (l *loops) missing(o *Obligation) string {
	if !strings.Contains(o.What, " fits in ") || o.Sequent.Goal.Op != kernel.OpLe {
		return ""
	}
	return l.blame(o, o.Sequent.Goal)
}

func (l *loops) blame(o *Obligation, of *kernel.Term) string {
	var x *growth
	for _, n := range sortedNames(of.Free()) {
		if x = l.grown[n]; x != nil {
			break
		}
	}
	if x == nil {
		return ""
	}
	kind, word := grows, "grows"
	if o.Sequent.Goal.Args[0].Op == kernel.OpNum {
		kind, word = falls, "falls"
	}
	where := fmt.Sprintf("in a round of the loop in line %d", x.loop.Pos.Line)
	by := x.by[kind]
	if x.rounds == nil && by == nil {
		return fmt.Sprintf("; nothing counts the rounds of the loop in line %d, so an invariant has to limit %s", x.loop.Pos.Line, x.name)
	}
	if by == nil && x.itself {
		return x.limit()
	}
	if by == nil {
		return fmt.Sprintf("; nothing limits how much %s %s %s, so a require or an invariant of a type has to limit the parts", x.name, word, where)
	}
	if by.Sign() == 0 {
		return l.blame(o, x.from)
	}
	most := new(big.Int).Quo(big.NewInt(math.MaxInt64), by)
	enough := kernel.Sequent{Hyps: x.hyps, Goal: kernel.Le(x.rounds, kernel.BigNum(most))}
	if prover.Glance(o.Env, enough, prover.NewEffort(prover.Limit)) != nil {
		return l.blame(o, x.from)
	}
	if x.itself {
		return x.limit()
	}
	return fmt.Sprintf("; %s %s by up to %s %s, so a require has to limit %s to %s at most", x.name, word, by, where, counted(o.Env, x.rounds), most)
}

// limit says that only an invariant can limit the variable, and whether one that the loop has
// is a part of it.
func (x *growth) limit() string {
	says := fmt.Sprintf("; each round of the loop in line %d makes %s from itself, so an invariant has to limit %s", x.loop.Pos.Line, x.name, x.name)
	if x.whole == "" {
		return says
	}
	return says + fmt.Sprintf("; %s == %s * %s does with lemmas that show 1 <= %s and limit %s", x.whole, x.name, x.rest, x.rest, x.whole)
}

// written writes for a message what an expression says at the head of a loop.
func (r *ranging) written(e *core.Expr, at env) string {
	return ofRound.ReplaceAllString(show(r.env, r.meaning(e, at)), "$1")
}

// product finds a product of a variable with something else that an invariant says the
// value of.
func product(n string, e *core.Expr) (whole, rest *core.Expr) {
	is := func(e *core.Expr) bool { return e.Kind == core.Var && e.Name == n }
	switch e.Kind {
	case core.And:
		if whole, rest = product(n, e.Args[0]); whole != nil {
			return whole, rest
		}
		return product(n, e.Args[1])
	case core.Eq:
		for i, m := range e.Args {
			if m.Kind == core.Mul && !counts(e.Args[1-i], n) {
				for k, part := range m.Args {
					if is(part) && !counts(m.Args[1-k], n) {
						return e.Args[1-i], m.Args[1-k]
					}
				}
			}
		}
	}
	return nil, nil
}

// counted writes the number of rounds of a loop for a message. A name such as
// i@2 is the i of some round, and nobody wrote those that begin with a dot. The
// beginning that is taken from the end is mostly 0.
func counted(env *kernel.Env, rounds *kernel.Term) string {
	if rounds.Op == kernel.OpAdd && len(rounds.Args) == 2 {
		if start := rounds.Args[1]; start.Op == kernel.OpMul && start.Args[1].Op == kernel.OpNum && start.Args[1].Num.Sign() == 0 {
			rounds = rounds.Args[0]
		}
	}
	return ofRound.ReplaceAllString(hidden.ReplaceAllString(show(env, rounds), "…"), "$1")
}

var (
	hidden  = regexp.MustCompile(`\.\w+@\d+`)
	ofRound = regexp.MustCompile(`(\w)('\d+)?@\d+`)
)
