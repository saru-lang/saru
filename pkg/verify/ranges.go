package verify

import (
	"fmt"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

// guess is a range that a loop may keep.
type guess struct {
	name string
	says func(env) *kernel.Term
}

// steps by which a sum may grow in one round, smallest first.
var growths = []int64{1, 255, 65535, 1 << 24, 1 << 32, 1 << 40, 1 << 48}

func holds(e *kernel.Env, hyps []*kernel.Term, goal *kernel.Term) bool {
	if goal.Op == kernel.OpTrue {
		return true
	}
	return prover.Glance(e, kernel.Sequent{Hyps: hyps, Goal: goal}) != nil
}

// kept finds ranges that a loop keeps and that no invariant says. What it gives
// is proved like any invariant, so nothing rests on this.
func (g *gen) kept(s *core.Stmt, st *state, ready func(extra []guess) (at, body *state)) []guess {
	old, again := g.ranged[s]
	changed := map[string]bool{}
	assigned(s.Then, changed)
	var some []guess
	at := func(n string, e env) *kernel.Term { return e[n] }
	if again {
		some = old
	} else {
		var ints []string
		for _, n := range sortedNames(changed) {
			if v := st.env[n]; v != nil && v.Sort == kernel.Int {
				ints = append(ints, n)
			}
		}
		counter := ""
		var conds func(e *core.Expr)
		conds = func(e *core.Expr) {
			switch e.Kind {
			case core.And:
				conds(e.Args[0])
				conds(e.Args[1])
			case core.Lt, core.Le:
				for k := range 2 {
					v, to := e.Args[k], e.Args[1-k]
					if v.Kind != core.Var || !changed[v.Name] || st.env[v.Name] == nil || st.env[v.Name].Sort != kernel.Int {
						continue
					}
					if k == 0 && e.Kind == core.Lt {
						counter = v.Name
					}
					some = append(some, guess{fmt.Sprint(v.Name, k, "end"), func(e env) *kernel.Term {
						if k == 0 {
							return kernel.Le(e[v.Name], g.meaning(to, e))
						}
						return kernel.Le(g.meaning(to, e), e[v.Name])
					}})
				}
			}
		}
		if s.Expr != nil {
			conds(s.Expr)
		}
		for _, n := range ints {
			from := st.env[n]
			some = append(some,
				guess{n + ">=", func(e env) *kernel.Term { return kernel.Le(from, at(n, e)) }},
				guess{n + "<=", func(e env) *kernel.Term { return kernel.Le(at(n, e), from) }},
				guess{n + ">=0", func(e env) *kernel.Term { return kernel.Le(kernel.Num(0), at(n, e)) }})
			if counter != "" && n != counter {
				start := st.env[counter]
				for _, c := range growths {
					rounds := func(e env) *kernel.Term { return kernel.Mul(kernel.Num(c), kernel.Sub(at(counter, e), start)) }
					some = append(some,
						guess{fmt.Sprint(n, "+", c), func(e env) *kernel.Term { return kernel.Le(at(n, e), kernel.Add(from, rounds(e))) }},
						guess{fmt.Sprint(n, "-", c), func(e env) *kernel.Term { return kernel.Le(kernel.Sub(from, rounds(e)), at(n, e)) }})
				}
			}
		}
	}
	var alive []guess
	for _, x := range some {
		if holds(g.env, st.hyps, x.says(st.env)) {
			alive = append(alive, x)
		}
	}
	for range 5 {
		if len(alive) == 0 {
			break
		}
		// One round of the loop, of which only where it ends is of interest.
		out, count, doubts, returns, rounds, name := g.out, g.count, g.doubts, g.returns, g.rounds, g.skip
		var ends []*state
		_, body := ready(alive)
		g.rounds = append(g.rounds, round{func(st *state) { ends = append(ends, st) }, func(*state) {}})
		g.block(s.Then, body, func(st *state) { ends = append(ends, st) })
		g.out, g.count, g.doubts, g.returns, g.rounds, g.skip = out, count, doubts, returns, rounds, name
		if len(ends) > 16 {
			alive = nil
			break
		}
		var next []guess
		sums := map[string]bool{}
	each:
		for _, x := range alive {
			// The least growth that is enough makes the larger ones needless.
			key := ""
			for i, c := range x.name {
				if (c == '+' || c == '-') && i > 0 {
					key = x.name[:i+1]
				}
			}
			if key != "" && sums[key] {
				continue
			}
			for _, end := range ends {
				if !holds(g.env, end.hyps, x.says(end.env)) {
					continue each
				}
			}
			if key != "" {
				sums[key] = true
			}
			next = append(next, x)
		}
		same := len(next) == len(alive)
		alive = next
		if same {
			break
		}
	}
	if g.ranged == nil {
		g.ranged = map[*core.Stmt][]guess{}
	}
	if !again {
		g.ranged[s] = alive
	}
	return alive
}
