package verify

import (
	"fmt"
	"maps"
	"math"
	"math/big"
	"slices"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/pkg/prover"
)

func sortOf(t *core.Type) kernel.Sort {
	switch t = t.Logic(); t.Kind {
	case core.Int:
		return kernel.Int
	case core.Bool:
		return kernel.Bool
	case core.Float:
		return real
	case core.List:
		return kernel.ListOf(sortOf(t.Elem))
	case core.Unit, core.Sender, core.Receiver, core.Atomic: // nothing is known of them
		return kernel.Int
	}
	return kernel.Sort(t.Name)
}

// Obligation is one claim that must be proved before a program may be built.
type Obligation struct {
	Fn      string
	Pos     core.Pos
	What    string
	Sequent kernel.Sequent
	// lasting is what else is known there. The search takes it when it finds no proof
	// without it.
	lasting []*kernel.Term
	Env     *kernel.Env
	// names has the call that the claim gives the meaning of, if it says what the function
	// returns. Whoever writes a proof speaks of the call.
	names []*kernel.Term
	// from is the function that the claim is about and nth its place among those
	// of this function. A lemma has none.
	from *way
	nth  int
	// places is that of gen.
	places map[string]string
	// now has the variables at the place of a claim that an interface has the words for, and
	// calls the ones ahead of it.
	now   env
	calls *earlier
	// tooMany says that this stands for all claims of the function, whose facts alone
	// are more than its search may take.
	tooMany bool
	// broken says why the claims of the function could not be stated, which is a fault of Saru.
	broken string
	// alone says that no other claim was stated, whatever was asked for.
	alone bool
}

func (o *Obligation) all() kernel.Sequent {
	return kernel.Sequent{Hyps: slices.Concat(o.Sequent.Hyps, o.lasting), Goal: o.Sequent.Goal}
}

type state struct {
	env  env
	hyps []*kernel.Term
	// lasting is what always holds of the values that are in others. It is much, and few
	// claims need it.
	lasting []*kernel.Term
	// due has, for a variable with a coroutine, what is known once it was waited
	// for.
	due map[string][]*kernel.Term
	// splits is how many other ways through the function lead here, each with a
	// state of its own.
	splits int
	// calls has those that changed a variable, on the way here.
	calls *earlier
	// counted is what the number of a round was that the program goes on to the next one of,
	// where no program text comes after it.
	counted env
}

func (s *state) fork() *state {
	at := make(env, len(s.env))
	for k, v := range s.env {
		at[k] = v
	}
	return &state{at, slices.Clip(s.hyps), slices.Clip(s.lasting), maps.Clone(s.due), s.splits, s.calls, s.counted}
}

func (s *state) assume(f ...*kernel.Term) { s.hyps = append(s.hyps, f...) }

// known gives all that is known, or what the search takes first.
func (s *state) known(all bool) []*kernel.Term {
	if all {
		return slices.Concat(s.hyps, s.lasting)
	}
	return s.hyps
}

// has says that f is a fact here word for word, so that nothing is left to show.
func (s *state) has(f *kernel.Term) bool {
	is := func(k *kernel.Term) bool { return k.Key() == f.Key() }
	return slices.ContainsFunc(s.hyps, is) || slices.ContainsFunc(s.lasting, is)
}

func (s *state) takes(c contract) {
	if c.lasting {
		s.lasting = append(s.lasting, c.f)
	} else {
		s.assume(c.f)
	}
}

// gains adds what became known in side, which began as s with when as one more fact.
func (s *state) gains(when *kernel.Term, side *state) {
	for _, h := range side.hyps[len(s.hyps)+1:] {
		s.assume(kernel.Implies(when, h))
	}
	for _, h := range side.lasting[len(s.lasting):] {
		s.lasting = append(s.lasting, kernel.Implies(when, h))
	}
}

// learn says of v, which has type t, what is true of any that is stored, or of one that is
// held while a method changes it.
func (g *gen) learn(st *state, v *kernel.Term, t *core.Type, what func(*kernel.Term, *core.Type) []*kernel.Term) {
	known := what(v, t)
	st.assume(known...)
	for _, f := range claimsOf(g.inside(v, t, 0, nil)) {
		if !slices.ContainsFunc(known, func(k *kernel.Term) bool { return k.Key() == f.Key() }) {
			st.lasting = append(st.lasting, f)
		}
	}
}

type gen struct {
	prog *core.Program
	// same says which types are one to proofs.
	same *sameness
	// leads has for each def the opaque ones that it leads to.
	leads map[string]map[string]bool
	env   *kernel.Env
	out   []*Obligation
	// facts counts those of all claims of the function at hand, and most is how many
	// steps these may take.
	facts, most int
	// ways is on how many ways through the function each statement may be looked at by
	// itself.
	ways  int
	count int
	bound map[*core.Expr]*kernel.Term
	// met says that ways through the function at hand were put together somewhere, and asks
	// that what the function claims is asked for there. wanted has what that is, and sought
	// is how many steps went into it.
	met, asks bool
	wanted    []*wanted
	sought    int
	fn        *core.Fn
	// ghost says that the statements at hand are steps of a proof.
	ghost bool
	name  string
	entry env
	// anyType says that the function at hand is given values of any type.
	anyType bool
	// places has what the program calls a value that a call left in a parameter.
	places map[string]string
	rank   []*kernel.Term
	// stdProved says that the standard library was proved before.
	stdProved bool
	// skip says that the claims at hand were shown for all types at once.
	skip bool
	// making says that a nameless function is looked at where it is made, for the calls in
	// it alone.
	making bool
	// rounds is for the loops around the statement at hand.
	rounds []round
	// ranges has, for a claim that was written out case by case, the same claim
	// about any number of the range.
	ranges map[int]*kernel.Term
	// returns has what is known at each return of the function at hand.
	returns []*state
	doubts  []*doubt
	// stated is how many claims and doubts there were when env was made.
	stated int
	// loops is there while the ranges of loops are looked for.
	loops *loops
	// early has the places of proofs that cannot rest on laws for defs, and humble
	// of those that cannot rest on promises of functions without a body. laws has
	// the places of the proofs of the former, and carried of what does the latter.
	early, humble map[core.Pos]bool
	laws, carried []core.Pos
}

// apart gives a generator that states claims while others do.
func (g *gen) apart(env *kernel.Env) *gen {
	own := *g
	own.env, own.bound, own.ranges = env, maps.Clone(g.bound), maps.Clone(g.ranges)
	own.out, own.doubts, own.rounds, own.returns = nil, nil, nil, nil
	return &own
}

// factsPerClaim is how many facts cost as much as what a claim costs by itself.
const factsPerClaim = 40

// tooMany ends a function whose claims know too many facts together.
type tooMany struct{}

// taken is how many steps the facts of the claims so far cost.
func (g *gen) taken() int { return g.facts / prover.FactsPerStep }

func (g *gen) prove(st *state, pos core.Pos, what string, goal *kernel.Term) {
	if g.skip || g.making {
		return
	}
	if g.asked() > 0 && len(g.out) >= mostListed {
		panic(enough{})
	}
	// Each part of a claim is shown apart, with those before it as facts.
	if goal.Op == kernel.OpAnd {
		st = st.fork()
		for _, part := range goal.Args {
			g.prove(st, pos, what, part)
			st.assume(part)
		}
		return
	}
	if g.facts += len(st.hyps) + factsPerClaim; g.taken() > g.most {
		panic(tooMany{})
	}
	hyps := append(st.hyps[:len(st.hyps):len(st.hyps)], g.narrow(st, goal)...)
	var whole func(f *kernel.Term)
	whole = func(f *kernel.Term) {
		if all := g.ranges[f.Key()]; all != nil {
			hyps = append(hyps, all)
		} else if f.Op == kernel.OpAnd {
			for _, part := range f.Args {
				whole(part)
			}
		}
	}
	if open(goal) {
		for _, h := range st.hyps {
			whole(h)
		}
	}
	o := &Obligation{Fn: g.name, Pos: pos, What: what, Sequent: kernel.Sequent{Hyps: hyps, Goal: goal}, lasting: st.lasting, Env: g.env, places: g.places}
	if g.anyType && len(g.promised(goal)) > 0 {
		o.now, o.calls = maps.Clone(st.env), st.calls
		maps.Copy(o.now, st.counted)
	}
	g.out = append(g.out, o)
}

// open says whether a goal is about places in lists that are not given: whole
// lists, or places with a variable in them.
func open(goal *kernel.Term) bool {
	// Terms share parts, and each part is looked at once.
	given, closed := map[*kernel.Term]bool{}, map[*kernel.Term]bool{}
	var unknown, about func(t *kernel.Term) bool
	unknown = func(t *kernel.Term) bool {
		if given[t] {
			return false
		}
		is := t.Op == kernel.OpVar || t.Op != kernel.OpLen && slices.ContainsFunc(t.Args, unknown)
		given[t] = !is
		return is
	}
	about = func(t *kernel.Term) bool {
		if closed[t] {
			return false
		}
		is := t.Op == kernel.OpForall ||
			t.Op == kernel.OpEq && t.Args[0].Sort != kernel.Int && t.Args[0].Sort != kernel.Bool ||
			t.Op == kernel.OpAt && unknown(t.Args[1]) ||
			slices.ContainsFunc(t.Args, about)
		closed[t] = !is
		return is
	}
	return about(goal)
}

// narrow says that the elements of sequences such as bytes stay within their
// type, if the goal is about the size of such elements. Code that reads one
// learns it from the read, and this is for proofs.
func (g *gen) narrow(st *state, goal *kernel.Term) []*kernel.Term {
	lists := map[int]*big.Int{} // the largest element of each
	var add func(v *kernel.Term, t *core.Type)
	add = func(v *kernel.Term, t *core.Type) {
		switch {
		case t.Kind == core.Lent:
			add(v, t.Elem)
		case t.IsSeq() && t.Elem.Unsigned() > 0:
			lists[v.Key()] = t.Elem.Most()
		case t.Kind == core.Named:
			if g.hides(v, t) {
				g.ofShown(v, t, func(v *kernel.Term, t *core.Type) []*kernel.Term { add(v, t); return nil })
			} else if d := g.prog.Type(t.Name); d.Struct && d.Machine != nil {
				for i, f := range d.Machine[0].Fields {
					if !f.Ghost {
						add(g.fieldOf(v, t, 0, i, f.Type), f.Type)
					}
				}
			}
		}
	}
	for _, n := range slices.Sorted(maps.Keys(st.env)) { // two names of one value may give it two types
		if t := g.fn.Locals[n].Type; t != nil {
			add(st.env[n], t)
		}
	}
	var out []*kernel.Term
	var within func(t *kernel.Term, all bool)
	within = func(t *kernel.Term, all bool) {
		switch t.Op {
		case kernel.OpForall:
			within(t.Args[1], true)
		case kernel.OpAnd, kernel.OpOr, kernel.OpNot, kernel.OpLe, kernel.OpAdd:
			for _, a := range t.Args {
				within(a, all)
			}
		case kernel.OpAt:
			v, i := t.Args[0], t.Args[1]
			most, ok := lists[v.Key()]
			if !ok {
				return
			}
			if all {
				i = kernel.Var("#each", kernel.Int)
			}
			f := kernel.Or(kernel.Not(inRange(v, i)), upTo(most, kernel.At(v, i)))
			if all {
				delete(lists, v.Key())
				f = kernel.Forall(i, f)
			}
			out = append(out, f)
		}
	}
	if len(lists) > 0 {
		within(goal, false)
	}
	return out
}

func (g *gen) fresh(name string, s kernel.Sort) *kernel.Term {
	g.count++
	return kernel.Var(fmt.Sprintf("%s@%d", name, g.count), s)
}

// binder gives the variable of a quantifier while its body is put together.
func (g *gen) binder(e *core.Expr) *kernel.Term {
	v := g.bound[e]
	if v == nil {
		v = kernel.Var(fmt.Sprintf("#of%d", len(g.bound)+1), kernel.Int)
		g.bound[e] = v
	}
	return v
}

func between(lo, hi int64, t *kernel.Term) *kernel.Term {
	return kernel.And(kernel.Le(kernel.Num(lo), t), kernel.Le(t, kernel.Num(hi)))
}

func upTo(most *big.Int, t *kernel.Term) *kernel.Term {
	return kernel.And(kernel.Le(kernel.Num(0), t), kernel.Le(t, kernel.BigNum(most)))
}

// ranged says that v is a number of the machine type t.
func ranged(v *kernel.Term, t *core.Type) *kernel.Term {
	if t.Kind == core.I64 {
		return machineInt(v)
	}
	return upTo(t.Most(), v)
}

func machineInt(t *kernel.Term) *kernel.Term { return between(math.MinInt64, math.MaxInt64, t) }

// maxLen bounds the length of a stored sequence. The allocator stops the
// program long before one grows this large.
const maxLen = 1 << 56

// always gives the clauses that hold of a finished value of a struct.
func (g *gen) always(v *kernel.Term, t *core.Type) []*kernel.Term {
	out, _ := g.alwaysAt(v, t)
	return out
}

// alwaysAt also gives where each of them stands.
func (g *gen) alwaysAt(v *kernel.Term, t *core.Type) (out []*kernel.Term, at []core.Pos) {
	if t.Kind != core.Named {
		return nil, nil
	}
	conditions := []condition(nil)
	switch {
	case g.veiled(t):
		conditions = g.same.always[t.Logic().Name]
	case g.meant(v, t):
		conditions = g.conditions(t)
	default:
		for _, e := range g.prog.Type(t.Name).Always {
			out, at = append(out, g.meaning(e, env{"self": v})), append(at, e.Pos)
		}
		return out, at
	}
	for _, c := range conditions {
		tell := func() { out, at = append(out, g.meaning(c.says, env{"self": v})), append(at, c.says.Pos) }
		if c.promised {
			tell()
		} else {
			g.unlessVeiled(tell)
		}
	}
	return out, at
}

// open says that the function at hand may be in the middle of changing its own
// value, so that what always holds must be shown again where others see it.
func (g *gen) open(e *core.Expr) bool {
	if e.Kind != core.Var || e.Name != "self" || g.fn.Self == "" || g.ghost ||
		len(g.fn.Params) == 0 || g.fn.Params[0].Name != "self" {
		return false
	}
	return g.fn.Private || g.fn.Params[0].Mode == core.MutRef
}

// stored lists what is true of any value held in memory with type t.
func (g *gen) stored(v *kernel.Term, t *core.Type) []*kernel.Term {
	return append(g.held(v, t), g.always(v, t)...)
}

// held lists what stays true even while a method changes the value.
func (g *gen) held(v *kernel.Term, t *core.Type) []*kernel.Term {
	switch t.Kind {
	case core.I64, core.U8, core.U16, core.U32, core.U64:
		return []*kernel.Term{ranged(v, t)}
	case core.Slice, core.Vec:
		return []*kernel.Term{kernel.Le(kernel.Len(v), kernel.Num(maxLen))}
	case core.Lent:
		return g.held(v, t.Elem)
	case core.Coroutine:
		return g.plain(v, t.Elem)
	case core.Sender, core.Receiver, core.Atomic:
		return nil
	case core.Named:
		if g.hides(v, t) {
			return g.ofShown(v, t, g.stored)
		}
		d := g.prog.Type(t.Name)
		if !d.Struct || d.Machine == nil {
			return nil
		}
		var out []*kernel.Term
		for i, f := range d.Machine[0].Fields {
			if !f.Ghost {
				out = append(out, g.stored(g.fieldOf(v, t, 0, i, f.Type), f.Type)...)
			}
		}
		return out
	}
	return nil
}

func field(t *kernel.Term, variant, index int, s kernel.Sort) *kernel.Term {
	if t.Op == kernel.OpCon && t.Variant == variant {
		return t.Args[index]
	}
	return kernel.Field(t, variant, index, s)
}

func hasTag(t *kernel.Term, variant int) *kernel.Term {
	if t.Op == kernel.OpCon {
		if t.Variant == variant {
			return kernel.True()
		}
		return kernel.False()
	}
	return kernel.Eq(kernel.Tag(t), kernel.Num(int64(variant)))
}

func same(a, b *kernel.Term) *kernel.Term {
	if a.Sort == kernel.Bool {
		return kernel.Iff(a, b)
	}
	return kernel.Eq(a, b)
}

func choose(c, a, b *kernel.Term) *kernel.Term {
	switch {
	case c.Op == kernel.OpTrue:
		return a
	case c.Op == kernel.OpFalse:
		return b
	case a.Sort == kernel.Bool:
		return kernel.Or(kernel.And(c, a), kernel.And(kernel.Not(c), b))
	}
	return kernel.Ite(c, a, b)
}

type env map[string]*kernel.Term

func (e env) with(name string, t *kernel.Term) env {
	out := make(env, len(e)+1)
	for k, v := range e {
		out[k] = v
	}
	out[name] = t
	return out
}

// seen is told of each call, and of each value that is made, with the conditions under
// which it is evaluated.
type seen func(e *core.Expr, guard, args []*kernel.Term)

// term gives a specification expression its meaning.
func (g *gen) term(e *core.Expr, in env, guard []*kernel.Term, visit seen) *kernel.Term {
	under := func(a *core.Expr, in env, extra ...*kernel.Term) *kernel.Term {
		return g.term(a, in, append(guard[:len(guard):len(guard)], extra...), visit)
	}
	if x := g.lifts(e); x != nil {
		return under(x, in)
	}
	switch e.Kind {
	case core.And:
		c := under(e.Args[0], in)
		return kernel.And(c, under(e.Args[1], in, c))
	case core.Or:
		c := under(e.Args[0], in)
		return kernel.Or(c, under(e.Args[1], in, kernel.Not(c)))
	case core.Cond:
		c := under(e.Args[0], in)
		return choose(c, under(e.Args[1], in, c), under(e.Args[2], in, kernel.Not(c)))
	case core.LetIn:
		return under(e.Args[1], in.with(e.Name, under(e.Args[0], in)))
	case core.Case:
		t := under(e.Args[0], in)
		var out *kernel.Term
		for i := len(e.Arms) - 1; i >= 0; i-- {
			a := e.Arms[i]
			c := g.is(t, e.Args[0].Type, a.Variant)
			r := under(a.Result, g.bind(a, t, e.Args[0].Type, in), c)
			if out == nil {
				out = r
			} else {
				out = choose(c, r, out)
			}
		}
		return out
	case core.All, core.Any:
		return g.quantified(e, in, guard, visit)
	}
	args := make([]*kernel.Term, len(e.Args))
	for i, a := range e.Args {
		args[i] = under(a, in)
	}
	if (e.Kind == core.Call || e.Kind == core.Make) && visit != nil {
		visit(e, guard, args)
	}
	if e.Kind == core.Model { // what a value stands for may take calls as well
		if g.same.one(e.Args[0].Type) {
			return args[0]
		}
		return g.term(g.prog.Type(e.Args[0].Type.Name).Model, env{"self": args[0]}, guard, visit)
	}
	return g.apply(e, args, in)
}

func (g *gen) bind(a *core.Arm, t *kernel.Term, of *core.Type, in env) env {
	if g.thin(of) {
		if a.Binds[0] != "_" {
			in = in.with(a.Binds[0], t)
		}
		return in
	}
	for i, f := range g.env.Data[t.Sort].Variants[a.Variant].Fields {
		if a.Binds[i] != "_" {
			in = in.with(a.Binds[i], field(t, a.Variant, i, f))
		}
	}
	return in
}

func bytesOf(s string) *kernel.Term {
	t, octet := kernel.Empty(kernel.ListOf(kernel.Int)), octets()
	for i := 0; i < len(s); i++ {
		t = kernel.Push(t, octet[s[i]])
	}
	return t
}

// octets has a term for each byte. A text of a program may have a million of them, and a term of
// its own for each would be most of what a check holds in memory.
var octets = sync.OnceValue(func() []*kernel.Term {
	out := make([]*kernel.Term, 256)
	for i := range out {
		out[i] = kernel.Num(int64(i))
		out[i].Settle() // many claims may read it at once
	}
	return out
})

func (g *gen) apply(e *core.Expr, args []*kernel.Term, in env) *kernel.Term {
	if len(args) > 0 && args[0].Sort == real || e.Kind == core.Math || e.Kind == core.Real {
		if t := float(e, args); t != nil {
			return t
		}
	}
	switch e.Kind {
	case core.Num:
		return kernel.BigNum(e.Num)
	case core.Truth:
		if e.Settled() {
			return kernel.App("on "+e.Name, kernel.Bool)
		}
		if e.Name == "True" {
			return kernel.True()
		}
		return kernel.False()
	case core.Text:
		return bytesOf(e.Name)
	case core.Var:
		if t := in[e.Name]; t != nil {
			return t
		}
	case core.Old:
		return in["old "+e.Name]
	case core.Neg:
		return kernel.Mul(kernel.Num(-1), args[0])
	case core.Not:
		return kernel.Not(args[0])
	case core.Add:
		return kernel.Add(args...)
	case core.Sub:
		return kernel.Sub(args[0], args[1])
	case core.Mul:
		return kernel.Mul(args[0], args[1])
	case core.Div:
		return kernel.Div(args[0], args[1])
	case core.Mod:
		return kernel.Mod(args[0], args[1])
	case core.BitAnd:
		return kernel.App(g.prog.Bits+"both", kernel.Int, args...)
	case core.BitOr:
		return kernel.App(g.prog.Bits+"either", kernel.Int, args...)
	case core.BitXor:
		return kernel.App(g.prog.Bits+"differ", kernel.Int, args...)
	case core.Shl:
		return kernel.Mul(args[0], kernel.App(g.prog.Bits+"two", kernel.Int, args[1]))
	case core.Shr:
		return kernel.Div(args[0], kernel.App(g.prog.Bits+"two", kernel.Int, args[1]))
	case core.Lt:
		return kernel.Lt(args[0], args[1])
	case core.Le:
		return kernel.Le(args[0], args[1])
	case core.Eq:
		return same(args[0], args[1])
	case core.Ne:
		return kernel.Not(same(args[0], args[1]))
	case core.Index:
		return kernel.At(args[0], args[1])
	case core.SliceOf:
		return kernel.Slice(args[0], args[1], args[2])
	case core.Len:
		return kernel.Len(args[0])
	case core.Size:
		return kernel.Rank(args[0])
	case core.Set:
		return kernel.Set(args[0], args[1], args[2])
	case core.Concat:
		if b := args[1]; b.Op == kernel.OpPush && b.Args[0].Op == kernel.OpEmpty {
			return kernel.Push(args[0], b.Args[1])
		}
		return kernel.Concat(args[0], args[1])
	case core.ListOf:
		t := kernel.Empty(g.sortOf(e.Type))
		for _, a := range args {
			t = kernel.Push(t, a)
		}
		return t
	case core.Make:
		return g.made(e.Type, e.Variant, args)
	case core.Field:
		return g.part(args[0], e.Args[0].Type, e.Variant, e.Index, e.Type)
	case core.Is:
		return g.is(args[0], e.Args[0].Type, e.Variant)
	case core.Hash:
		// Values that proofs take for equal may be stored in different ways, such
		// as [u8] and [i64], and only equal values of one stored type hash alike.
		t := e.Args[0].Type
		if t.Kind == core.Slice {
			t = &core.Type{Kind: core.Vec, Elem: t.Elem}
		}
		return kernel.App("hash "+t.String(), kernel.Int, args...)
	case core.Holds:
		return kernel.And(g.meanings(g.prog.Type(e.Args[0].Type.Name).Always, env{"self": args[0]})...)
	case core.Call:
		if g.itself(g.prog.Def(e.Name)) || g.listItself(e, args) {
			return args[len(args)-1]
		}
		return kernel.App(g.named(e.Name), g.sortOf(e.Type), args...)
	case core.Fit, core.Shown:
		return args[0]
	}
	panic("no meaning for expression at " + e.Pos.String())
}

// longest is the largest literal domain that is written out case by case.
const longest = 16

// written lists the values a quantifier ranges over when the program text
// gives them all.
func written(e *core.Expr) []*core.Expr {
	number := func(n int64) *core.Expr {
		return &core.Expr{Kind: core.Num, Pos: e.Pos, Type: &core.Type{Kind: core.Int}, Num: big.NewInt(n)}
	}
	var out []*core.Expr
	switch {
	case len(e.Args) == 2 && e.Args[0].Kind == core.Text && len(e.Args[0].Name) <= longest:
		for _, b := range []byte(e.Args[0].Name) {
			out = append(out, number(int64(b)))
		}
	case len(e.Args) == 2 && e.Args[0].Kind == core.ListOf && len(e.Args[0].Args) <= longest:
		out = e.Args[0].Args
	case len(e.Args) == 3 && e.Args[0].Kind == core.Num && e.Args[1].Kind == core.Num:
		lo, hi := e.Args[0].Num, e.Args[1].Num
		if n := new(big.Int).Sub(hi, lo); n.IsInt64() && n.Int64() <= longest && lo.IsInt64() {
			for i := int64(0); i < n.Int64(); i++ {
				out = append(out, number(lo.Int64()+i))
			}
		}
	}
	return out
}

// domain names the values a quantifier speaks of and says which they are: one
// variable v, the value it stands for, and what is true of v.
func (g *gen) domain(e *core.Expr, in env, v *kernel.Term, guard []*kernel.Term, visit seen) (*kernel.Term, []*kernel.Term) {
	switch len(e.Args) {
	case 2:
		if s := e.Args[0]; s.Kind == core.SliceOf {
			// The elements of a part of a list are those of the list from one
			// place to another. Said like this, a claim on one part tells of
			// other parts.
			l, from, to := g.term(s.Args[0], in, guard, visit), g.term(s.Args[1], in, guard, visit), g.term(s.Args[2], in, guard, visit)
			domain := []*kernel.Term{kernel.Le(kernel.Num(0), v), kernel.Lt(v, kernel.Len(l))}
			if from.Op != kernel.OpNum || from.Num.Sign() != 0 {
				domain = append(domain, kernel.Le(from, v))
			}
			if to.Key() != kernel.Len(l).Key() {
				domain = append(domain, kernel.Lt(v, to))
			}
			return kernel.At(l, v), domain
		}
		l := g.term(e.Args[0], in, guard, visit)
		return kernel.At(l, v), []*kernel.Term{kernel.Le(kernel.Num(0), v), kernel.Lt(v, kernel.Len(l))}
	case 3:
		lo, hi := g.term(e.Args[0], in, guard, visit), g.term(e.Args[1], in, guard, visit)
		return v, []*kernel.Term{kernel.Le(lo, v), kernel.Lt(v, hi)}
	}
	return v, nil
}

func (g *gen) quantified(e *core.Expr, in env, guard []*kernel.Term, visit seen) *kernel.Term {
	if cases := written(e); cases != nil {
		all := make([]*kernel.Term, len(cases))
		for i, x := range cases {
			all[i] = g.term(e.Args[len(e.Args)-1], in.with(e.Name, g.term(x, in, guard, visit)), guard, visit)
		}
		if e.Kind != core.All {
			return kernel.Or(all...)
		}
		out := kernel.And(all...)
		if len(e.Args) == 3 && len(all) > 1 {
			if g.ranges == nil {
				g.ranges = map[int]*kernel.Term{}
			}
			g.ranges[out.Key()] = g.whole(e, in, guard, visit)
		}
		return out
	}
	return g.whole(e, in, guard, visit)
}

// whole states a claim about all or some values with a quantifier.
func (g *gen) whole(e *core.Expr, in env, guard []*kernel.Term, visit seen) *kernel.Term {
	v := g.binder(e)
	of, domain := g.domain(e, in, v, guard, visit)
	var out []*kernel.Term
	for _, d := range domain {
		out = append(out, kernel.Not(d))
	}
	body := g.term(e.Args[len(e.Args)-1], in.with(e.Name, of), append(guard[:len(guard):len(guard)], domain...), visit)
	if e.Kind == core.All {
		return kernel.Forall(v, kernel.Or(append(out, body)...))
	}
	return kernel.Not(kernel.Forall(v, kernel.Or(append(out, kernel.Not(body))...)))
}

func (g *gen) meaning(e *core.Expr, in env) *kernel.Term { return g.term(e, in, nil, nil) }

func (g *gen) meanings(es []*core.Expr, in env) []*kernel.Term {
	out := make([]*kernel.Term, len(es))
	for i, e := range es {
		out[i] = g.meaning(e, in)
	}
	return out
}

// smaller says that next comes before old in the order that every descent
// must end in: compare the first measure, then the second, and so on.
func smaller(next, old []*kernel.Term) *kernel.Term {
	var cases, equal []*kernel.Term
	for i := range old {
		step := append(equal[:len(equal):len(equal)], kernel.Le(kernel.Num(0), old[i]), kernel.Lt(next[i], old[i]))
		cases = append(cases, kernel.And(step...))
		equal = append(equal, kernel.Eq(next[i], old[i]))
	}
	if len(cases) == 1 {
		return cases[0]
	}
	return kernel.Or(cases...)
}
