package verify

import (
	"maps"
	"math/big"
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// Where ways through a function are put together, a number says which of them it was, and
// what is known of one of them holds if the number is that one. To find a proof with that
// alone, a search has to go back through all choices, and each doubles its work. So a state
// also has what follows from the ends whichever way it was: how large a number is and how
// it goes with others that changed, how long a list is, and which truths stay. All of
// this is true by how it is put together, or has a proof that the kernel took.

// joined gives a state of which all is true that is true of each of the ends, which began
// as st.
func (g *gen) joined(st *state, ends []*state) *state {
	g.met = true
	at := st.fork()
	in := make([]spans, len(ends))
	for k, end := range ends {
		in[k] = spansOf(end.hyps)
	}
	var parts []part
	for _, n := range slices.Sorted(maps.Keys(st.env)) {
		values := make([]*kernel.Term, len(ends))
		for k, end := range ends {
			values[k] = end.env[n]
		}
		if at.env[n] = values[0]; !alike(values) {
			g.renew(at, n)
			parts = append(parts, g.parts(at.env[n], st.env[n], values)...)
		}
	}
	known := spansOf(at.hyps)
	t := g.teller(parts, len(ends))
	at.assume(append(t.bounds(), t.some())...)
	learned := make([][]*kernel.Term, len(ends))
	for k, end := range ends {
		learned[k] = end.hyps[len(st.hyps):]
	}
	at.assume(t.each(learned)...)
	for _, p := range parts {
		at.assume(p.within(known, in)...)
		at.assume(t.says(p)...)
	}
	g.meet(at, st, ends)
	at.due = t.due(st, ends)
	return at
}

func alike(ts []*kernel.Term) bool {
	return !slices.ContainsFunc(ts, func(t *kernel.Term) bool { return t.Key() != ts[0].Key() })
}

// part is a variable, a field of one or the length of a list, and what it is in each way.
type part struct {
	v, old *kernel.Term // what it is now, and what it was before the ways parted
	values []*kernel.Term
	// by has how much each value is above the first one, if these are numbers that are
	// known.
	by []*big.Int
	// inside says that what it is in each way is said of the value that it belongs to.
	inside bool
}

func newPart(v, old *kernel.Term, values []*kernel.Term) part {
	p := part{v: v, old: old, values: values}
	if v.Sort != kernel.Int {
		return p
	}
	for _, x := range values {
		by := kernel.Constant(kernel.Sub(x, values[0]))
		if by == nil {
			p.by = nil
			break
		}
		p.by = append(p.by, by)
	}
	return p
}

// parts gives a variable that is not the same in all ways, and what is inside of it.
func (g *gen) parts(v, old *kernel.Term, values []*kernel.Term) []part {
	out := []part{newPart(v, old, values)}
	add := func(ps ...part) {
		for _, p := range ps {
			p.inside = true
			out = append(out, p)
		}
	}
	if d := g.env.Data[v.Sort]; d != nil && len(d.Variants) == 1 && !alike(values) {
		for i, s := range d.Variants[0].Fields {
			fields := make([]*kernel.Term, len(values))
			for k, x := range values {
				fields[k] = field(x, 0, i, s)
			}
			add(g.parts(field(v, 0, i, s), field(old, 0, i, s), fields)...)
		}
	}
	if v.Sort.Elem() != "" && !alike(values) {
		sizes := make([]*kernel.Term, len(values))
		for k, x := range values {
			sizes[k] = size(x)
		}
		add(newPart(kernel.Len(v), kernel.Len(old), sizes))
	}
	return out
}

// size gives the length of a list by those of the parts that it is joined from.
func size(l *kernel.Term) *kernel.Term {
	switch l.Op {
	case kernel.OpEmpty:
		return kernel.Num(0)
	case kernel.OpPush:
		return kernel.Add(size(l.Args[0]), kernel.Num(1))
	case kernel.OpConcat:
		return kernel.Add(size(l.Args[0]), size(l.Args[1]))
	case kernel.OpSet:
		return size(l.Args[0])
	}
	return kernel.Len(l)
}

// within says between which numbers a part is, and how far from what it was.
func (p part) within(known spans, in []spans) []*kernel.Term {
	if p.v.Sort != kernel.Int || alike(p.values) {
		return nil
	}
	at, moved := make([]span, len(in)), make([]span, len(in))
	for k, x := range p.values {
		at[k], moved[k] = in[k].of(x), in[k].of(kernel.Sub(x, p.old))
	}
	is := known.of(p.v)
	out := all(at).facts(p.v, kernel.Num(0), is)
	if p.by == nil {
		out = append(out, all(moved).facts(p.v, p.old, is.plus(known.of(p.old).times(big.NewInt(-1))))...)
	}
	return out
}

// bounds says that a part is between the least and the greatest of its values.
func (p part) bounds() []*kernel.Term {
	least, most := 0, 0
	for k, by := range p.by {
		if by.Cmp(p.by[least]) < 0 {
			least = k
		}
		if by.Cmp(p.by[most]) > 0 {
			most = k
		}
	}
	return []*kernel.Term{kernel.Le(p.values[least], p.v), kernel.Le(p.v, p.values[most])}
}

// teller is a number that has another value in each way, and so tells which one it is.
type teller struct{ part }

// teller finds a part that differs in all ways, or makes a number that does.
func (g *gen) teller(parts []part, ways int) teller {
	for _, p := range parts {
		seen := map[string]bool{}
		for _, by := range p.by {
			seen[by.String()] = true
		}
		if len(seen) == ways {
			return teller{p}
		}
	}
	each := make([]*kernel.Term, ways)
	for k := range each {
		each[k] = kernel.Num(int64(k))
	}
	return teller{newPart(g.fresh("way", kernel.Int), kernel.Num(0), each)}
}

func (t teller) is(k int) *kernel.Term { return kernel.Eq(t.v, t.values[k]) }

// some says that it was one of the ways.
func (t teller) some() *kernel.Term {
	ways := make([]*kernel.Term, len(t.values))
	for k := range ways {
		ways[k] = t.is(k)
	}
	return kernel.Or(ways...)
}

// in says that f holds in one of the ways. The search looks at all cases of one choice at
// once, so what is a choice already gets one more case.
func (t teller) in(k int, f *kernel.Term) *kernel.Term {
	if f.Op == kernel.OpOr {
		return kernel.Or(append([]*kernel.Term{kernel.Not(t.is(k))}, f.Args...)...)
	}
	return kernel.Implies(t.is(k), f)
}

// each says of facts for each of the ways when they hold: always if all of them have it.
func (t teller) each(facts [][]*kernel.Term) (out []*kernel.Term) {
	ways := map[int]int{} // of the first ones, in how many a fact is
	for k, fs := range facts {
		for _, f := range fs {
			if ways[f.Key()] == k {
				ways[f.Key()]++
			}
		}
	}
	for k, fs := range facts {
		for _, f := range fs {
			if ways[f.Key()] < len(facts) {
				out = append(out, t.in(k, f))
			} else if k == 0 {
				out = append(out, f)
			}
		}
	}
	return out
}

// due says what is known of the coroutines once they were waited for.
func (t teller) due(st *state, ends []*state) map[string][]*kernel.Term {
	var out map[string][]*kernel.Term
	for n := range st.env {
		facts := make([][]*kernel.Term, len(ends))
		for k, end := range ends {
			facts[k] = end.due[n]
		}
		if due := t.each(facts); due != nil {
			if out == nil {
				out = map[string][]*kernel.Term{}
			}
			out[n] = due
		}
	}
	return out
}

// says gives what a part is in each way, and what follows whichever way it was.
func (t teller) says(p part) (out []*kernel.Term) {
	switch {
	case p.v == t.v:
		return nil
	case alike(p.values):
		return []*kernel.Term{same(p.v, p.values[0])}
	case p.by != nil:
		if f := t.line(p); f != nil {
			return []*kernel.Term{f}
		}
		out = p.bounds()
	case p.v.Sort == kernel.Bool:
		return t.truth(p)
	}
	if p.inside {
		return out
	}
	for k, x := range p.values {
		out = append(out, t.in(k, same(p.v, x)))
	}
	return out
}

// line says that a part grows in line with the one that tells the ways apart, if it does.
func (t teller) line(p part) *kernel.Term {
	run, rise := t.by[1], p.by[1]
	for k := range p.by {
		if new(big.Int).Mul(p.by[k], run).Cmp(new(big.Int).Mul(t.by[k], rise)) != 0 {
			return nil
		}
	}
	moved := func(p part, by *big.Int) *kernel.Term {
		return kernel.Mul(kernel.BigNum(by), kernel.Sub(p.v, p.values[0]))
	}
	return kernel.Eq(moved(p, run), moved(t.part, rise))
}

// truth says what a part is that is true or false. If no way makes a truth false, it is
// still one whichever way it was, and so with what is false.
func (t teller) truth(p part) (out []*kernel.Term) {
	only := func(what kernel.Op) bool {
		return !slices.ContainsFunc(p.values, func(x *kernel.Term) bool { return x.Op != what && x.Key() != p.old.Key() })
	}
	not := kernel.Not(p.v)
	stays, falls := only(kernel.OpTrue), only(kernel.OpFalse)
	if stays {
		out = append(out, or(kernel.Not(p.old), p.v))
	}
	if falls {
		out = append(out, or(p.old, not))
	}
	if p.inside {
		return out
	}
	for k, x := range p.values {
		other := kernel.Not(t.is(k))
		if x.Op != kernel.OpTrue && (!falls || x.Op == kernel.OpFalse) {
			out = append(out, or(other, not, x))
		}
		if x.Op != kernel.OpFalse && (!stays || x.Op == kernel.OpTrue) {
			out = append(out, or(other, p.v, kernel.Not(x)))
		}
	}
	return out
}

// or leaves out what is false.
func or(fs ...*kernel.Term) *kernel.Term {
	return kernel.Or(slices.DeleteFunc(fs, func(f *kernel.Term) bool { return f.Op == kernel.OpFalse })...)
}
