package prover

import "github.com/saru-lang/saru/pkg/kernel"

// sign says how facts speak of a truth: that it holds, that it does not, or both.
type sign uint8

const (
	holds sign = 1 << iota
	fails
)

// truth is a field that is true or false, of any value of its type.
type truth struct {
	of             kernel.Sort
	variant, index int
}

type truths struct {
	signs map[truth]sign
	whole map[kernel.Sort]bool // the types of values that a def takes or gives
	data  map[kernel.Sort]*kernel.Data
	read  map[*kernel.Term]sign
}

// moot lists the facts that no proof needs. "not a or b" is one of them if nothing
// says that a holds: with a false, all facts of this kind hold.
//
// Types have such facts about what only their own code sees. Whoever uses a table
// knows "if it is complete, its places are right" of every state of it, and would
// look at both cases of each.
func moot(env *kernel.Env, facts []*kernel.Term) map[int]bool {
	ts := &truths{signs: map[truth]sign{}, whole: map[kernel.Sort]bool{}, data: env.Data, read: map[*kernel.Term]sign{}}
	for _, f := range facts {
		ts.note(f, holds)
	}
	out := map[int]bool{}
	for i, f := range facts {
		if f.Op != kernel.OpOr {
			continue
		}
		for _, a := range f.Args {
			how := holds
			if a.Op == kernel.OpNot {
				a, how = a.Args[0], fails
			}
			if t, ok := truthOf(a); ok && !ts.whole[t.of] && ts.signs[t] == how {
				out[i] = true
			}
		}
	}
	return out
}

func truthOf(t *kernel.Term) (truth, bool) {
	if t.Op != kernel.OpField || t.Sort != kernel.Bool {
		return truth{}, false
	}
	return truth{t.Args[0].Sort, t.Variant, t.Index}, true
}

func (ts *truths) note(t *kernel.Term, how sign) {
	if ts.read[t]&how == how {
		return
	}
	ts.read[t] |= how
	if is, ok := truthOf(t); ok {
		ts.signs[is] |= how
	}
	inside := holds | fails
	switch t.Op {
	case kernel.OpAnd, kernel.OpOr, kernel.OpForall:
		inside = how
	case kernel.OpNot:
		inside = how>>1 | how<<1&fails
	}
	made := t.Op == kernel.OpApp || t.Op == kernel.OpCon
	if made {
		ts.open(t.Sort)
	}
	for _, a := range t.Args {
		if made {
			ts.open(a.Sort)
		}
		ts.note(a, inside)
	}
}

// open notes that a def takes or gives a value of a type, so that it may look at any part
// of it or say what that is.
func (ts *truths) open(of kernel.Sort) {
	if ts.whole[of] {
		return
	}
	ts.whole[of] = true
	if e := of.Elem(); e != "" {
		ts.open(e)
	}
	if d := ts.data[of]; d != nil {
		for _, v := range d.Variants {
			for _, f := range v.Fields {
				ts.open(f)
			}
		}
	}
}
