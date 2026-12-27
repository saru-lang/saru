package verify

import (
	"github.com/saru-lang/saru/pkg/kernel"
)

// A call gives a value that claims have a name for, and what is promised of it are
// facts about the name. Where a promise says "result == t", claims can as well have t
// in the place of the name: the facts are then those about t, and no more is assumed.
// It matters where the prover computes. The value of json.encode(["a"]) is known, and
// that of json.encode([x]) is not, though x is known to be "a".

// exactly gives what v is by some claims, if they say so in one equation or in one for
// each field of a type that has only one form. It gives nil if they do not.
func (g *gen) exactly(v *kernel.Term, claims []contract) *kernel.Term {
	said := map[int]*kernel.Term{}
	var hear func(f *kernel.Term)
	hear = func(f *kernel.Term) {
		if f.Op == kernel.OpAnd {
			for _, a := range f.Args {
				hear(a)
			}
		}
		if f.Op != kernel.OpEq {
			return
		}
		for i, a := range f.Args {
			if b := f.Args[1-i]; said[a.Key()] == nil && !b.Free()[v.Name] {
				said[a.Key()] = b
			}
		}
	}
	for _, c := range claims {
		hear(c.f)
	}
	if is := said[v.Key()]; is != nil {
		return g.opened(is)
	}
	d := g.env.Data[v.Sort]
	if d == nil || len(d.Variants) != 1 || len(d.Variants[0].Fields) == 0 {
		return nil
	}
	args := make([]*kernel.Term, len(d.Variants[0].Fields))
	for i, s := range d.Variants[0].Fields {
		is := said[kernel.Field(v, 0, i, s).Key()]
		if is == nil {
			return nil
		}
		args[i] = joined(is)
	}
	return kernel.Con(v.Sort, 0, args...)
}

// opened gives the value of a def without parameters that writes one out, as that of a
// text does. A promise has the text itself there.
func (g *gen) opened(t *kernel.Term) *kernel.Term {
	if t.Op == kernel.OpApp && len(t.Args) == 0 {
		if d := g.env.Defs[t.Name]; d != nil && !d.Shut && d.Body != nil && d.Body.Op == kernel.OpCon {
			return d.Body
		}
	}
	return t
}

// joined leaves out the empty list ahead of what is added to it.
func joined(t *kernel.Term) *kernel.Term {
	if t.Op == kernel.OpConcat && t.Args[0].Op == kernel.OpEmpty {
		return t.Args[1]
	}
	return t
}

// repeats says that a promise only tells what the value that stands for a name is.
func repeats(f *kernel.Term) bool {
	return f.Op == kernel.OpEq && joined(f.Args[0]).Key() == joined(f.Args[1]).Key()
}
