package frontend

import "github.com/saru-lang/saru/pkg/core"

// A pure fn of spec.sa says what is true of its result, and that this depends
// on nothing but the parameters:
//
//	pure fn toLower(c: int) -> int:
//	    ensure not 0 <= c < 128 or result == strings.lower(c)
//
// So promises and proofs can speak of what it gives. They know a function of
// which nothing is known but the ensure lines. That there is one follows from
// the impl, so the proof of that does not know what pure functions promise:
// with an ensure line that nothing can fulfil, it would prove itself.
const steady = "pure"

// steady makes the promise that was just read a pure one.
func (p *parser) steady(pos core.Pos) {
	specs := p.src.specs
	if len(specs) == 0 || specs[len(specs)-1].Pos.Line < pos.Line {
		core.Fail(pos, "syntax", "a pure fn gives a result, and changes no parameter")
	}
	s := specs[len(specs)-1]
	if s.Returns != nil {
		core.Fail(pos, "syntax", "%s says what it gives, so it is pure without the word", s.Name)
	}
	if len(s.params) > 0 {
		core.Fail(pos, "syntax", "a pure fn takes no types")
	}
	s.steady = true
}

// steadies requires of each pure fn that its impl always gives the same. What it
// is given has to be equal for the impl whenever it is for promises, which two
// maps with another order inside, for example, are not.
func (c *checker) steadies() {
	for _, s := range c.prog.Specs {
		if !s.Steady {
			continue
		}
		for _, p := range s.Params {
			t := p.Type
			if t.Kind == core.List {
				t = t.Elem
			}
			if t.Kind != core.Int && t.Kind != core.Bool {
				core.Fail(s.Pos, "type", "a pure fn takes numbers, truths and lists of them, and %s is none", p.Name)
			}
		}
		for _, f := range c.prog.Fns {
			if f.Implements == s && (!c.prog.Sure(f) || c.prog.Varies(f)) {
				core.Fail(s.Pos, "effect", "%s is pure, but its impl uses the system, a channel or a Latest, which may give something else each time", s.Name)
			}
		}
	}
}
