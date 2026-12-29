package verify

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// reads writes a goal, and what is known there, as a program would say it. A variable that the
// goal has in one state alone is written without the number of that state, and it means its
// value at this place. The result of a call reads NAME(…).
func (o *Obligation) reads() *writer {
	by := map[string][]string{}
	for n := range o.Sequent.Goal.Free() {
		if !strings.HasPrefix(n, "#") {
			by[o.called(n)] = append(by[o.called(n)], n)
		}
	}
	names, used, changed := map[string]string{}, map[string]bool{}, o.changed()
	for short, ns := range by {
		used[short] = true
		if at := slices.Index(ns, short); at >= 0 && changed[short] {
			ns = slices.Delete(ns, at, at+1)
		}
		if len(ns) > 1 {
			for _, n := range ns {
				if _, state, ok := strings.Cut(n, "@"); ok && o.places[n] != "" {
					names[n] = short + "@" + state
				}
			}
		}
		if len(ns) != 1 {
			continue
		}
		names[ns[0]] = short
		if o.from != nil && strings.Contains(ns[0], "@") && o.places[ns[0]] == "" && !o.isVariable(ns[0]) && o.from.g.prog.Fn(short) != nil {
			names[ns[0]] = untypedAll(short) + "(…)"
		}
	}
	// What a parameter held at first is not what it holds now.
	for p := range changed {
		names[p] = "old(" + p + ")"
	}
	// The facts can have more states than the goal.
	for n, place := range o.places {
		if _, state, _ := strings.Cut(n, "@"); names[n] == "" {
			names[n] = place + "@" + state
		}
	}
	return &writer{Env: o.Env, names: names, used: used, outsider: o.outsider()}
}

// called is what the program calls a variable.
func (o *Obligation) called(name string) string {
	if place := o.places[name]; place != "" {
		return place
	}
	return base(name)
}

// changed has the parameters that calls ahead of the claim may have changed.
func (o *Obligation) changed() map[string]bool {
	out := map[string]bool{}
	if o.from == nil || len(o.places) == 0 {
		return out
	}
	for _, t := range append(o.Sequent.Hyps[:len(o.Sequent.Hyps):len(o.Sequent.Hyps)], o.Sequent.Goal) {
		for n := range t.Free() {
			if place := o.places[n]; place != "" && slices.ContainsFunc(o.from.fn.Params, func(p core.Param) bool { return p.Name == place && p.Mode == core.MutRef }) {
				out[place] = true
			}
		}
	}
	return out
}

// untypedAll leaves out all type arguments in the name of a function, those of the type that
// it is a method of too.
func untypedAll(name string) string {
	if param, _, ok := strings.Cut(name, ": fn("); ok { // a function that is a parameter
		return param
	}
	var b strings.Builder
	depth := 0
	for _, c := range core.PlainName(name) {
		switch {
		case c == '[':
			depth++
		case c == ']':
			depth--
		case depth == 0:
			b.WriteRune(c)
		}
	}
	return b.String()
}

func (o *Obligation) isVariable(name string) bool {
	name, _, _ = strings.Cut(name, "@")
	_, local := o.from.fn.Locals[name]
	return local || slices.ContainsFunc(o.from.fn.Params, func(p core.Param) bool { return p.Name == name })
}

// base is the name of a variable without the number of its state, and without the mark of one
// that has the name of another.
func base(name string) string {
	name, _, _ = strings.Cut(name, "@")
	if i := strings.LastIndexByte(name, '\''); i > 0 && strings.Trim(name[i+1:], "0123456789") == "" {
		name = name[:i]
	}
	return name
}

// letters are for what a claim about all numbers of a range calls each of them.
var letters = strings.Split("i j k n m p q r", " ")

func (e *writer) letter() string { return e.nameOf(letters) }

// nameOf gives the first of some names that nothing else has here.
func (e *writer) nameOf(some []string) string {
	for _, l := range some {
		if !e.used[l] && !slices.Contains(e.binds, l) {
			return l
		}
	}
	return "i" + strings.Repeat("'", len(e.binds))
}

// quantified writes a claim about all elements or numbers, or about any if not is set.
func (e *writer) quantified(t *kernel.Term, not bool) string {
	v, parts := t.Args[0], []*kernel.Term{t.Args[1]}
	if t.Args[1].Op == kernel.OpOr {
		parts = slices.Clone(t.Args[1].Args)
	}
	name := e.letter()
	was, bound := e.names[v.Name]
	if e.names == nil {
		e.names = map[string]string{}
	}
	e.names[v.Name] = name
	e.binds = append(e.binds, name)
	defer func() {
		e.binds = e.binds[:len(e.binds)-1]
		if delete(e.names, v.Name); bound {
			e.names[v.Name] = was
		}
	}()
	var low, high *kernel.Term
	parts = slices.DeleteFunc(parts, func(p *kernel.Term) bool {
		if n := below(p, v); n != nil && low == nil {
			low = n
			return true
		}
		if n := from(p, v); n != nil && high == nil {
			high = n
			return true
		}
		return false
	})
	word, says := "all(", ""
	if not {
		word = "any("
		for i, p := range parts {
			parts[i] = kernel.Not(p)
		}
		says = bare(e.show(kernel.And(parts...)))
	} else {
		says = bare(e.either(parts))
	}
	switch {
	case low == nil || high == nil:
		return word + says + " for every int " + name + ")"
	case low.Op == kernel.OpNum && low.Num.Sign() == 0:
		return word + says + " for " + name + " in range(" + e.alone(high) + "))"
	}
	return word + says + " for " + name + " in range(" + e.alone(low) + ", " + e.alone(high) + "))"
}

// bare takes off the parentheses around all of a text.
func bare(text string) string {
	if !strings.HasPrefix(text, "(") {
		return text
	}
	depth := 0
	for i, c := range text {
		switch c {
		case '(':
			depth++
		case ')':
			depth--
		}
		if depth == 0 && i < len(text)-1 {
			return text
		}
	}
	return text[1 : len(text)-1]
}

// below gives the n of v < n, and from that of n <= v, as a claim about a range leaves them out.
func below(p, v *kernel.Term) *kernel.Term {
	if p.Op == kernel.OpNot && p.Args[0].Op == kernel.OpLe && p.Args[0].Args[1].Key() == v.Key() {
		return p.Args[0].Args[0]
	}
	if p.Op == kernel.OpLe {
		if a, ok := less(p.Args[0]); ok && a.Key() == v.Key() {
			return p.Args[1]
		}
	}
	return nil
}

func from(p, v *kernel.Term) *kernel.Term {
	if p.Op == kernel.OpNot && p.Args[0].Op == kernel.OpLe {
		if a, ok := less(p.Args[0].Args[0]); ok && a.Key() == v.Key() {
			return p.Args[0].Args[1]
		}
	}
	if p.Op == kernel.OpLe && p.Args[1].Key() == v.Key() {
		return p.Args[0]
	}
	return nil
}

// either writes alternatives, those of an implication and of two truths that are the same as
// such.
func (e *writer) either(ts []*kernel.Term) string {
	if len(ts) == 1 {
		return e.show(ts[0])
	}
	if len(ts) == 2 {
		if a, b := ts[0], ts[1]; a.Op == kernel.OpAnd && b.Op == kernel.OpAnd && len(a.Args) == 2 && len(b.Args) == 2 &&
			kernel.Not(a.Args[0]).Key() == b.Args[0].Key() && kernel.Not(a.Args[1]).Key() == b.Args[1].Key() {
			return "(" + e.side(a.Args[0]) + " == " + e.side(a.Args[1]) + ")"
		}
		if a := ts[0]; a.Op == kernel.OpNot && a.Args[0].Op != kernel.OpLe && (a.Args[0].Op != kernel.OpEq || a.Args[0].Args[0].Op == kernel.OpTag) {
			return "(" + e.show(a.Args[0]) + " implies " + e.show(ts[1]) + ")"
		}
	}
	parts := make([]string, len(ts))
	for i, t := range ts {
		parts[i] = e.show(t)
	}
	return "(" + strings.Join(parts, " or ") + ")"
}

// side writes a truth that is compared with another.
func (e *writer) side(t *kernel.Term) string {
	text := e.show(t)
	switch t.Op {
	case kernel.OpApp, kernel.OpVar, kernel.OpField, kernel.OpAt, kernel.OpForall, kernel.OpAnd, kernel.OpOr, kernel.OpIte:
		return text
	}
	return "(" + text + ")"
}

// alone writes a value that nothing stands beside.
func (e *writer) alone(t *kernel.Term) string {
	if e.names == nil {
		return e.show(t)
	}
	return bare(e.show(t))
}

// beside writes a value that is compared with another.
func (e *writer) beside(t *kernel.Term) string {
	if t.Op == kernel.OpAdd {
		return e.alone(t)
	}
	return e.show(t)
}

// bounds writes those of a part of a list, without the ones at its ends.
func (e *writer) bounds(t *kernel.Term) string {
	from, to := e.alone(t.Args[1]), e.alone(t.Args[2])
	if from == "0" {
		from = ""
	}
	if t.Args[2].Key() == kernel.Len(t.Args[0]).Key() {
		to = ""
	}
	return "[" + from + ":" + to + "]"
}
