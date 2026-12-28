package verify

import (
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// What an interface promises is said with functions of its own, of which nothing is known but
// its laws. A claim that such a function says something is shown by a law, which a proof has to
// call. The search for repairs finds the call from what the claim and the facts say, and needs
// them in words that the program has at that place.

// earlier is a call that changed a variable, with the values that all had ahead of it.
type earlier struct {
	before *earlier
	pos    core.Pos
	env    env
}

const (
	mostSaid  = 64 // facts
	mostCalls = 32
)

// promised gives the calls of functions of an interface that a claim makes, itself or as one of
// several that may hold.
func (g *gen) promised(t *kernel.Term) (out []*kernel.Term) {
	switch t.Op {
	case kernel.OpApp:
		if d := g.prog.Def(t.Name); d != nil && d.Body == nil && len(d.Params) > 0 && d.Params[0].Type.Kind == core.Named && g.prog.Type(d.Params[0].Type.Name).Opaque {
			return []*kernel.Term{t}
		}
	case kernel.OpAnd, kernel.OpOr:
		for _, a := range t.Args {
			out = append(out, g.promised(a)...)
		}
	}
	return out
}

// said gives what the claim and the facts say with an interface, and the calls on the way there.
func (o *Obligation) said() (out []core.Said, calls []core.Pos) {
	if o.now == nil || o.from == nil {
		return nil, nil
	}
	g := o.from.g
	e := &writer{Env: o.Env, names: map[string]string{}, used: map[string]bool{}, outsider: o.outsider(), words: o.words()}
	for c := o.calls; c != nil && len(calls) < mostCalls; c = c.before {
		calls = append(calls, c.pos)
	}
	say := func(t *kernel.Term) {
		d := g.prog.Def(t.Name)
		s := core.Said{At: d.Pos, Name: d.Name[strings.LastIndexByte(d.Name, '.')+1:]}
		for _, a := range t.Args {
			e.inside = false
			text := bare(e.write(a))
			if e.inside || strings.ContainsAny(text, "@#…'") {
				text = ""
			}
			s.Args = append(s.Args, text)
		}
		out = append(out, s)
	}
	goal := g.promised(o.Sequent.Goal)
	say(goal[0])
	for _, h := range slices.Backward(o.Sequent.Hyps) {
		for _, t := range g.promised(h) {
			if len(out) <= mostSaid {
				say(t)
			}
		}
	}
	return out, calls
}

var simple = regexp.MustCompile(`^[A-Za-z_]\w*$`)

// words says how the program can write the values that variables have or had.
func (o *Obligation) words() map[int]string {
	out := map[int]string{}
	var put func(t *kernel.Term, text string)
	put = func(t *kernel.Term, text string) {
		switch t.Op {
		case kernel.OpNum, kernel.OpEmpty, kernel.OpTrue, kernel.OpFalse:
			return
		case kernel.OpCon:
			if d := o.Env.Data[t.Sort]; d != nil && len(d.Variants) == 1 && t.Sort != core.StringName {
				for i, a := range t.Args {
					put(a, text+"."+d.Variants[0].Names[i])
				}
			}
		}
		out[t.Key()] = text
	}
	from := func(e env, text func(name string) string) {
		for _, name := range slices.Sorted(maps.Keys(e)) {
			if simple.MatchString(name) {
				put(e[name], text(name))
			}
		}
	}
	var calls []*earlier
	for c := o.calls; c != nil && len(calls) < mostCalls; c = c.before {
		calls = append(calls, c)
	}
	for i, c := range slices.Backward(calls) {
		from(c.env, func(name string) string { return fmt.Sprintf("{%s %d}", name, i) })
	}
	for _, p := range o.from.fn.Params {
		if v := o.now["old "+p.Name]; v != nil && p.Mode == core.MutRef {
			put(v, "old("+p.Name+")")
		}
	}
	from(o.now, func(name string) string { return name })
	// What a list got since then is the end of it.
	for _, name := range slices.Sorted(maps.Keys(o.now)) {
		if !simple.MatchString(name) {
			continue
		}
		for t, to := o.now[name], ""; t.Op == kernel.OpConcat; t = t.Args[0] {
			start := out[t.Args[0].Key()]
			if start == "" {
				break
			}
			if key := t.Args[1].Key(); out[key] == "" {
				out[key] = name + "[len(" + start + "):" + to + "]"
			}
			to = "len(" + start + ")"
		}
	}
	return out
}
