package interp

import (
	"fmt"
	"math/big"
	"path"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Lack says that a function of a spec asks too little of its inputs: for one that it allows,
// code that does what the spec says goes wrong.
type Lack struct {
	Spec *core.Spec
	// For is such an input, At the place in the spec where it goes wrong, and Why says how.
	For string
	At  core.Pos
	Why string
	// Lost says that no code at all can make up for it, and not only none that takes the
	// steps of the spec.
	Lost bool
	// Require is what would be enough, or "" if that is not known.
	Require string
	// Type is one of the package that has a number which this limits, so that an invariant of it
	// could say the same, or "".
	Type string
	// Of names the parameters that it goes wrong by.
	Of []string
	// Places has where it goes wrong in the spec, for any input, and Code where the
	// function does.
	Places, Code map[core.Pos]bool

	at *lacking
}

// placeOf finds where a run failed in what it says.
var placeOf = regexp.MustCompile(` at (\S+):(\d+):(\d+)$`)

const (
	// lackPatience is how many steps the search for one may take, which are paid only for a
	// function with a claim that failed.
	lackPatience = 6_000_000
	// lackBudget is how many of them one input may take, and againBudget how many if that was
	// not enough and it is tried again.
	lackBudget  = 8_000
	againBudget = 400
	// fewInputs is how many inputs are enough to try others that are nearly the same, and
	// manyInputs how many of these are kept.
	fewInputs  = 30
	manyInputs = 500
	// mostRequires is how many conditions a proposed require may have.
	mostRequires = 8
	// mostTried is how many inputs are looked at for the next one of these.
	mostTried = 10
)

// Lacking looks for what the spec of f lacks, or gives nil.
func Lacking(prog *core.Program, f *core.Fn) *Lack {
	s := f.Implements
	if s == nil && len(f.Ensures) > 0 && !slices.ContainsFunc(slices.Concat(f.Requires, f.Ensures), func(e *core.Expr) bool { return path.Base(e.Pos.File) != "spec.sa" }) {
		// A promise of what a function changes is a part of the function.
		s = &core.Spec{Pos: slices.Concat(f.Requires, f.Ensures)[0].Pos, Name: f.Name, Params: f.Params, Result: core.Param{Name: "result", Type: f.Result}, Requires: f.Requires, Checks: f.Ensures}
	}
	if s == nil || s.Law || f.Proof || f.Extern || f.Instance || len(s.Params) != len(f.Params) || len(s.Params) == 0 || slices.ContainsFunc(f.Params, func(p core.Param) bool { return p.Ghost }) {
		return nil
	}
	l := &lacking{prog: prog, f: f, s: s, home: path.Dir(s.Pos.File), sites: map[*core.Expr]site{}, answers: map[string]*Value{}, asWritten: s.Returns != nil && f.Pos.File == s.Pos.File, purse: &purse{left: lackPatience}, answer: f.Result}
	l.hidden = map[string]bool{s.Result.Name: true, core.EffectsName: true}
	for i, p := range f.Params {
		if p.Mode == core.MutRef {
			if l.hidden[s.Params[i].Name] = true; f.Result.Kind == core.Unit {
				l.changed, l.answer = s.Params[i].Name, p.Type
			}
		}
	}
	if s.Returns != nil {
		l.said = []said{{e: s.Returns, answers: true}}
	}
	for _, e := range s.Checks {
		l.judges(e, nil)
	}
	if len(l.said) == 0 {
		return nil
	}
	l.own = map[*core.Expr]bool{}
	top := &names{}
	for _, x := range l.said {
		way := make([]step, len(x.when))
		for i, w := range x.when {
			way[i] = step{when: w, in: top}
		}
		sites(prog, x.e, site{top, way}, l.sites)
		each(x.e, func(e *core.Expr) { l.own[e] = true })
	}
	if !slices.ContainsFunc(l.said, func(x said) bool { return x.goesWrong() }) {
		return nil
	}
	l.g = NewSampler(prog, 1)
	if slices.ContainsFunc(f.Params, func(p core.Param) bool { return l.g.ends(p.Type) == endless }) {
		return nil
	}
	l.gather()
	// What is asked at a place that goes wrong has more parts than one, and numbers in them.
	var asked []*core.Expr
	met := map[*core.Expr]bool{}
	for _, x := range l.inputs {
		for _, m := range x.goes {
			if !met[m.at] && m.unmet != nil {
				met[m.at] = true
				asked = append(asked, l.asks(m)...)
			}
		}
	}
	if !slices.ContainsFunc(l.inputs, func(x *input) bool { return len(l.wrong(x, x.goes)) > 0 }) {
		asked = append(asked, count(mostInt), count(leastInt)) // two of these are rarely met by chance
	}
	l.inputs = append(l.inputs, l.edges(asked)...)
	return l.lack()
}

type lacking struct {
	prog  *core.Program
	f     *core.Fn
	s     *core.Spec
	home  string
	said  []said
	own   map[*core.Expr]bool
	sites map[*core.Expr]site
	// hidden has the names of what is there only after a call.
	hidden map[string]bool
	// changed is the parameter that the function changes if it gives nothing else, and
	// answer the type of what it gives.
	changed string
	answer  *core.Type
	// asWritten says that code runs the spec itself, since nothing else implements it.
	asWritten bool
	g         *Sampler
	purse     *purse
	inputs    []*input
	answers   map[string]*Value
	budget    int  // of a run
	late      bool // whether a run took too long
}

// said is a part of a promise that speaks of the inputs alone, or gives the answer.
type said struct {
	when    []*core.Expr
	e       *core.Expr
	answers bool
}

// goesWrong says whether there is something in it that can.
func (x said) goesWrong() (is bool) {
	each(x.e, func(e *core.Expr) {
		switch e.Kind {
		case core.Add, core.Sub, core.Mul, core.Neg, core.Shl, core.Div, core.Mod, core.Index, core.Set, core.SliceOf, core.Call, core.Make, core.ListOf:
			is = true
		}
	})
	return is
}

func (l *lacking) after(e *core.Expr) (is bool) {
	for n := range l.hidden {
		is = is || e.Reads(n)
	}
	return is
}

// judges looks in a promise for what the answer is, and for what speaks of the inputs alone.
func (l *lacking) judges(e *core.Expr, when []*core.Expr) {
	switch {
	case !l.after(e):
		l.said = append(l.said, said{when: when, e: e})
	case e.Kind == core.And:
		l.judges(e.Args[0], when)
		l.judges(e.Args[1], when)
	case e.Kind == core.Or && !l.after(e.Args[0]):
		l.judges(e.Args[1], append(slices.Clip(when), not(e.Args[0])))
	case e.Kind == core.Eq:
		for i, a := range e.Args {
			if a.Kind == core.Var && (a.Name == l.s.Result.Name && l.changed == "" || a.Name == l.changed) && !l.after(e.Args[1-i]) {
				l.said = append(l.said, said{when: when, e: e.Args[1-i], answers: true})
				return
			}
		}
	}
}

// input is something that the function may be given, with what it is to promises.
type input struct {
	args, meant []*Value
	at          scope
	goes        []mishap // if nothing more is required
	code        string   // how the code fails for it
	unsure      bool     // whether it takes too long to tell
}

func (l *lacking) input(args []*Value) *input {
	x := &input{args: args, meant: make([]*Value, len(args))}
	for i, p := range l.f.Params {
		var err error
		if l.f.Implements == nil {
			x.meant[i] = args[i]
		} else if x.meant[i], err = modelled(l.purse, l.prog, args[i], p.Type); err != nil {
			return nil
		}
	}
	x.at = bind(l.s.Params, x.meant)
	for i, p := range l.s.Params {
		x.at["old "+p.Name] = x.meant[i]
	}
	return x
}

// unmet counts what keeps a value from being an input.
func (l *lacking) unmet(args []*Value) (n int) {
	for i, p := range l.f.Params {
		n += l.unsound(args[i], p.Type)
	}
	if n > 0 {
		return n + len(l.s.Requires)
	}
	x := l.input(args)
	if x == nil {
		return 100
	}
	for _, e := range l.s.Requires {
		n += l.falsehoods(e, x.at, 0)
	}
	return n
}

func (l *lacking) unsound(v *Value, t *core.Type) (n int) {
	switch {
	case t.Kind == core.Coroutine || t.Kind == core.Lent:
		return l.unsound(v, t.Elem)
	case t.IsSeq():
		for _, p := range v.Parts {
			n += l.unsound(p, t.Elem)
		}
	case t.Kind == core.Named && l.prog.Type(t.Name).Machine != nil:
		d := l.prog.Type(t.Name)
		for i, f := range d.Machine[v.Variant].Fields {
			n += l.unsound(v.Parts[i], f.Type)
		}
		for _, x := range d.Always {
			n += l.falsehoods(x, scope{"self": v}, 0)
		}
	}
	return n
}

// falsehoods counts the parts of a claim that are false, also those of a function that says
// whether something is so.
func (l *lacking) falsehoods(e *core.Expr, at scope, deep int) int {
	if e.Kind == core.And {
		return l.falsehoods(e.Args[0], at, deep) + l.falsehoods(e.Args[1], at, deep)
	}
	if e.Kind == core.Call && deep < deepest {
		if d := l.prog.Def(e.Name); tellsWhether(d) {
			in := scope{}
			for i, p := range d.Params {
				if in[p.Name] = l.value(e.Args[i], at); in[p.Name] == nil {
					return 1
				}
			}
			return l.falsehoods(d.Body, in, deep+1)
		}
	}
	if v := l.value(e, at); v == nil || !v.B {
		return 1
	}
	return 0
}

// value computes something, or gives nil if that goes wrong.
func (l *lacking) value(e *core.Expr, at scope) (out *Value) {
	var err error
	defer func() {
		if err != nil {
			out = nil
		}
	}()
	defer guard(&err)
	m := l.purse.machine(l.prog, lackBudget)
	defer l.purse.pay(m)
	return m.eval(e, at)
}

func (l *lacking) holds(e *core.Expr, at scope) bool {
	v := l.value(e, at)
	return v != nil && v.B
}

// gather finds inputs. Few that are made by chance meet a require with many parts, so what is
// wrong with one is repaired bit by bit, and then what is nearly the same as it is tried.
func (l *lacking) gather() {
	seen := map[string]bool{}
	add := func(args []*Value) bool {
		if l.unmet(args) > 0 {
			return false
		}
		x := l.input(args)
		if x == nil || seen[l.shown(x)] {
			return true
		}
		seen[l.shown(x)] = true
		l.look(x)
		l.inputs = append(l.inputs, x)
		return true
	}
	enough := func(share int) bool { return l.purse.left < lackPatience/8*share }
	for i := 0; i < 400 && len(l.inputs) < manyInputs/2 && !enough(6); i++ {
		add(l.g.Args(l.f, i*sizes/400, i%4 == 3))
	}
	for i := 0; i < 60 && len(l.inputs) < fewInputs && !enough(4); i++ {
		args := l.g.Args(l.f, 1+i%sizes, false)
		n := l.unmet(args)
		for range 300 {
			if n == 0 || enough(4) {
				break
			}
			next := l.near(args)
			if m := l.unmet(next); m <= n {
				args, n = next, m
			}
		}
		add(args)
	}
	for i := 0; i < 4*manyInputs && len(l.inputs) > 0 && len(l.inputs) < manyInputs && !enough(2); i++ {
		l.g.wild = i%2 == 0
		args := l.near(l.inputs[l.g.r.Intn(len(l.inputs))].args)
		if i%3 == 0 {
			args = l.near(args)
		}
		add(args)
	}
}

// near changes one part of some values.
func (l *lacking) near(args []*Value) []*Value {
	out := slices.Clone(args)
	l.g.beside = l.g.beside[:0]
	var in func(v *Value)
	in = func(v *Value) {
		if v.Kind == core.Int && v.I.IsInt64() && len(l.g.beside) < 20 {
			l.g.beside = append(l.g.beside, v.I.Int64())
		}
		for _, p := range v.Parts {
			in(p)
		}
	}
	for _, a := range args {
		in(a)
	}
	i := l.g.r.Intn(len(args))
	out[i] = l.g.near(args[i], l.f.Params[i].Type)
	return out
}

func (g *Sampler) near(v *Value, t *core.Type) *Value {
	for t.Kind == core.Coroutine || t.Kind == core.Lent {
		t = t.Elem
	}
	if n := len(v.Parts); n > 0 && g.r.Intn(6) > 0 {
		i := g.r.Intn(n)
		var of *core.Type
		if t.IsSeq() {
			of = t.Elem
		} else if d := g.prog.Type(t.Name); d != nil {
			of = variants(d)[v.Variant].Fields[i].Type
		}
		if of != nil {
			out := *v
			out.Parts = slices.Clone(v.Parts)
			out.Parts[i] = g.near(v.Parts[i], of)
			return &out
		}
	}
	if n := len(g.beside); n > 0 && (t.Kind == core.I64 || t.Kind == core.Int) && g.r.Intn(4) == 0 {
		return IntValue(g.beside[g.r.Intn(n)] + int64(g.r.Intn(3)) - 1)
	}
	return g.value(t, 1+g.r.Intn(sizes))
}

func (l *lacking) shown(x *input) string {
	parts := make([]string, len(x.args))
	for i, a := range x.args {
		parts[i] = l.s.Params[i].Name + " = " + seen(l.prog, l.home, a, l.f.Params[i].Type).String()
	}
	return strings.Join(parts, ", ")
}

// look takes note of what goes wrong for an input. Code that does something else than the spec
// may be right where the steps of the spec go wrong, so what it does counts then.
func (l *lacking) look(x *input) {
	x.goes = l.run(x, nil)
	x.unsure = l.late && len(x.goes) == 0
	if l.asWritten || len(x.goes) == 0 {
		return
	}
	l.purse.asks = true
	defer func() { l.purse.asks = false }()
	if _, why := trial(l.purse, l.prog, l.f, x.args); strings.HasPrefix(why, "fails: ") {
		x.code = why
	}
}

// wrong gives what counts of what goes wrong.
func (l *lacking) wrong(x *input, goes []mishap) []mishap {
	if l.asWritten || x.code != "" {
		return goes
	}
	return slices.DeleteFunc(slices.Clone(goes), func(m mishap) bool { return !m.lost })
}

// run computes what the spec says of an input as code would, if the spec requires more.
func (l *lacking) run(x *input, more []*core.Expr) (goes []mishap) {
	l.late, l.budget = false, lackBudget
	if x.unsure {
		l.budget = againBudget
	}
	for _, part := range l.said {
		if slices.ContainsFunc(part.when, func(w *core.Expr) bool { return !l.holds(w, x.at) }) {
			continue
		}
		s := &strict{prog: l.prog, own: l.own, at: l.sites, spec: l.s, more: more, any: l.any}
		out := l.follow(part.e, x.at, s)
		if part.answers && out != nil && !l.fits(out, l.answer) {
			if len(s.met) == 0 {
				s.met = []mishap{{at: part.e, why: "its answer is " + brief(out.String()) + ", which code cannot give", whole: true}}
			}
			for i := range s.met {
				s.met[i].lost = true
			}
		}
		for _, m := range s.met {
			if part.answers || m.lost { // nobody computes what is only judged
				goes = append(goes, m)
			}
		}
	}
	return goes
}

// any gives what a function that is a parameter may answer to all that it is given.
func (l *lacking) any(d *core.Def) *Value {
	if l.answers[d.Name] == nil {
		if l.g.ends(d.Result) == endless {
			return nil
		}
		l.answers[d.Name] = l.g.value(d.Result, 0)
	}
	return l.answers[d.Name]
}

func (l *lacking) follow(e *core.Expr, at scope, s *strict) (out *Value) {
	m := l.purse.machine(l.prog, l.budget)
	m.own, m.strict = l.own, s
	defer l.purse.pay(m)
	defer func() {
		switch r := recover().(type) {
		case nil, unknown:
		case fault:
			switch {
			case r.read != nil && l.own[r.read]:
				s.met = append(s.met, mishap{at: r.read, why: fmt.Sprintf("reads place %s of a list of length %d", r.index, r.length), lost: true})
			case r.read != nil && r.under != nil && !slices.ContainsFunc(s.met, func(m mishap) bool { return m.at == r.under }):
				s.met = append(s.met, mishap{at: r.under, why: fmt.Sprintf("reads place %s of a list of length %d", r.index, r.length), within: r.read.Pos, lost: true})
			}
		case error:
			if r != errBudget {
				panic(r)
			}
			l.late = true
		default:
			panic(r)
		}
	}()
	return m.eval(e, at)
}

// fits says whether code can have a value.
func (l *lacking) fits(v *Value, t *core.Type) bool {
	for t.Kind == core.Coroutine || t.Kind == core.Lent {
		t = t.Elem
	}
	switch {
	case l.prog.Meaning(t) != nil:
		return true // it is stored in some other way
	case v.Kind == core.Int && t.Kind != core.Int && t.IsInt():
		return t.Has(v.I)
	case t.IsSeq():
		return !slices.ContainsFunc(v.Parts, func(p *Value) bool { return !l.fits(p, t.Elem) })
	case t.Kind == core.Named && v.Kind == core.Named:
		d := l.prog.Type(t.Name)
		if d.Machine == nil || v.Variant >= len(d.Machine) || len(d.Machine[v.Variant].Fields) != len(v.Parts) {
			return true
		}
		for i, f := range d.Machine[v.Variant].Fields {
			if !l.fits(v.Parts[i], f.Type) {
				return false
			}
		}
	}
	return true
}

// lack puts together what was found.
func (l *lacking) lack() *Lack {
	var first *input
	out := &Lack{Spec: l.s, Places: map[core.Pos]bool{}, Code: map[core.Pos]bool{}, at: l}
	for _, x := range l.inputs {
		goes := l.wrong(x, x.goes)
		if len(goes) == 0 {
			continue
		}
		for _, m := range goes {
			out.Places[m.at.Pos] = true
		}
		if m := placeOf.FindStringSubmatch(x.code); m != nil {
			line, _ := strconv.Atoi(m[2])
			col, _ := strconv.Atoi(m[3])
			out.Code[core.Pos{File: m[1], Line: line, Col: col}] = true
		}
		// One that goes wrong here tells more than one that does so in a call of itself.
		if first == nil || l.itself(goes) == l.itself(l.wrong(first, first.goes)) && len(l.shown(x)) < len(l.shown(first)) || !l.itself(goes) && l.itself(l.wrong(first, first.goes)) {
			first = x
		}
	}
	if first == nil {
		return nil
	}
	goes := l.wrong(first, first.goes)
	m := goes[0]
	if i := slices.IndexFunc(goes, func(m mishap) bool { return m.lost }); i >= 0 {
		m = goes[i]
	}
	out.For, out.At, out.Lost, out.Why = brief(l.shown(first)), m.at.Pos, m.lost, l.why(m)
	if m.within.File != "" {
		out.At = m.within
	}
	about := map[string]bool{} // what the conditions speak of, if what a call gives is among it
	mention := func(e *core.Expr) {
		each(e, func(e *core.Expr) { about[e.Name] = about[e.Name] || e.Kind == core.Field || e.Kind == core.Var })
	}
	ways := 1 // more only where a number is too large
	if slices.ContainsFunc(l.inputs, func(x *input) bool { return slices.ContainsFunc(l.wrong(x, x.goes), ofSize) }) {
		ways = 4
	}
	for _, exact := range []bool{true, false} {
		for way := 0; way < ways && out.Require == "" && (!exact || l.purse.left > lackPatience/3); way++ {
			if conds := l.solve(exact, way); conds != nil {
				out.Require, out.Type = l.line(conds), l.holder(conds)
				for _, c := range conds {
					if calls(c) {
						mention(c)
					}
				}
			}
		}
	}
	if out.Require == "" {
		mention(m.at)
	}
	if len(about) > 0 { // what a parameter has to be reads better than what a call gives
		if conds := l.edge(about, out.Require == ""); conds != nil {
			out.Require, out.Type = l.line(conds), l.holder(conds)
		}
	}
	if out.Require == "" {
		out.Of = l.reads(m)
	}
	return out
}

// itself says that it goes wrong only in a call of the function by itself.
func (l *lacking) itself(goes []mishap) bool {
	return !slices.ContainsFunc(goes, func(m mishap) bool { return m.at.Kind != core.Call || m.at.Name != l.s.Name })
}

// why says what goes wrong in words.
func (l *lacking) why(m mishap) string {
	if m.whole {
		return m.why
	}
	says := inWords(m.at, l.home)
	if m.at.Kind == core.Make && says == "" {
		says = "a value of " + core.PlainName(m.at.Type.Name)
	}
	if says == "" || len(says) > 120 {
		says = "what stands there"
	}
	if m.unmet == nil {
		return says + " " + m.why
	}
	rule := inWords(m.unmet, path.Dir(m.unmet.Pos.File))
	if rule == "" {
		rule = "what stands at " + m.unmet.Pos.String()
	}
	if m.at.Kind == core.Make {
		return fmt.Sprintf("%s breaks the invariant %s of %s", says, rule, core.PlainName(m.at.Type.Name))
	}
	return fmt.Sprintf("%s does not meet %s, which %s requires", says, rule, core.PlainName(m.at.Name[strings.LastIndex(m.at.Name, "/")+1:]))
}

// reads names the parameters that a place speaks of.
func (l *lacking) reads(m mishap) (out []string) {
	e := written(m.at, l.sites[m.at].names)
	if e == nil {
		return nil
	}
	for _, p := range l.s.Params {
		if e.Reads(p.Name) {
			out = append(out, p.Name)
		}
	}
	return out
}

// asks gives all that has to be true of what is called or made at a place.
func (l *lacking) asks(m mishap) []*core.Expr {
	if m.at.Kind == core.Make {
		return l.prog.Type(m.at.Type.Name).Always
	}
	return (&strict{prog: l.prog, spec: l.s}).required(l.prog.Def(m.at.Name))
}

// line writes conditions as what stands behind require, or gives "" if that would be long.
func (l *lacking) line(conds []*core.Expr) string {
	const longLine = 160
	conds, parts := together(conds, l.prog, l.home), []string{}
	for _, c := range conds {
		says := inWords(c, l.home)
		if says == "" {
			return ""
		}
		if len(conds) > 1 && (c.Kind == core.Or || c.Kind == core.Cond) {
			says = "(" + says + ")"
		}
		parts = append(parts, says)
	}
	if out := strings.Join(parts, " and "); len(out) <= longLine {
		return out
	}
	return ""
}

func calls(e *core.Expr) (is bool) {
	each(e, func(e *core.Expr) { is = is || e.Kind == core.Call || e.Kind == core.Hash })
	return is
}

// holder names a type of the package of which some conditions limit a field.
func (l *lacking) holder(conds []*core.Expr) (name string) {
	for _, c := range conds {
		if ordered(c) {
			each(c, func(e *core.Expr) {
				if e.Kind != core.Field || name != "" {
					return
				}
				if d := l.prog.Type(e.Args[0].Type.Name); d != nil && d.Struct && !core.Foreign(d.Pos.File) {
					name = core.PlainName(d.Name[strings.LastIndex(d.Name, ".")+1:])
				}
			})
		}
	}
	return name
}

// solve finds conditions with which nothing goes wrong for any input that was tried. exact
// refuses none for which all is well, but for limits of numbers, and way picks one of several
// ways to limit these.
func (l *lacking) solve(exact bool, way int) (conds []*core.Expr) {
	more := l.inputs
	for len(conds) < mostRequires && l.purse.left > 0 {
		// One that goes wrong here and not only in a call of itself comes first, and one for which
		// nothing is known to help waits for what helps others.
		var found []*core.Expr
		left, late := false, []*input{}
		try := func(x *input, goes []mishap) bool {
			found = l.against(goes, x, exact, way, conds)
			return found != nil
		}
		tried := 0
		for _, x := range more {
			if slices.ContainsFunc(conds, func(c *core.Expr) bool { return !l.holds(c, x.at) }) {
				continue
			}
			met := l.wrong(x, l.run(x, conds))
			if len(met) == 0 {
				continue
			}
			if left = true; l.itself(met) {
				late = append(late, x)
			} else if tried++; try(x, met) || tried == mostTried {
				break
			}
		}
		for i := 0; found == nil && i < min(mostTried, len(late)); i++ {
			if met := l.wrong(late[i], l.run(late[i], conds)); try(late[i], met) {
				break
			}
		}
		if !left {
			return conds
		}
		if found == nil {
			return nil
		}
		if len(conds) == 0 || !slices.ContainsFunc(conds, func(c *core.Expr) bool { return c == found[0] }) {
			conds = append(conds, found...)
			more = append(slices.Clip(more), l.edges(found)...)
		}
	}
	return nil
}

// leaf is a number in what a function is given, with the way to it and how the spec calls it, or
// nil if only some values of a type have it.
type leaf struct {
	path []int
	e    *core.Expr
}

// leaves finds the numbers in the parameters themselves and in the fields of records.
func (l *lacking) leaves(args []*Value) (out []leaf) {
	const most = 8
	var find func(v *Value, t *core.Type, path []int, e *core.Expr)
	find = func(v *Value, t *core.Type, path []int, e *core.Expr) {
		if t.Kind == core.I64 {
			out = append(out, leaf{slices.Clone(path), e})
		}
		d := l.prog.Type(t.Name)
		if t.Kind != core.Named || d == nil || v.Kind != core.Named {
			return
		}
		for i, f := range variants(d)[v.Variant].Fields {
			var of *core.Expr
			if e != nil && d.Struct && l.prog.Meaning(t) == nil {
				of = &core.Expr{Kind: core.Field, Pos: e.Pos, Name: f.Name, Index: i, Type: f.Type.Logic(), Args: []*core.Expr{e}}
			}
			find(v.Parts[i], f.Type, append(path, i), of)
		}
	}
	for i, p := range l.s.Params {
		find(args[i], l.f.Params[i].Type, []int{i}, &core.Expr{Kind: core.Var, Pos: l.s.Pos, Name: p.Name, Type: p.Type})
	}
	// One that is a parameter itself matters more than what is deep within others.
	slices.SortStableFunc(out, func(a, b leaf) int { return len(a.path) - len(b.path) })
	return out[:min(most, len(out))]
}

func (x leaf) of(args []*Value) *big.Int {
	v := args[x.path[0]]
	for _, i := range x.path[1:] {
		v = v.Parts[i]
	}
	return v.I
}

// edge finds limits of one number such that nothing goes wrong within them, as for a function
// that grows too fast. It looks first at those with a name in about, or only at these without
// others, and then at the number that leaves the most for which all is well.
func (l *lacking) edge(about map[string]bool, others bool) []*core.Expr {
	const fewest = 3 // inputs that have to be left
	type between struct {
		of        leaf
		low, high *input // which go wrong, or nil
		fine      []*big.Int
	}
	var ways []between
	for _, x := range l.leaves(l.inputs[0].args) {
		var bad []*input
		var fine []*big.Int
		for _, in := range l.inputs {
			if len(l.wrong(in, in.goes)) > 0 {
				bad = append(bad, in)
			} else if !in.unsure {
				fine = append(fine, x.of(in.args))
			}
		}
		slices.SortStableFunc(bad, func(a, b *input) int { return x.of(a.args).Cmp(x.of(b.args)) })
		slices.SortFunc(fine, (*big.Int).Cmp)
		most := between{of: x}
		for i := 0; i <= len(bad); i++ {
			now := between{of: x}
			if i > 0 {
				now.low = bad[i-1]
			}
			if i < len(bad) {
				now.high = bad[i]
			}
			now.fine = slices.DeleteFunc(slices.Clone(fine), func(n *big.Int) bool {
				return now.low != nil && n.Cmp(x.of(now.low.args)) <= 0 || now.high != nil && n.Cmp(x.of(now.high.args)) >= 0
			})
			if len(now.fine) > len(most.fine) {
				most = now
			}
		}
		if n := len(most.fine); x.e != nil && (others || about[x.e.Name]) && n >= fewest && most.fine[0].Cmp(most.fine[n-1]) != 0 {
			ways = append(ways, most)
		}
	}
	slices.SortStableFunc(ways, func(a, b between) int {
		if about[a.of.e.Name] != about[b.of.e.Name] {
			return map[bool]int{true: -1, false: 1}[about[a.of.e.Name]]
		}
		return len(b.fine) - len(a.fine)
	})
	for _, way := range ways {
		var conds []*core.Expr
		found := true
		for _, bad := range []*input{way.low, way.high} {
			if bad != nil {
				n := l.last(way.of, bad, way.fine)
				if found = found && n != nil; found {
					conds = append(conds, limit(way.of.e, n, bad == way.high))
				}
			}
		}
		if found && !slices.ContainsFunc(slices.Concat(l.inputs, l.edges(conds)), func(in *input) bool {
			return !slices.ContainsFunc(conds, func(c *core.Expr) bool { return !l.holds(c, in.at) }) && len(l.wrong(in, l.run(in, conds))) > 0
		}) {
			return conds
		}
	}
	return nil
}

// last finds the number nearest to that of an input that goes wrong for which it does not. It
// begins with one of fine, for which others do not, or gives nil if none is right there.
func (l *lacking) last(x leaf, at *input, fine []*big.Int) *big.Int {
	const tries = 8
	isFine := func(n *big.Int) bool {
		in := l.input(replaced(at.args, x.path, number(n)))
		if in == nil || l.unmet(in.args) > 0 {
			return false
		}
		l.look(in)
		return !in.unsure && len(l.wrong(in, in.goes)) == 0
	}
	bad := x.of(at.args)
	for i := range tries {
		good := fine[(len(fine)/2+i*len(fine)/tries)%len(fine)]
		if !isFine(good) {
			continue
		}
		for l.purse.left > 0 && new(big.Int).Sub(bad, good).CmpAbs(one) > 0 {
			mid := new(big.Int).Add(good, bad)
			if mid.Rsh(mid, 1); isFine(mid) {
				good = mid
			} else {
				bad = mid
			}
		}
		return good
	}
	return nil
}

// edges gives inputs with numbers next to those in some conditions, one or two in each.
func (l *lacking) edges(conds []*core.Expr) (out []*input) {
	const (
		mostNumbers = 6 // of the conditions
		mostFine    = 60
		from        = 3 // inputs
	)
	var next []*Value
	for _, c := range conds {
		each(c, func(e *core.Expr) {
			if e.Kind == core.Num && len(next) < 3*mostNumbers && !slices.ContainsFunc(next, func(v *Value) bool { return v.I.Cmp(e.Num) == 0 }) {
				for _, n := range []*big.Int{e.Num, new(big.Int).Add(e.Num, one), new(big.Int).Sub(e.Num, one)} {
					if n.IsInt64() {
						next = append(next, number(n))
					}
				}
			}
		})
	}
	if len(next) == 0 || len(l.inputs) == 0 {
		return nil
	}
	fine := 0
	try := func(args []*Value) {
		if l.unmet(args) > 0 {
			return
		}
		x := l.input(args)
		if x == nil {
			return
		}
		if l.look(x); len(l.wrong(x, x.goes)) == 0 {
			if fine++; fine > mostFine {
				return
			}
		}
		out = append(out, x)
	}
	floor := l.purse.left / 2
	for k := range min(from, len(l.inputs)) {
		args := l.inputs[k*len(l.inputs)/from].args
		leaves := l.leaves(args)
		for i, a := range leaves {
			for _, m := range next {
				one := replaced(args, a.path, m)
				try(one)
				for _, b := range leaves[i+1:] {
					for _, n := range next {
						if l.purse.left < floor {
							return out
						}
						try(replaced(one, b.path, n))
					}
				}
			}
		}
	}
	return out
}

// replaced gives values with another one at the end of a path into them.
func replaced(args []*Value, path []int, v *Value) []*Value {
	out := slices.Clone(args)
	if len(path) == 1 {
		out[path[0]] = v
		return out
	}
	of := *args[path[0]]
	of.Parts = replaced(of.Parts, path[1:], v)
	out[path[0]] = &of
	return out
}

// against gives conditions that refuse an input for which something goes wrong.
func (l *lacking) against(goes []mishap, bad *input, exact bool, way int, conds []*core.Expr) []*core.Expr {
	refuses := func(c *core.Expr) bool {
		v := l.value(c, bad.at)
		return v != nil && !v.B
	}
	// spares says that a condition refuses nothing for which all is well.
	spares := func(c *core.Expr) bool {
		return !slices.ContainsFunc(l.inputs, func(x *input) bool {
			return !x.unsure && len(l.wrong(x, x.goes)) == 0 && !l.holds(c, x.at)
		})
	}
	for _, m := range goes {
		at := l.sites[m.at]
		if ofSize(m) {
			if ways := l.limited(m, at, conds); len(ways) > 0 {
				if found := ways[min(way, len(ways)-1)]; slices.ContainsFunc(found, refuses) {
					return found
				}
			}
			continue
		}
		for _, c := range l.needs(m, at) {
			whole := l.wrap(c, at, nil)
			if whole == nil || !refuses(whole) {
				continue
			}
			if !exact || spares(whole) {
				return []*core.Expr{whole}
			}
			if c.Kind == core.Lt { // what is just outside may be dealt with apart
				if wide := l.wrap(truth(core.Le, c.Args...), at, nil); refuses(wide) && spares(wide) {
					return []*core.Expr{wide}
				}
			}
			var whens []step
			for _, s := range at.way {
				if s.when != nil {
					whens = append(whens, s)
				}
			}
			for _, s := range slices.Backward(whens) {
				if x := l.wrap(c, at, []step{s}); x != nil && refuses(x) && spares(x) {
					return []*core.Expr{x}
				}
			}
			if x := l.wrap(c, at, whens); len(whens) > 1 && x != nil && refuses(x) && spares(x) {
				return []*core.Expr{x}
			}
		}
	}
	return nil
}

// ofSize says that what goes wrong is how large a number gets.
func ofSize(m mishap) bool {
	if m.byte {
		return false
	}
	switch m.at.Kind {
	case core.Add, core.Sub, core.Mul, core.Neg:
		return true
	}
	return false
}

// limited gives the ways to limit the numbers that make another one too large.
func (l *lacking) limited(m mishap, at site, conds []*core.Expr) (ways [][]*core.Expr) {
	e := written(m.at, at.names)
	if e == nil {
		return nil
	}
	of := &limits{home: l.home, prog: l.prog, known: map[string]extent{}, atoms: map[string]*core.Expr{}, under: map[string][]offset{}}
	for _, r := range slices.Concat(l.s.Requires, conds) {
		of.learn(r)
	}
	for _, s := range at.way {
		if s.when != nil {
			if w := written(s.when, s.in); w != nil {
				of.learn(w)
			}
		}
	}
	for _, way := range of.fitting(e, func(e *core.Expr) bool {
		return !calls(e)
	}) {
		var out []*core.Expr
		for _, c := range way {
			if c = l.wrap(c, at, nil); c == nil {
				break
			}
			out = append(out, c)
		}
		if len(out) == len(way) {
			ways = append(ways, out)
		}
	}
	return ways
}

// needs gives what has to be true at a place so that this does not go wrong, part by part and
// in terms of the parameters.
func (l *lacking) needs(m mishap, at site) (out []*core.Expr) {
	e := m.at
	add := func(cs ...*core.Expr) {
		for _, c := range cs {
			if x := written(c, at.names); x != nil {
				out = append(out, x)
			}
		}
	}
	length := func(e *core.Expr) *core.Expr {
		return &core.Expr{Kind: core.Len, Pos: e.Pos, Type: &core.Type{Kind: core.Int}, Args: []*core.Expr{e}}
	}
	if m.byte {
		add(truth(core.Le, count(zero), e), truth(core.Le, e, count(mostByte)))
		return out
	}
	switch e.Kind {
	case core.Index, core.Set:
		add(truth(core.Le, count(zero), e.Args[1]), truth(core.Lt, e.Args[1], length(e.Args[0])))
	case core.SliceOf:
		add(truth(core.Le, count(zero), e.Args[1]), truth(core.Le, e.Args[1], e.Args[2]), truth(core.Le, e.Args[2], length(e.Args[0])))
	case core.Div, core.Mod:
		add(truth(core.Lt, count(zero), e.Args[1]))
	case core.Call, core.Make:
		if m.unmet == nil {
			return nil
		}
		if x := written(m.unmet, m.in); x != nil {
			out = append(out, x)
		}
	}
	return out
}

// wrap says a condition of a place for the parameters: for all that a name there stands for,
// and only where some conditions on the way hold. It gives nil if there are no words for it.
func (l *lacking) wrap(c *core.Expr, at site, when []step) *core.Expr {
	for _, s := range slices.Backward(at.way) {
		if s.each == nil {
			x := written(s.when, s.in)
			if slices.ContainsFunc(when, func(w step) bool { return w.when == s.when }) || x != nil && l.opens(x, c) {
				if x == nil {
					return nil
				}
				c = truth(core.Or, not(x), c)
			}
			continue
		}
		if !c.Reads(s.each.Name) {
			continue
		}
		all := &core.Expr{Kind: core.All, Pos: c.Pos, Type: &core.Type{Kind: core.Bool}, Name: s.each.Name}
		for _, a := range s.each.Args[:len(s.each.Args)-1] {
			x := written(a, s.in)
			if x == nil {
				return nil
			}
			all.Args = append(all.Args, x)
		}
		all.Args = append(all.Args, c)
		c = all
	}
	if inWords(c, l.home) == "" {
		return nil
	}
	return c
}

// opens says that a condition tells which case a value is that another one reads a field of.
func (l *lacking) opens(when, c *core.Expr) (is bool) {
	if when.Kind != core.Is {
		return false
	}
	of := inWords(when.Args[0], l.home)
	each(c, func(e *core.Expr) {
		is = is || e.Kind == core.Field && e.Variant == when.Variant && inWords(e.Args[0], l.home) == of
	})
	return is
}

// explains says whether what goes wrong for some values of f is by what its spec lacks.
func (k *Lack) explains(left *purse, args []*Value) bool {
	x := k.at.input(args)
	if x == nil {
		return false
	}
	defer func(was *purse) { k.at.purse = was }(k.at.purse)
	k.at.purse = left
	k.at.look(x)
	return len(k.at.wrong(x, x.goes)) > 0
}
