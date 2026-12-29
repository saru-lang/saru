package interp

import (
	"errors"
	"math"
	"math/big"
	"math/rand"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

const (
	randomTries = 1500
	sizes       = 8
	// patience is how many steps all tries of a function may take. Some take long to
	// run, and nobody waits longer than a fraction of a second for them.
	patience = 3000000
	// Endless ends a complaint that may be wrong: the input may just need many steps.
	Endless = "does not finish within the step budget"
)

// Counterexample looks for an input on which f breaks its contract or fails.
// It tries small inputs first, so what it finds is easy to read.
func Counterexample(prog *core.Program, f *core.Fn) (found string, tried int) {
	return CounterexampleBeside(prog, f, nil)
}

// CounterexampleBeside leaves out the inputs that go wrong by what the spec lacks.
func CounterexampleBeside(prog *core.Program, f *core.Fn, lack *Lack) (found string, tried int) {
	if f.Proof && f.Implements == nil || f.Extern || f.Instance {
		return "", 0
	}
	for _, p := range f.Params {
		if p.Ghost {
			return "", 0
		}
	}
	g := NewSampler(prog, 1)
	if slices.ContainsFunc(f.Params, func(p core.Param) bool { return g.ends(p.Type) == endless }) {
		return "", 0
	}
	p := &purse{left: patience}
	for i := 0; i < randomTries && p.left > 0; i++ {
		wild := i > randomTries/2
		args := g.Args(f, i*sizes/randomTries, wild)
		admitted, why := trial(p, prog, f, args)
		if why == Endless && (wild || slices.ContainsFunc(args, large)) {
			why = "" // such an input may just need many steps
		}
		if admitted {
			tried++
		}
		if why != "" && (lack == nil || !lack.explains(p, args)) {
			shown := make([]string, len(args))
			for i, a := range args {
				shown[i] = seen(prog, homeOf(f), a, f.Params[i].Type).String()
			}
			return brief(core.PlainName(f.Name) + "(" + strings.Join(shown, ", ") + ") " + why), tried
		}
	}
	return "", tried
}

// brief leaves out the middle of what is too long to read.
func brief(s string) string {
	const start, end = 800, 200
	if len(s) <= start+end {
		return s
	}
	return strings.ToValidUTF8(s[:start]+" ... "+s[len(s)-end:], "")
}

func large(v *Value) bool {
	return v.Kind == core.Int && v.I.BitLen() > 10 || slices.ContainsFunc(v.Parts, large)
}

// Law makes a law something that can be tried like a function.
func Law(s *core.Spec) *core.Fn {
	return &core.Fn{Pos: s.Pos, Name: s.Name, Params: s.Params, Result: &core.Type{}, Implements: s, Proof: true, Instance: s.Instance}
}

// Shown makes what a function of a spec says beside its body something that can be tried.
func Shown(d *core.Def) *core.Fn {
	s := &core.Spec{Pos: d.Pos, Name: d.Name, Params: d.Params, Result: core.Param{Name: d.ResultName, Type: d.Result},
		Requires: d.Requires, Checks: d.Checks, Instance: d.Instance}
	return &core.Fn{Pos: d.Pos, Name: d.Name, Params: d.Params, Result: d.Result, Implements: s, Proof: true, Instance: d.Instance}
}

// trial runs f once and says what is wrong with the outcome. It says nothing
// when a contract cannot be judged by running it.
func trial(left *purse, prog *core.Program, f *core.Fn, args []*Value) (admitted bool, why string) {
	s := f.Implements
	for i, p := range f.Params {
		if !sound(left, prog, args[i], p.Type) {
			return false, ""
		}
	}
	meant := make([]*Value, len(args))
	for i, p := range f.Params {
		var err error
		if meant[i], err = modelled(left, prog, args[i], p.Type); err != nil {
			return false, ""
		}
	}
	if s != nil {
		if ok, err := admits(left, prog, s, meant); err != nil || !ok {
			return false, ""
		}
	} else if failed, err := holds(left, prog, f.Requires, bind(f.Params, args)); failed != nil || err != nil {
		return false, ""
	}
	if s != nil && s.Law {
		why, _ := judge(left, prog, s, meant, &Value{})
		return true, why
	}
	if d := prog.Def(f.Name); d != nil && f.Proof && f.Body == nil {
		out, err := computed(left, prog, d, meant)
		if err != nil {
			return true, ""
		}
		if why, err = judge(left, prog, s, meant, out); why != "" && err == nil {
			return true, "is " + seen(prog, homeOf(f), out, d.Result).String() + ", but " + why
		}
		return true, ""
	}
	out, final, err := run(left, prog, f, args)
	switch {
	case errors.As(err, new(unknown)):
		return true, ""
	case err == errBudget:
		return true, Endless
	case err != nil:
		return true, "fails: " + err.Error()
	}
	if why, err = outcome(left, prog, f, args, meant, final, out); err != nil {
		return true, ""
	}
	return true, why
}

// computed is what a function of a spec gives by its body.
func computed(p *purse, prog *core.Program, d *core.Def, args []*Value) (out *Value, err error) {
	defer guard(&err)
	m := p.machine(prog, 10*Budget)
	defer p.pay(m)
	return m.eval(d.Body, bind(d.Params, args)), nil
}

// outcome says what is wrong with what a call of f gave and left. It gives an error if that
// cannot be judged by running it.
func outcome(left *purse, prog *core.Program, f *core.Fn, args, meant, final []*Value, out *Value) (why string, err error) {
	s := f.Implements
	for i, p := range f.Params {
		if p.Mode == core.MutRef && !f.Private && !sound(left, prog, final[i], p.Type) {
			return "breaks what always holds of " + p.Name + ", which becomes " + seen(prog, homeOf(f), final[i], p.Type).String(), nil
		}
	}
	gives, as := out, f.Result
	for i, p := range f.Params {
		if p.Mode == core.MutRef && f.Result.Kind == core.Unit {
			gives, as = final[i], p.Type
		}
	}
	at := bind(f.Params, final)
	at["result"] = out
	if at[core.EffectsName] == nil {
		at[core.EffectsName] = &Value{Kind: core.List} // one that does more cannot be run here
	}
	for i, p := range f.Params {
		at["old "+p.Name] = args[i]
	}
	why, err = complaint(holds(left, prog, f.Ensures, at))
	if why == "" && s != nil {
		stands, unknown := modelled(left, prog, gives, as)
		if unknown != nil {
			return "", unknown
		}
		wrong, unknown := judge(left, prog, s, meant, stands)
		if wrong != "" {
			err = nil // what the function itself promises does not matter then
		}
		why, err = wrong, errors.Join(err, unknown)
	}
	if why == "" || err != nil {
		return "", err
	}
	return "returns " + seen(prog, homeOf(f), gives, as).String() + ", but " + why, nil
}

// Sampler makes random inputs. Byte strings are pieced together from the
// literals of the program, because those are what its code looks for, and
// numbers often are next to one that the program names.
type Sampler struct {
	r       *rand.Rand
	prog    *core.Program
	words   []string
	numbers []int64
	heights map[string]int
	wild    bool
	// beside has the numbers in what a value belongs to, which one of it may be next to.
	beside []int64
}

func NewSampler(prog *core.Program, seed int64) *Sampler {
	g := &Sampler{r: rand.New(rand.NewSource(seed)), prog: prog, heights: map[string]int{}, words: []string{"0", "1", "7", "42", "a", "b", " ", "\n"}}
	seen, met := map[string]bool{}, map[int64]bool{}
	add := func(w string) {
		if w != "" && !seen[w] {
			seen[w] = true
			g.words = append(g.words, w)
		}
	}
	number := func(e *core.Expr) {
		if e.Kind == core.Num && e.Num.IsInt64() && !met[e.Num.Int64()] && !core.Foreign(e.Pos.File) {
			met[e.Num.Int64()] = true
			g.numbers = append(g.numbers, e.Num.Int64())
		}
	}
	var visit func(e *core.Expr)
	visit = func(e *core.Expr) {
		if e == nil {
			return
		}
		number(e)
		if e.Kind == core.Text {
			add(e.Name)
		}
		if e.Kind == core.Num && e.Num.IsInt64() && e.Num.Int64() >= 32 && e.Num.Int64() < 127 {
			add(string(rune(e.Num.Int64())))
		}
		for _, a := range e.Args {
			visit(a)
		}
		for _, a := range e.Arms {
			visit(a.Result)
		}
	}
	for _, d := range prog.Defs {
		if d.Body == nil {
			continue
		}
		visit(d.Body)
	}
	for _, s := range prog.Specs {
		for _, e := range append(append([]*core.Expr{}, s.Requires...), s.Checks...) {
			visit(e)
		}
		if s.Returns != nil {
			visit(s.Returns)
		}
	}
	// What a text is made of the specs say, but a number may be an accident of
	// the code.
	var walk func(b []*core.Stmt)
	var numbers func(e *core.Expr)
	numbers = func(e *core.Expr) {
		if e == nil {
			return
		}
		number(e)
		for _, a := range e.Args {
			numbers(a)
		}
	}
	walk = func(b []*core.Stmt) {
		for _, s := range b {
			numbers(s.Expr)
			numbers(s.Place)
			walk(s.Then)
			walk(s.Else)
			for _, a := range s.Arms {
				walk(a.Body)
			}
		}
	}
	for _, f := range prog.Fns {
		if !f.Proof && !core.Foreign(f.Pos.File) {
			walk(f.Body)
		}
	}
	g.measure()
	return g
}

func (g *Sampler) Args(f *core.Fn, size int, wild bool) []*Value {
	g.wild = wild
	out := make([]*Value, len(f.Params))
	for i, p := range f.Params {
		out[i] = g.value(p.Type, size)
	}
	return out
}

var extremes = []int64{math.MinInt64, math.MinInt64 + 1, math.MaxInt64, math.MaxInt64 - 1}

var rare = []float64{math.NaN(), math.Inf(1), math.Inf(-1), math.Copysign(0, -1), math.MaxFloat64, 5e-324, 1e300, 0.1}

func (g *Sampler) value(t *core.Type, size int) *Value {
	switch t.Kind {
	case core.Bool:
		return BoolValue(g.r.Intn(2) == 0)
	case core.Float:
		if g.r.Intn(6) == 0 {
			return FloatValue(rare[g.r.Intn(len(rare))])
		}
		return FloatValue(float64(g.r.Intn(8*size+3)-4*size-1) / []float64{1, 2, 4, 10}[g.r.Intn(4)])
	case core.U8, core.U16, core.U32:
		return IntValue(g.r.Int63n(1 << t.Narrow()))
	case core.U64:
		n := number(new(big.Int).SetUint64(g.r.Uint64() >> g.r.Intn(64)))
		if g.r.Intn(8) == 0 {
			n.I.Sub(t.Most(), big.NewInt(int64(g.r.Intn(3))))
		}
		return n
	case core.I64, core.Int:
		if g.wild && g.r.Intn(8) == 0 {
			return IntValue(extremes[g.r.Intn(len(extremes))])
		}
		if n := len(g.numbers); n > 0 && g.r.Intn(8) == 0 {
			// Around the largest numbers this may wrap, which is just another one.
			return IntValue(g.numbers[g.r.Intn(n)] + int64(g.r.Intn(3)) - 1)
		}
		if g.wild && g.r.Intn(4) == 0 {
			return IntValue(g.r.Int63n(1<<(1+g.r.Intn(40))) - int64(g.r.Intn(3)))
		}
		return IntValue(int64(g.r.Intn(2*size+3) - size - 1))
	case core.Unit:
		return &Value{}
	case core.Coroutine, core.Lent:
		return g.value(t.Elem, size)
	case core.Sender, core.Receiver, core.Atomic:
		return IntValue(int64(g.r.Intn(2*size + 3)))
	case core.Slice, core.Vec, core.List:
		if t.Elem.Kind == core.U8 || t.Elem.Kind == core.Int && g.r.Intn(2) == 0 {
			var b strings.Builder
			for n := g.r.Intn(2*size + 1); n > 0; n-- {
				if g.wild && g.r.Intn(12) == 0 {
					b.WriteByte(byte(g.r.Intn(256)))
				} else {
					b.WriteString(g.words[g.r.Intn(len(g.words))])
				}
			}
			return TextValue(b.String())
		}
		v := &Value{Kind: core.List}
		if g.ends(t.Elem) == endless {
			return v
		}
		for n := g.r.Intn(size + 1); n > 0; n-- {
			v.Parts = append(v.Parts, g.value(t.Elem, size/2))
		}
		return v
	}
	d := g.prog.Type(t.Name)
	if d.Opaque && len(d.Machine) == 0 {
		return IntValue(int64(g.r.Intn(2*size + 3)))
	}
	all := variants(d)
	k := g.r.Intn(len(all))
	for g.height(all[k]) == endless { // one of the others is not
		k = g.r.Intn(len(all))
	}
	if size <= 0 {
		// Most cases of a type like that of an expression hold more of it, so
		// that a value made of any of them may never end.
		k = g.lowest(all)
	}
	v := &Value{Kind: core.Named, Name: all[k].Name, Variant: k}
	for _, f := range all[k].Fields {
		v.Parts = append(v.Parts, g.value(f.Type, size/2))
	}
	return v
}

// endless is the height of a value that never ends, or of one that is not known
// yet.
const endless = math.MaxInt

// measure finds for each type how many values stand within each other in its
// lowest one.
func (g *Sampler) measure() {
	for changed := true; changed; {
		changed = false
		for _, d := range g.prog.Types {
			for _, v := range variants(d) {
				h := g.height(v)
				if was, known := g.heights[d.Name]; h != endless && (!known || h+1 < was) {
					g.heights[d.Name], changed = h+1, true
				}
			}
		}
	}
}

func variants(d *core.TypeDecl) []core.Variant {
	if d.Machine != nil {
		return d.Machine
	}
	return d.Logic
}

func (g *Sampler) height(v core.Variant) int {
	h := 0
	for _, f := range v.Fields {
		h = max(h, g.ends(f.Type))
	}
	return h
}

// ends gives the height of the lowest value of a type. There may be none, as of
// functions that are all made from others: the first may be in another program.
func (g *Sampler) ends(t *core.Type) int {
	for t.Kind == core.Coroutine || t.Kind == core.Lent {
		t = t.Elem
	}
	if t.Kind != core.Named {
		return 0 // a list can be empty
	}
	if h, known := g.heights[t.Name]; known {
		return h
	}
	if d := g.prog.Type(t.Name); d.Opaque && len(d.Machine) == 0 {
		return 0
	}
	return endless
}

// lowest picks one of the variants with the lowest values.
func (g *Sampler) lowest(all []core.Variant) int {
	var best []int
	least := endless
	for k, v := range all {
		h := g.height(v)
		if h < least {
			best, least = nil, h
		}
		if h == least {
			best = append(best, k)
		}
	}
	return best[g.r.Intn(len(best))]
}
