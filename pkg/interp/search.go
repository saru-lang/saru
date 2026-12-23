package interp

import (
	"math"
	"math/rand"
	"strings"

	"github.com/saltbo/attest/pkg/core"
)

const (
	randomTries = 1500
	sizes       = 8
)

// Counterexample looks for an input on which f breaks the spec it implements.
// It tries small inputs first, so what it finds is easy to read.
func Counterexample(prog *core.Program, f *core.Fn) (found string, tried int) {
	s := f.Implements
	try := func(args []*Value) bool {
		if ok, err := Admits(prog, s, args); err != nil || !ok {
			return false
		}
		tried++
		why := ""
		out, err := &Value{}, error(nil)
		if !s.Law {
			out, err = Run(prog, f, args)
		}
		switch {
		case err == errBudget:
			why = "does not finish within the step budget"
		case err != nil:
			why = "fails: " + err.Error()
		default:
			if why, err = Judge(prog, s, args, out); err != nil || why == "" {
				return false
			}
			if !s.Law {
				why = "returns " + out.String() + ", but " + why
			}
		}
		shown := make([]string, len(args))
		for i, a := range args {
			shown[i] = a.String()
		}
		found = f.Name + "(" + strings.Join(shown, ", ") + ") " + why
		return true
	}
	g := newSampler(prog)
	for i := 0; i < randomTries; i++ {
		if try(g.Args(f, i*sizes/randomTries, i > randomTries/2)) {
			return found, tried
		}
	}
	return "", tried
}

// Sampler makes random inputs. Byte strings are pieced together from the
// literals of the program, because those are what its code looks for.
type Sampler struct {
	r     *rand.Rand
	prog  *core.Program
	words []string
	wild  bool
}

func newSampler(prog *core.Program) *Sampler { return NewSampler(prog, 1) }

func NewSampler(prog *core.Program, seed int64) *Sampler {
	g := &Sampler{r: rand.New(rand.NewSource(seed)), prog: prog, words: []string{"0", "1", "7", "42", "a", "b", " ", "\n"}}
	seen := map[string]bool{}
	add := func(w string) {
		if w != "" && !seen[w] {
			seen[w] = true
			g.words = append(g.words, w)
		}
	}
	var visit func(e *core.Expr)
	visit = func(e *core.Expr) {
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

func (g *Sampler) value(t *core.Type, size int) *Value {
	switch t.Kind {
	case core.Bool:
		return BoolValue(g.r.Intn(2) == 0)
	case core.U8:
		return IntValue(int64(g.r.Intn(256)))
	case core.I64, core.Int:
		if g.wild && g.r.Intn(8) == 0 {
			return IntValue(extremes[g.r.Intn(len(extremes))])
		}
		return IntValue(int64(g.r.Intn(2*size+3) - size - 1))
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
		for n := g.r.Intn(size + 1); n > 0; n-- {
			v.Parts = append(v.Parts, g.value(t.Elem, size/2))
		}
		return v
	}
	d := g.prog.Type(t.Name)
	variants := d.Machine
	if variants == nil {
		variants = d.Logic
	}
	k := g.r.Intn(len(variants))
	v := &Value{Kind: core.Named, Name: variants[k].Name, Variant: k}
	for _, f := range variants[k].Fields {
		v.Parts = append(v.Parts, g.value(f.Type, size/2))
	}
	return v
}
