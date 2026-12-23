package interp

import (
	"math"
	"math/rand"
	"strings"

	"github.com/saltbo/attest/pkg/core"
)

const randomTries = 1500

// Counterexample looks for an input on which f breaks the spec it implements.
// It tries small inputs first, so what it finds is easy to read.
func Counterexample(prog *core.Program, f *core.Fn) (found string, tried int) {
	s := f.Implements
	try := func(args []Value) bool {
		if ok, err := Admits(prog, s, args); err != nil || !ok {
			return false
		}
		tried++
		out, err := Run(prog, f, args)
		why := ""
		if err != nil {
			why = err.Error()
			if err == errBudget {
				why = "it does not finish within the step budget"
			}
		} else if why, err = Judge(prog, s, args, out); err != nil || why == "" {
			return false
		} else {
			why = "returns " + out.String() + ", but " + why
		}
		shown := make([]string, len(args))
		for i, a := range args {
			shown[i] = a.String()
		}
		found = f.Name + "(" + strings.Join(shown, ", ") + ") " + why
		return true
	}
	r := rand.New(rand.NewSource(1))
	for i := 0; i < randomTries; i++ {
		if try(sample(r, f, i)) {
			return found, tried
		}
	}
	return "", tried
}

var extremes = []int64{math.MinInt64, math.MinInt64 + 1, math.MaxInt64, math.MaxInt64 - 1}

func sample(r *rand.Rand, f *core.Fn, i int) []Value {
	size := i / (randomTries / 8)
	number := func() int64 {
		if i > randomTries/2 && r.Intn(8) == 0 {
			return extremes[r.Intn(len(extremes))]
		}
		return int64(r.Intn(2*size+3) - size - 1)
	}
	var out []Value
	for _, p := range f.Params {
		switch p.Type {
		case core.Int:
			out = append(out, IntValue(number()))
		case core.Bool:
			out = append(out, Value{Type: core.Bool, B: r.Intn(2) == 0})
		case core.List:
			ns := make([]int64, r.Intn(size+1))
			for k := range ns {
				ns[k] = number()
			}
			out = append(out, ListValue(ns...))
		}
	}
	return out
}
