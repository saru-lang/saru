package toolchain

import (
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/verify"
)

// Unsaid is a function of which spec.sa leaves something open that whoever
// calls it can see. The proof of what it does promise shows nothing of that, so
// only a test can.
type Unsaid struct {
	Pos      core.Pos `json:"pos"`
	Function string   `json:"function"`
	// About names what no promise speaks of: "result", a parameter that the
	// function changes, or "effects", which is what it does outside of the program.
	About []string `json:"about"`
}

// unsaid lists such functions of the package at hand. That a promise speaks of
// something does not make it enough.
func unsaid(prog *core.Program) (out []Unsaid) {
	seen := map[core.Pos]bool{}
	for _, f := range prog.Fns {
		if f.Extern || f.Proof || !verify.Promised(f) || core.Foreign(f.Pos.File) || seen[f.Pos] {
			continue
		}
		seen[f.Pos] = true
		said, result := f.Ensures, "result"
		if s := f.Implements; s != nil {
			if s.Law || s.Returns != nil {
				continue
			}
			said, result = s.Checks, s.Result.Name
		}
		var about []string
		if gives(prog, f.Result) && !speaks(prog, said, result, f.Result) {
			about = append(about, "result")
		}
		for _, p := range f.Params {
			if p.Mode == core.MutRef && !p.Ghost && hasModel(prog, p.Type) && !speaks(prog, said, p.Name, p.Type) {
				about = append(about, p.Name)
			}
		}
		if f.Acts == core.DoesAct && !slices.ContainsFunc(said, func(e *core.Expr) bool { return e.Reads(core.EffectsName) }) {
			about = append(about, core.EffectsName)
		}
		if about != nil {
			out = append(out, Unsaid{f.Pos, strings.ReplaceAll(f.Name, "~", ""), about})
		}
	}
	return out
}

// gives says that there is something in a result apart from why there is none.
func gives(prog *core.Program, t *core.Type) bool {
	if t == nil || t.Kind == core.Unit {
		return false
	}
	if good := succeeds(prog, t); good != nil {
		return slices.ContainsFunc(good.Fields, func(p core.Param) bool { return !strings.HasSuffix(p.Type.Name, core.Void) })
	}
	return true
}

// succeeds gives the variant Ok of a Result, and nil for any other type.
func succeeds(prog *core.Program, t *core.Type) *core.Variant {
	if d := prog.Type(t.Logic().Name); t.Kind == core.Named && d != nil && len(d.Logic) == 2 && strings.HasPrefix(d.Name, "Result") {
		return &d.Logic[0]
	}
	return nil
}

// hasModel says that promises can see something of the values of a type.
func hasModel(prog *core.Program, t *core.Type) bool {
	d := prog.Type(t.Logic().Name)
	return t.Kind != core.Named || d == nil ||
		slices.ContainsFunc(d.Logic, func(v core.Variant) bool { return len(v.Fields) > 0 || len(d.Logic) > 1 })
}

// speaks says that some clause says something of what a variable is after the
// call. That a call may fail, and why, is nothing about its result.
func speaks(prog *core.Program, said []*core.Expr, name string, t *core.Type) bool {
	mayFail := succeeds(prog, t) != nil
	return slices.ContainsFunc(said, func(e *core.Expr) bool { return after(e, name) && !(mayFail && failsOnly(e, name)) })
}

// after says that e reads the variable, and not only what it was before.
func after(e *core.Expr, name string) bool {
	if e == nil || e.Kind == core.Old {
		return false
	}
	return e.Kind == core.Var && e.Name == name || slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return after(a, name) }) ||
		slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return after(a.Result, name) })
}

// failsOnly says that e asks of a Result whether it is an error, or which, and
// reads nothing else.
func failsOnly(e *core.Expr, name string) bool {
	if e == nil {
		return true
	}
	if of := e.Args; (e.Kind == core.Is || e.Kind == core.Field && e.Variant == 1) && of[0].Kind == core.Var && of[0].Name == name {
		return true
	}
	return e.Kind != core.Var && !slices.ContainsFunc(e.Args, func(a *core.Expr) bool { return !failsOnly(a, name) }) &&
		!slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return !failsOnly(a.Result, name) })
}
