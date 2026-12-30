package toolchain

import (
	"fmt"
	"path"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// left has what is still to do about functions of spec.sa that have no impl and that
// neither code nor anything for others uses. A check says nothing else about them, since code that calls one is what
// asks for its impl, or for the numbers and places in it to be in range.
type left struct {
	unmade  []string         // those that cannot run as they are
	outside []interp.Outside // where they read outside of a list
	notCode []NotCode
}

// NotCode is a helper that cannot be code and that no proof uses either. A check reads one
// that nobody calls for promises where it cannot read it as code, so whoever wrote it for code
// would hear of that only once it is called.
type NotCode struct {
	Function string           `json:"function"`
	Why      *core.Diagnostic `json:"why"`
}

func leftOf(root *frontend.Package, prog *core.Program) (out left) {
	names, helpers := unusedDefs(prog), unusedHelpers(prog)
	if len(names)+len(helpers) == 0 {
		return out
	}
	again, idle := frontend.IdleOnes(root, std.Module, slices.Concat(names, helpers))
	var said []interp.Promise
	for _, x := range idle {
		if slices.Contains(helpers, x.Name) {
			if x.Why != nil {
				out.notCode = append(out.notCode, NotCode{verify.Plain(core.PlainName(x.Name)), x.Why})
			}
			continue
		}
		if !x.Runs {
			out.unmade = append(out.unmade, verify.Plain(core.PlainName(x.Name)))
		}
		said = append(said, interp.Promise{Name: verify.Plain(core.PlainName(x.Name)), Params: x.Def.Params, Requires: x.Requires, Said: []*core.Expr{x.Def.Body}})
	}
	if len(said) > 0 {
		out.outside = interp.ReadsOutside(again, said)
	}
	return out
}

// unusedDefs names the functions of the package at hand that say in spec.sa what they give,
// that no code computes, and that neither code nor what others may use speaks of. That
// a law or a lemma does is no use of them.
func unusedDefs(prog *core.Program) []string {
	return unused(prog, func(d *core.Def) bool { return path.Base(d.Pos.File) == "spec.sa" },
		func(f *core.Fn) bool { return !f.Proof || f.Implements != nil && f.Implements.Public },
		func(d *core.Def) bool {
			return d.Offered || d.Constant || path.Base(d.Pos.File) != "spec.sa" && !core.Foreign(d.Pos.File) && !d.Ghost
		})
}

// unusedHelpers names the functions beside spec.sa that are no code and that no proof uses.
func unusedHelpers(prog *core.Program) []string {
	return unused(prog, func(d *core.Def) bool { return path.Base(d.Pos.File) != "spec.sa" },
		func(f *core.Fn) bool { return true },
		func(d *core.Def) bool { return d.Offered || d.Constant || path.Base(d.Pos.File) == "spec.sa" })
}

// unused names those of some defs of the package at hand that no code computes and that
// neither the functions nor the defs that count speak of.
func unused(prog *core.Program, among func(*core.Def) bool, fns func(*core.Fn) bool, defs func(*core.Def) bool) (out []string) {
	of := func(d *core.Def) bool {
		return d.Body != nil && !d.Instance && !d.Constant && !d.Gathers && !d.Lent && !core.Foreign(d.Pos.File) && among(d) && prog.Fn(d.Name) == nil
	}
	if !slices.ContainsFunc(prog.Defs, of) {
		return nil
	}
	used := map[string]bool{}
	var def func(name string)
	var see func(e *core.Expr)
	see = func(e *core.Expr) {
		if e == nil {
			return
		}
		if e.Kind == core.Call {
			def(e.Name)
		}
		if e.Kind == core.Make && prog.Type(e.Type.Name) != nil { // a nameless function that is made
			def(prog.Type(e.Type.Name).Lends)
		}
		for _, a := range e.Args {
			see(a)
		}
		for _, a := range e.Arms {
			see(a.Result)
		}
	}
	all := func(es ...[]*core.Expr) {
		for _, e := range slices.Concat(es...) {
			see(e)
		}
	}
	def = func(name string) {
		d := prog.Def(name)
		if d == nil || used[name] {
			return
		}
		used[name] = true
		if d.Generic != "" {
			def(d.Generic)
		}
		see(d.Body)
		all(d.Checks, d.Requires, d.Decreases)
	}
	var code func(b []*core.Stmt)
	code = func(b []*core.Stmt) {
		for _, s := range b {
			all([]*core.Expr{s.Expr, s.Place}, s.Invariants, s.Decreases)
			code(s.Then)
			code(s.Else)
			for _, a := range s.Arms {
				see(a.Guard)
				code(a.Body)
			}
		}
	}
	seen := map[string]bool{}
	var fn func(f *core.Fn)
	fn = func(f *core.Fn) {
		if f == nil || seen[f.Name] {
			return
		}
		seen[f.Name] = true
		if s := f.Implements; s != nil {
			see(s.Returns)
			all(s.Checks, s.Requires, s.Decreases)
		}
		all(f.Requires, f.Ensures, f.Decreases)
		code(f.Body)
		for _, n := range f.Calls {
			fn(prog.Fn(n))
		}
	}
	for _, f := range prog.Fns {
		if fns(f) {
			fn(f)
		}
	}
	for _, t := range prog.Types {
		see(t.Model)
		all(t.Always)
	}
	for _, d := range prog.Defs {
		if defs(d) {
			def(d.Name)
		}
	}
	for _, d := range prog.Defs {
		if of(d) && !used[d.Name] {
			out = append(out, d.Name)
		}
	}
	return out
}

// outsideNote says of an impl that cannot be shown to do what its spec says that the
// spec leads outside of a list, if it does.
func outsideNote(prog *core.Program, failures []*core.Diagnostic) {
	notes := map[string]string{}
	for _, d := range failures {
		f := prog.Fn(d.Function)
		if f == nil || f.Implements == nil || f.Implements.Law {
			continue
		}
		note, known := notes[f.Name]
		if !known {
			if at := interp.ReadsOutside(prog, []interp.Promise{interp.Of(f.Implements)}); len(at) > 0 {
				note = OutsideText(at[0]) + ". Whoever writes the spec has to limit that with a require or a condition, since no impl can make up for it"
			}
			notes[f.Name] = note
		}
		switch {
		case note == "":
		case d.Note == "":
			d.Note = note
		default:
			d.Note = note + "; " + d.Note
		}
	}
}

// OutsideText says what a promise reads.
func OutsideText(o interp.Outside) string {
	where := ""
	if o.Called != "" {
		where = " in the call of " + verify.Plain(core.PlainName(o.Called))
	}
	return fmt.Sprintf("%s reads outside of a list at %s%s, where nothing has a defined value: place %s in a list of length %d, for %s", verify.Plain(core.PlainName(o.Function)), o.Pos, where, o.Index, o.Length, o.For)
}
