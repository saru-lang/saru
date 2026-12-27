package toolchain

import (
	"fmt"
	"path"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// left has what is still to do about functions of spec.sa that have no impl and that
// nothing uses. A check says nothing else about them, since code that calls one is what
// asks for its impl, or for the numbers and places in it to be in range.
type left struct {
	unmade  []string         // those that cannot run as they are
	outside []interp.Outside // where they read outside of a list
}

func leftOf(root *frontend.Package, prog *core.Program) (out left) {
	names := unusedDefs(prog)
	if len(names) == 0 {
		return out
	}
	again, idle := frontend.IdleOnes(root, std.Module, names)
	var said []interp.Promise
	for _, x := range idle {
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
func unusedDefs(prog *core.Program) (out []string) {
	of := func(d *core.Def) bool {
		return d.Body != nil && !d.Instance && !d.Constant && !d.Gathers && !d.Lent && !core.Foreign(d.Pos.File) && path.Base(d.Pos.File) == "spec.sa" && prog.Fn(d.Name) == nil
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
		if !f.Proof || f.Implements != nil && f.Implements.Public {
			fn(f)
		}
	}
	for _, t := range prog.Types {
		see(t.Model)
		all(t.Always)
	}
	for _, d := range prog.Defs {
		if d.Offered || d.Constant || !strings.HasSuffix(d.Pos.File, "spec.sa") && !core.Foreign(d.Pos.File) && !d.Ghost {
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
