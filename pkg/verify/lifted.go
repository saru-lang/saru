package verify

import (
	"fmt"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// A nameless function is a record of the variables that it reads, with a def that computes it.
// So fn(v) = v + k, fn(v) = v + 3 and fn(v) = v + (k + 1) would be three types, and a def that is
// given one of them has an instance for each, of which only an induction could tell that they do
// the same. To claims a function has another form: each largest part of its body that does not
// depend on what the function is given is a field, and what is left is the rest. All three are the
// function with the rest v + _ then, with k, 3 and k + 1 in its field, and there is one instance.
//
// This is trusted, and this is why it is right. A value of the record stands for one with the rest
// whose fields are what the parts come to. That is a function of what the record holds. A program
// can do only two things with such a value: hand it on, which this does not touch, and call it. The
// frontend refuses to compare or hash a function in code, be it in a record or as a value of any
// type. In a promise two of them, or two records with them, are equal if their rests and parts are,
// and no program finds out otherwise. The rest gives for the parts what the body gives, which defs
// compares for each function, term by term. Where something but the body itself reads the fields,
// readByOthers finds that, and the function keeps them. An instance of a def is the generic code
// with one of these types put in. So two instances for functions with one rest are the same code
// word for word, and one of them is enough. Which are one is found by their names, and what is left
// out is compared with the one that stays.
//
// A function that calls another nameless one, as fn(x) = f(x) does for a known f, has what that one
// computes in the place of the call. So it makes no difference whether a program writes it there.
//
// What has to be shown for the body, such as that an index is in range, is shown for the body as it
// is written, for any values of the variables that it reads. A part in which the def calls those
// that it is in a circle with stays in the rest, as there it is seen that the recursion ends.
type lifted struct {
	// sort is the type of all that have the rest, and call the def, both by the first of them.
	sort, call string
	// parts are in terms of the variables that heldName gives, one for each field of the record
	parts []*core.Expr
	rest  *core.Expr
	// plain says that the parts are the fields that the record has, so nothing changes. That is
	// always so of a function whose fields others read, as [f(x) for x in xs] does when what f
	// computes stands in the list.
	plain bool
}

// notAsLifted says that the form of a function is not what the function is. Then nothing is proved.
type notAsLifted struct {
	name string
	pos  core.Pos
	why  string
}

func heldName(i int) string { return fmt.Sprintf("held %d", i) }

// isNameless says that a def computes a nameless function, whose type is that of self.
func isNameless(prog *core.Program, d *core.Def) *core.TypeDecl {
	if d.Body == nil || len(d.Params) == 0 || d.Params[0].Name != "self" || d.Params[0].Type.Kind != core.Named {
		return nil
	}
	t := prog.Type(d.Params[0].Type.Name)
	if t == nil || !t.Struct || t.Opaque || t.Mixed || t.Model != nil || len(t.Logic) != 1 || !strings.HasPrefix(t.Logic[0].Name, "fn") || !strings.HasPrefix(d.Name, t.Logic[0].Name+".call") {
		return nil
	}
	return t
}

// liftedIn finds the form of each nameless function, by its type, and the types and defs that are
// one with an earlier one because they are for functions with the same rest.
func liftedIn(prog *core.Program) (of map[string]*lifted, types, defs map[string]string) {
	of, types, defs = map[string]*lifted{}, map[string]string{}, map[string]string{}
	calls, keys := map[string]*core.Def{}, map[string]string{}
	var names []string
	for _, d := range prog.Defs {
		if t := isNameless(prog, d); t != nil {
			calls[t.Name], names = d, append(names, t.Name)
		}
	}
	if len(names) == 0 {
		return
	}
	read := readByOthers(prog)
	longest := slices.Clone(names)
	slices.SortFunc(longest, func(a, b string) int { return len(b) - len(a) })
	// formed writes a name with the rests of the functions in it in place of their types.
	formed := func(name string) string {
		if !strings.Contains(name, "fn") {
			return name
		}
		for _, n := range longest {
			if keys[n] != "" {
				name = strings.ReplaceAll(name, n, keys[n])
			}
		}
		return name
	}
	// A function can have others within, so this goes on until no name tells more.
	numbers := map[string]string{}
	for again := true; again; {
		again = false
		next := map[string]string{}
		before := map[string]*lifted{}
		for _, n := range names {
			form := newLifting(prog, calls[n], formed, before, read[n])
			key := form.key.String()
			if numbers[key] == "" {
				numbers[key] = fmt.Sprintf("<%d>", len(numbers))
			}
			next[n] = numbers[key]
			of[n], before[n] = form.out, form.out
		}
		again = !sameClasses(names, keys, next)
		keys = next
	}
	first := map[string]string{}
	for _, t := range prog.Types {
		if key := formed(t.Name); key != t.Name {
			if first[key] == "" {
				first[key] = t.Name
			}
			types[t.Name] = first[key]
		}
	}
	clear(first)
	for _, d := range prog.Defs {
		key := formed(d.Name)
		if t := isNameless(prog, d); t != nil {
			key = keys[t.Name] + ".call"
		}
		if key != d.Name {
			if first[key] == "" {
				first[key] = d.Name
			}
			defs[d.Name] = first[key]
		}
	}
	for n, l := range of {
		l.sort, l.call = types[n], defs[calls[n].Name]
	}
	return
}

// readByOthers gives the types of the nameless functions whose fields something reads that is not
// the function itself.
func readByOthers(prog *core.Program) map[string]bool {
	out := map[string]bool{}
	own := ""
	var read func(es ...*core.Expr)
	var run func(ss []*core.Stmt)
	arms := func(as []*core.Arm) {
		for _, a := range as {
			read(a.Result, a.Guard)
			run(a.Body)
		}
	}
	read = func(es ...*core.Expr) {
		for _, e := range es {
			if e == nil {
				continue
			}
			if e.Kind == core.Field && e.Args[0].Type != nil && e.Args[0].Type.Logic().Kind == core.Named {
				if t := e.Args[0].Type.Logic().Name; t != own {
					out[t] = true
				}
			}
			read(e.Args...)
			read(e.Means...)
			arms(e.Arms)
		}
	}
	run = func(ss []*core.Stmt) {
		for _, s := range ss {
			read(s.Place, s.Expr)
			read(s.Invariants...)
			read(s.Decreases...)
			arms(s.Arms)
			run(s.Then)
			run(s.Else)
			run(s.Runs)
		}
	}
	spec := func(s *core.Spec) {
		if s != nil {
			read(slices.Concat(s.Requires, s.Checks, []*core.Expr{s.Returns})...)
		}
	}
	fn := func(f *core.Fn) {
		read(slices.Concat(f.Requires, f.Ensures, f.Decreases)...)
		run(f.Body)
		spec(f.Implements)
	}
	for _, t := range prog.Types {
		read(append(slices.Clip(t.Always), t.Model)...)
	}
	for _, d := range prog.Defs {
		if t := isNameless(prog, d); t != nil {
			own = t.Name
		}
		read(slices.Concat(d.Requires, d.Checks, d.Decreases, []*core.Expr{d.Body, d.Sense})...)
		own = ""
		for _, l := range d.Lemmas {
			fn(l.Fn)
		}
	}
	for _, f := range prog.Fns {
		if d := prog.Def(f.Name); d != nil && isNameless(prog, d) != nil {
			own = d.Params[0].Type.Name
		}
		fn(f)
		own = ""
	}
	for _, s := range prog.Specs {
		spec(s)
	}
	return out
}

// sameClasses says that two ways to number the names tell the same ones apart.
func sameClasses(names []string, a, b map[string]string) bool {
	to, back := map[string]string{}, map[string]string{}
	for _, n := range names {
		x, y := a[n], b[n]
		if x == "" || to[x] != "" && to[x] != y || back[y] != "" && back[y] != x {
			return false
		}
		to[x], back[y] = y, x
	}
	return true
}

// lifting takes the body of one function apart, and writes down what its rest is.
type lifting struct {
	prog   *core.Program
	def    *core.Def
	formed func(string) string
	key    strings.Builder
	out    *lifted
	// of has the form of the functions whose defs come before this one.
	of map[string]*lifted
	// read says that others read the fields of the function.
	read bool
	// bound counts the names that the body binds, and left how much more may be put into it.
	bound, left int
}

// mostPutIn is how many expressions the calls of other functions may add to a body.
const mostPutIn = 500

func newLifting(prog *core.Program, d *core.Def, formed func(string) string, of map[string]*lifted, read bool) *lifting {
	l := &lifting{prog: prog, def: d, formed: formed, out: &lifted{}, of: of, left: mostPutIn}
	for _, p := range d.Params[1:] {
		fmt.Fprintf(&l.key, "%s, ", formed(p.Type.Logic().String()))
	}
	fmt.Fprintf(&l.key, "gives %s: ", formed(d.Result.Logic().String()))
	in := make([]name, len(d.Params)-1)
	for i, p := range d.Params[1:] {
		in[i] = name{p.Name, fmt.Sprintf("given %d", i)}
	}
	fields := prog.Type(d.Params[0].Type.Name).Logic[0].Fields
	body := d.Body
	if read {
		l.key.WriteString("by its fields ")
		l.read = true
		for i, f := range fields {
			fmt.Fprintf(&l.key, "%s ", formed(f.Type.Logic().String()))
			l.out.parts = append(l.out.parts, &core.Expr{Kind: core.Var, Name: heldName(i), Type: f.Type})
		}
	} else {
		body = l.putIn(body)
	}
	l.out.rest = l.body(body, in)
	l.out.plain = len(fields) == len(l.out.parts)
	for i, p := range l.out.parts {
		l.out.plain = l.out.plain && p.Kind == core.Var && p.Name == heldName(i)
	}
	return l
}

// apart says that nothing in e depends on what the function is given, or on a name that is bound
// around e, and that e takes no step of a recursion that the function is in.
func (l *lifting) apart(e *core.Expr, bound []string) bool {
	switch {
	case isField(e) && !slices.Contains(bound, "self"):
		return true
	case e.Kind == core.Var:
		return slices.Contains(bound, e.Name)
	case e.Kind == core.Old || e.Kind == core.Lambda || e.Settled():
		return false
	case e.Kind == core.Call:
		if to := l.prog.Def(e.Name); to == nil || to.Group == l.def.Group {
			return false
		}
	case e.Kind == core.Make:
		if t := l.prog.Type(e.Type.Name); t.Lends != "" && l.prog.Def(t.Lends).Group == l.def.Group {
			return false
		}
	}
	for i, a := range e.Args {
		if !l.apart(a, append(bound[:len(bound):len(bound)], binds(e, i)...)) {
			return false
		}
	}
	return !slices.ContainsFunc(e.Arms, func(a *core.Arm) bool {
		in := append(bound[:len(bound):len(bound)], a.Binds...)
		return !l.apart(a.Result, in) || a.Guard != nil && !l.apart(a.Guard, in)
	})
}

// binds gives the names that an expression binds for its argument i.
func binds(e *core.Expr, i int) []string {
	switch e.Kind {
	case core.All, core.Any, core.LetIn, core.Total, core.Each:
		if i == len(e.Args)-1 || e.Index == core.Filtered && i == len(e.Args)-2 {
			return []string{e.Name}
		}
	}
	return nil
}

// putIn puts what another nameless function computes in the place of a call of it, so that a
// function which was given that one is the same as one with its text in it.
func (l *lifting) putIn(e *core.Expr) *core.Expr {
	out := mapped(e, l.putIn)
	if e.Kind != core.Call {
		return out
	}
	d := l.prog.Def(e.Name)
	if d == nil || d.Group == l.def.Group {
		return out
	}
	t := isNameless(l.prog, d)
	if t == nil || l.of[t.Name] == nil {
		return out
	}
	of, self, given := l.of[t.Name], out.Args[0], map[string]*core.Expr{}
	for i, p := range d.Params[1:] {
		given[p.Name] = out.Args[i+1]
	}
	free := map[string]bool{}
	for _, a := range out.Args {
		variablesOf(a, free)
	}
	fits := true
	var put func(e *core.Expr) *core.Expr
	put = func(e *core.Expr) *core.Expr {
		if l.left--; l.left < 0 || slices.ContainsFunc(boundBy(e), func(n string) bool { return free[n] || given[n] != nil || n == "self" }) {
			fits = false
		}
		switch {
		case !fits:
			return e
		case isPart(e) && self.Kind == core.Make:
			return ofFields(of.parts[e.Index], self.Args)
		case isPart(e):
			whole := *self
			whole.Type = e.Args[0].Type
			part := *e
			part.Args = []*core.Expr{&whole}
			return &part
		case e.Kind == core.Var && given[e.Name] != nil:
			return given[e.Name]
		}
		return mapped(e, put)
	}
	if in := put(of.rest); fits {
		return in
	}
	return out
}

// isField says that e reads a field of the function itself.
func isField(e *core.Expr) bool {
	return e.Kind == core.Field && e.Args[0].Kind == core.Var && e.Args[0].Name == "self"
}

// isPart says that e is a part of the function that a rest is of.
func isPart(e *core.Expr) bool {
	return isField(e) && strings.HasPrefix(e.Args[0].Type.Name, partsOf)
}

// partsOf begins the name of a type that no record has. What is read of it is a part and no field.
const partsOf = "the parts of "

// mapped makes e again with f done to each expression that it consists of.
func mapped(e *core.Expr, f func(*core.Expr) *core.Expr) *core.Expr {
	out := *e
	out.Args, out.Arms = nil, nil
	for _, a := range e.Args {
		out.Args = append(out.Args, f(a))
	}
	for _, a := range e.Arms {
		arm := *a
		if arm.Result = f(a.Result); a.Guard != nil {
			arm.Guard = f(a.Guard)
		}
		out.Arms = append(out.Arms, &arm)
	}
	return &out
}

// boundBy gives all names that e binds for a part of it.
func boundBy(e *core.Expr) (out []string) {
	for i := range e.Args {
		out = append(out, binds(e, i)...)
	}
	for _, a := range e.Arms {
		out = append(out, a.Binds...)
	}
	return
}

// variablesOf finds the variables that e speaks of.
func variablesOf(e *core.Expr, in map[string]bool) {
	if e.Kind == core.Var {
		in[e.Name] = true
	}
	mapped(e, func(e *core.Expr) *core.Expr { variablesOf(e, in); return e })
}

// name is a variable with what a form calls it, whatever the program does.
type name struct{ own, formed string }

func (l *lifting) body(e *core.Expr, in []name) *core.Expr {
	if own := isField(e); own && l.read || !l.read && e.Type != nil && e.Type.Kind != core.Unit && l.apart(e, nil) {
		self := &core.Expr{Kind: core.Var, Name: "self", Type: &core.Type{Kind: core.Named, Name: partsOf + l.def.Params[0].Type.Name}}
		out := &core.Expr{Kind: core.Field, Pos: e.Pos, Index: e.Index, Args: []*core.Expr{self}, Type: e.Type}
		if !l.read {
			out.Index = len(l.out.parts)
			l.out.parts = append(l.out.parts, ofHeld(e))
		}
		fmt.Fprintf(&l.key, "(_ %d %s)", out.Index, l.formed(e.Type.Logic().String()))
		return out
	}
	// within gives a number to each name that is bound.
	within := func(names []string) []name {
		out := in[:len(in):len(in)]
		for _, n := range names {
			out = append(out, name{n, fmt.Sprintf("bound %d", l.bound)})
			l.bound++
		}
		return out
	}
	called := e.Name
	if e.Kind == core.Var {
		for _, n := range in {
			if n.own == e.Name {
				called = n.formed
			}
		}
	} else if len(boundBy(e)) > 0 {
		called = ""
	}
	fmt.Fprintf(&l.key, "(%d %q %d %d %v %d", e.Kind, l.formed(called), e.Index, e.Variant, e.Num, len(e.Args))
	if e.Type != nil {
		fmt.Fprintf(&l.key, " %s", l.formed(e.Type.Logic().String()))
	}
	out := *e
	out.Args, out.Arms = nil, nil
	for i, a := range e.Args {
		out.Args = append(out.Args, l.body(a, within(binds(e, i))))
	}
	for _, a := range e.Arms {
		arm, bound := *a, within(a.Binds)
		fmt.Fprintf(&l.key, " %d %d", a.Variant, len(a.Binds))
		arm.Result = l.body(a.Result, bound)
		if a.Guard != nil {
			l.key.WriteString(" if")
			arm.Guard = l.body(a.Guard, bound)
		}
		out.Arms = append(out.Arms, &arm)
	}
	l.key.WriteByte(')')
	return &out
}

// ofHeld writes a part with a variable for each field of the record.
func ofHeld(e *core.Expr) *core.Expr {
	if isField(e) {
		return &core.Expr{Kind: core.Var, Pos: e.Pos, Name: heldName(e.Index), Type: e.Type}
	}
	return mapped(e, ofHeld)
}

// ofFields puts what a record is made of in the place of these variables.
func ofFields(e *core.Expr, args []*core.Expr) *core.Expr {
	if i := 0; e.Kind == core.Var {
		if n, _ := fmt.Sscanf(e.Name, "held %d", &i); n == 1 {
			return args[i]
		}
	}
	return mapped(e, func(e *core.Expr) *core.Expr { return ofFields(e, args) })
}

// liftedAs gives the form of the functions of type t if that is not how their record is.
func (g *gen) liftedAs(t *core.Type) *lifted {
	if g.same == nil || t.Kind != core.Named {
		return nil
	}
	if l := g.same.lifted[t.Logic().Name]; l != nil && !l.plain {
		return l
	}
	return nil
}

// madeOf gives the function with the rest of l whose record holds args.
func (g *gen) madeOf(l *lifted, args []*kernel.Term) *kernel.Term {
	in := env{}
	for i, a := range args {
		in[heldName(i)] = a
	}
	parts := make([]*kernel.Term, len(l.parts))
	for i, p := range l.parts {
		parts[i] = g.term(p, in, nil, nil)
	}
	return kernel.Con(kernel.Sort(l.sort), 0, parts...)
}

// bodyOf gives what a def computes, for a nameless function in terms of the parts that its value has.
func (g *gen) bodyOf(d *core.Def) *core.Expr {
	if len(d.Params) > 0 && d.Params[0].Name == "self" {
		if l := g.liftedAs(d.Params[0].Type); l != nil && isNameless(g.prog, d) != nil {
			return l.rest
		}
	}
	return d.Body
}

// oneOf says that an earlier def does what this one does, for functions with the same rest.
func (g *gen) oneOf(d *core.Def) bool {
	return g.same != nil && g.same.lifted != nil && g.same.other[d.Name] != "" && g.same.other[d.Name] != d.Name
}

// isAsLifted compares the body of a nameless function with its rest, for the parts that its value
// has, and this rest with that of the first function which has it.
func (g *gen) isAsLifted(d *core.Def, params env, body *kernel.Term) {
	if g.same == nil || isNameless(g.prog, d) == nil {
		return
	}
	l := g.same.lifted[d.Params[0].Type.Name]
	if l == nil {
		return
	}
	of := g.prog.Def(l.call)
	by := g.same.lifted[of.Params[0].Type.Name]
	mine, its := env{}, env{}
	for i, p := range d.Params {
		v := kernel.Var(fmt.Sprintf("given %d", i), g.sortOf(p.Type))
		mine[p.Name], its[of.Params[i].Name] = v, v
	}
	same := g.term(l.rest, mine, nil, nil).Key() == g.term(by.rest, its, nil, nil).Key()
	if same && !l.plain {
		var fields []*kernel.Term
		for i, f := range g.prog.Type(d.Params[0].Type.Name).Logic[0].Fields {
			fields = append(fields, kernel.Var(heldName(i), g.sortOf(f.Type)))
		}
		rest := g.term(l.rest, params.with("self", g.madeOf(l, fields)), nil, nil)
		same = rest.Key() == body.Key() || g.unfolded(rest).Key() == g.unfolded(body).Key()
	}
	if !same {
		panic(notAsLifted{d.Name, d.Pos, "is not what its rest and its parts give"})
	}
}

// unfolded puts what nameless functions compute in the place of the calls of them.
func (g *gen) unfolded(t *kernel.Term) *kernel.Term {
	done := map[*kernel.Term]*kernel.Term{}
	var in func(t *kernel.Term) *kernel.Term
	in = func(t *kernel.Term) *kernel.Term {
		if len(t.Args) == 0 {
			return t
		}
		if old := done[t]; old != nil {
			return old
		}
		args := make([]*kernel.Term, len(t.Args))
		for i, a := range t.Args {
			args[i] = in(a)
		}
		out := &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Args: args, Variant: t.Variant, Index: t.Index}
		if t.Op == kernel.OpField {
			out = field(args[0], t.Variant, t.Index, t.Sort)
		} else if d := g.env.Defs[t.Name]; t.Op == kernel.OpApp && d != nil && d.Body != nil && g.isCall(t.Name) {
			values := map[string]*kernel.Term{}
			for i, p := range d.Params {
				values[p.Name] = args[i]
			}
			out = in(d.Body.Subst(values))
		}
		done[t] = out
		return out
	}
	return in(t)
}

// isCall says that the def with this name computes a nameless function.
func (g *gen) isCall(name string) bool {
	d := g.prog.Def(name)
	return d != nil && isNameless(g.prog, d) != nil
}

// isLikeTheFirst compares a def that is left out with the one that stands for it. There is none if
// what that one computes is not told.
func (g *gen) isLikeTheFirst(d, first *kernel.Def, at core.Pos) {
	if first == nil {
		return
	}
	same := d.Sort == first.Sort && len(d.Params) == len(first.Params)
	in := map[string]*kernel.Term{}
	for i := 0; same && i < len(d.Params); i++ {
		same = d.Params[i].Sort == first.Params[i].Sort
		in[d.Params[i].Name] = first.Params[i]
	}
	if !same || d.Body.Subst(in).Key() != first.Body.Key() {
		panic(notAsLifted{d.Name, at, "is not what " + first.Name + " is"})
	}
}

// holdsLikeTheFirst does this for a type.
func (g *gen) holdsLikeTheFirst(d, first *kernel.Data, at core.Pos) {
	if first == nil || !slices.EqualFunc(d.Variants, first.Variants, func(a, b kernel.Variant) bool { return slices.Equal(a.Fields, b.Fields) }) {
		panic(notAsLifted{d.Name, at, "does not hold what the type that stands for it does"})
	}
}
