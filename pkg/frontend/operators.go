package frontend

import (
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// An operator between values of declared types is a call of a method, which the
// type has because it implements an interface that asks for it. So nothing after
// the frontend knows of operators but those of numbers and lists.
//
// The method is that of the left side. Where a number stands there, + and * are
// those of the right side, for no order of the two says anything else.
//
// A type can have a method for each type on the right. Each but the one for the
// type itself then has a name of its own, as Time.minus(Duration).

// signs has the sign of each method of an operator.
var signs = map[string]string{comes: "<", "plus": "+", "minus": "-", "times": "*", "dividedBy": "/", "floorDividedBy": "//", "remainder": "%", "negative": "-"}

// operations has, for the same methods, what the sign means for numbers and lists, and
// the interface that asks for the method.
var operations = map[string]struct {
	kind core.Kind
	of   string
}{
	comes: {core.Lt, "Ordered"}, "plus": {core.Add, "Plus"}, "minus": {core.Sub, "Minus"}, "times": {core.Mul, "Times"}, "dividedBy": {core.Div, "Divide"},
	"floorDividedBy": {core.Div, "FloorDivide"}, "remainder": {core.Mod, "Remainder"}, "negative": {core.Neg, "Negative"},
}

// comes is the method of an order.
const comes = "before"

// operator gives the sign and the method of an operation that a type can have,
// or nothing.
func operator(e *core.Expr) (sign, method string) {
	switch e.Kind {
	case core.Add:
		method = "plus"
	case core.Sub:
		method = "minus"
	case core.Mul:
		method = "times"
	case core.Neg:
		method = "negative"
	case core.Mod:
		method = "remainder"
	case core.Div:
		if method = "floorDividedBy"; e.Name == "/" {
			method = "dividedBy"
		}
	case core.Lt:
		return "<", comes
	case core.Le:
		return "<=", comes
	}
	return signs[method], method
}

// plainName gives the name of a method without the type on the right.
func plainName(name string) string {
	of, _, _ := strings.Cut(name, "(")
	return of
}

// sided gives the methods of an operator with several types on the right a name
// each. The one for the type itself keeps the plain name, by which interfaces
// ask for it.
func (m *module) sided() {
	heads := map[string]map[string]bool{}
	head := func(f *fnDecl) string {
		if f.Self == "" || f.Proof || len(f.Params) != 2 || f.Params[0].Name != "self" || f.Name == f.Self+"."+comes || signs[f.Name[len(f.Self)+1:]] == "" {
			return ""
		}
		return headOf(f.Params[1].Type)
	}
	all := slices.Concat(m.contracts, m.fns)
	for _, f := range all {
		if h := head(f); h != "" {
			if heads[f.Name] == nil {
				heads[f.Name] = map[string]bool{}
			}
			heads[f.Name][h] = true
		}
	}
	for _, f := range all {
		h := head(f)
		if len(heads[f.Name]) < 2 || h == "" || h == f.Self {
			continue
		}
		name := f.Name + "(" + h + ")"
		if public, ok := m.open[f.Name]; ok {
			m.open[name] = public
		}
		if at, ok := m.pubs[f.Name]; ok {
			m.pubs[name] = at
		}
		f.Name = name
	}
}

// headOf names a type without its arguments and its module.
func headOf(t *core.Type) string {
	switch {
	case t.Kind == core.Lent:
		return headOf(t.Elem)
	case t.IsInt():
		return "int"
	case core.Same(t.Logic(), text):
		return "bytes"
	case t.Kind == core.Named:
		if strings.HasPrefix(t.Name, functionWord) && (t.Name == functionWord || t.Name[len(functionWord)] == ' ') {
			return functionWord
		}
		return t.Name[strings.LastIndexByte(t.Name, '.')+1:]
	}
	if t.IsSeq() {
		return "List"
	}
	return t.String()
}

// open says that an interface leaves types open, which each method that a type
// has for it settles. So do those of the language.
func (d *interfaceDecl) open() bool { return len(d.params) > 0 }

// operates says that an interface asks for the method of an operator. One that
// asks for a method of which it only says what is true of the result does not,
// because promises could not say what the operator gives, and neither does one
// whose method changes or takes an operand.
func (d *interfaceDecl) operates(method string) bool {
	if method == comes {
		return d.name == "Ordered" && d.mod.is(operatorsPath)
	}
	sides := 2
	if method == "negative" {
		sides = 1
	}
	return signs[method] != "" && slices.ContainsFunc(d.defs, func(f *defDecl) bool {
		return f.Name == method && len(f.Params) == sides && f.Params[0].Name == "self"
	}) && slices.ContainsFunc(d.fns, func(f *fnDecl) bool {
		return f.Name == method && !slices.ContainsFunc(f.Params, func(q core.Param) bool { return q.Mode != unsettled })
	})
}

// forms lists the names of the methods that a type has for an operator, one for
// each type on the right.
func (c *checker) forms(e *typeEntry, method string) []string {
	asked := false
	c.promises(e, func(of *interfaceDecl) { asked = asked || of.operates(method) })
	if !asked {
		return nil
	}
	if own := c.sides[e.name+"."+method]; own != nil || !e.twins() {
		return own
	}
	return c.sides[e.machine.twin.name+"."+method]
}

// list notes the methods of operators that the program has.
func (c *checker) list() {
	names := map[string]bool{}
	for n := range c.defs {
		names[n] = true
	}
	for n := range c.fns {
		names[n] = true
	}
	for _, n := range slices.Sorted(maps.Keys(names)) {
		of, method, ok := cutLast(n)
		if sign := plainName(method); ok && (signs[sign] != "") {
			c.sides[of+"."+sign] = append(c.sides[of+"."+sign], method)
		}
	}
}

// side is one method of an operator.
type side struct {
	def   *core.Def
	fn    *core.Fn
	right *core.Type // nil if there is none
}

func (s side) lessIf(params []core.Param) side {
	if len(params) > 1 {
		s.right = params[1].Type
	}
	return s
}

// sidesOf lists what a type has for an operator, for code or for promises. The
// type is one of values that stand for themselves, unless it is of code.
func (c *checker) sidesOf(e *core.Expr, t *core.Type, machine bool) (out []side) {
	sign, method := operator(e)
	if c.prog.Type(t.Name).Opaque {
		of := c.opaque[t.Name]
		if method == comes && of != nil && of.operates(comes) {
			core.Fail(e.Pos, "type", "%s can be any type that has an order, and for some, such as f64, %s is another one; write a.before(b)", strings.Split(t.Name, ":")[0], sign)
		}
		if of == nil || !of.operates(method) {
			return nil
		}
		if machine {
			f := c.promisedFn(t, method)
			return []side{side{fn: f}.lessIf(f.Params)}
		}
		d := c.promisedDef(t, method)
		return []side{side{def: d}.lessIf(d.Params)}
	}
	m := c.made[t.Name]
	if m.of == nil {
		return nil
	}
	for _, n := range c.forms(m.of, method) {
		if machine {
			if d := c.methodOf(m.of, n); d != nil && !d.Proof && len(d.params) == len(m.args) {
				f := c.fn(d, m.args)
				out = append(out, side{fn: f}.lessIf(f.Params))
			}
			continue
		}
		if d := c.defs[m.of.name+"."+n]; d != nil && len(d.params) == len(m.args) {
			def := c.def(d, m.args)
			out = append(out, side{def: def}.lessIf(def.Params))
		}
	}
	return out
}

// takesRight says which types an operator takes on the right of a t.
func (c *checker) takesRight(e *core.Expr, t *core.Type, sides []side) string {
	sign, _ := operator(e)
	var names []string
	for _, s := range sides {
		names = append(names, s.right.Shown())
	}
	return "to the right of " + t.Shown() + ", " + sign + " takes " + strings.Join(names, " or ")
}

// fitting picks the method for what stands on the right, of which there are
// several.
func (c *checker) fitting(e *core.Expr, t, right *core.Type, sides []side, machine bool) side {
	bare := func(t *core.Type) *core.Type {
		if t = seenAs(t); !machine {
			return c.stands(t)
		} else if t.Kind == core.Slice {
			return &core.Type{Kind: core.Vec, Elem: t.Elem}
		}
		return t
	}
	is := bare(right)
	pick := func(same func(p *core.Type) bool) (out []side) {
		for _, s := range sides {
			if same(bare(s.right)) {
				out = append(out, s)
			}
		}
		return out
	}
	found := pick(func(p *core.Type) bool { return core.Same(p, is) })
	if len(found) == 0 {
		found = pick(func(p *core.Type) bool { return p.IsInt() && is.IsInt() })
	}
	if len(found) == 0 {
		core.Fail(e.Args[1].Pos, "type", "found %s; %s", right.Shown(), c.takesRight(e, t, sides))
	}
	if len(found) > 1 {
		sign, _ := operator(e)
		core.Fail(e.Pos, "type", "%s has more than one %s for %s on the right, so nothing says which is meant", t.Shown(), sign, right.Shown())
	}
	return found[0]
}

// noOperator refuses an operation that a type has not.
func (c *checker) noOperator(e *core.Expr, t *core.Type) {
	sign, method := operator(e)
	if method == comes {
		core.Fail(e.Pos, "type", "%s has no order for %s; its type gets one with implements Ordered and fn before(self, b: Self) -> bool", t.Shown(), sign)
	}
	of, params := operations[method].of, "self, b: ..."
	if method == "negative" {
		params = "self"
	}
	core.Fail(e.Pos, "type", "%s has no %s; its type gets one with implements %s and fn %s(%s) -> ...", t.Shown(), sign, of, method, params)
}

// explained adds to a mistake about what stands on the right what may stand
// there.
func (c *checker) explained(e *core.Expr, t *core.Type, sides []side, run func()) {
	at, says := core.Pos{}, ""
	if len(e.Args) > 1 {
		at, says = e.Args[1].Pos, c.takesRight(e, t, sides)
	}
	defer func() {
		r := recover()
		if d, ok := r.(*core.Diagnostic); ok && d.Code == "type" && d.Pos == at {
			d.Message += "; " + says
		}
		if r != nil {
			panic(r)
		}
	}()
	run()
}

// swapped says that an operation begins with a number and is one of what stands
// on the right, whose type has the methods.
func (c *checker) swapped(e *core.Expr, right *core.Type) bool {
	if right.Kind != core.Named {
		return false
	}
	if d := c.prog.Type(right.Name); d.Opaque && !d.Mixed {
		// Promises about one type may take the number and it for two numbers.
		core.Fail(e.Pos, "type", "a number stands to the right of a %s, which can be any type: write b %s n in place of n %s b", strings.Split(right.Name, ":")[0], signOf(e), signOf(e))
	}
	return true
}

func signOf(e *core.Expr) string {
	sign, _ := operator(e)
	return sign
}

// operates checks an operation in code, whose left side it only looks at. It
// gives the call that it is, or nil if it is one of the language.
func (c *checker) operates(e *core.Expr) *core.Expr {
	if len(e.Args) > 1 {
		if t := c.follows(e.Args[0], e.Args[1], true); isString(t) || isChar(t) {
			e.Args[0] = c.value(e.Args[0], c.beheld(t))
		}
	}
	e.Args[0] = c.look(e.Args[0])
	t := e.Args[0].Type
	if t.IsSeq() && e.Kind == core.Add {
		core.Fail(e.Pos, "type", "+ joins lists in promises and proofs; code writes xs.append(ys), or f\"{a}{b}\" for texts")
	}
	if turns := e.Kind == core.Add || e.Kind == core.Mul; turns && (t.IsInt() || t.Kind == core.Float) {
		e.Args[1] = c.look(e.Args[1])
		if !c.swapped(e, e.Args[1].Type) {
			return nil
		}
		e.Args[0], e.Args[1] = e.Args[1], e.Args[0]
		t = e.Args[0].Type
	}
	if t.Kind != core.Named {
		return nil
	}
	sides := c.sidesOf(e, t, true)
	if len(sides) == 0 {
		c.noOperator(e, t)
	}
	s := sides[0]
	if len(sides) > 1 {
		e.Args[1] = c.look(e.Args[1])
		s = c.fitting(e, t, e.Args[1].Type, sides, true)
	}
	was := *e
	c.explained(&was, t, sides, func() {
		for i, a := range e.Args {
			e.Args[i] = c.inPlace(a, s.fn.Params[i].Type)
		}
		e.Kind, e.Name, e.Index = core.Call, s.fn.Name, resolved
		c.call(e, nil, false)
	})
	return ordering(&was, e)
}

// inPlace lends what lives in registers alone without a name for it, so that an
// operation with it may stand where it runs again or not at all.
func (c *checker) inPlace(a *core.Expr, want *core.Type) *core.Expr {
	if a.Kind == core.ListOf || a.Kind == core.Lambda || undecided(a) {
		return a
	}
	if character(a) && isChar(want) {
		a = c.value(a, want)
	}
	if a = c.look(a); !c.fleeting(a) || !core.Same(a.Type, want) {
		return a
	}
	return &core.Expr{Kind: core.Borrow, Pos: a.Pos, Type: want, Args: []*core.Expr{a}}
}

// ordering says a <= b by not b < a. So far, e says a < b.
func ordering(was, e *core.Expr) *core.Expr {
	if was.Kind != core.Le {
		return e
	}
	e.Args[0], e.Args[1] = e.Args[1], e.Args[0]
	return built(core.Not, e, boolean, e)
}

// operatesIn does the same for promises and proofs, where both sides are what
// they stand for. It says whether it has checked the second one.
func (c *checker) operatesIn(e *core.Expr, want *core.Type) (out *core.Expr, both bool) {
	if want != nil && !want.IsSeq() {
		want = nil
	}
	if want == nil && len(e.Args) > 1 {
		if want = c.follows(e.Args[0], e.Args[1], false); want == nil && e.Kind == core.Add {
			if handmade(e.Args[0]) && !handmade(e.Args[1]) && hasNameless(e.Args[1]) {
				// Read twice, it would double the work with each function in another.
				if x := c.ahead(e.Args[1]); x != nil {
					e.Args[1], both = x, true
				}
			}
			if want = c.beside(e.Args[0], e.Args[1]); want == nil && e.Args[0].Kind == core.ListOf && len(e.Args[0].Args) == 0 {
				if t, bad := c.attempt(duplicate(e.Args[1]), false); bad == nil && t.IsSeq() {
					want = t // the elements of what stands behind + tell those of []
				}
			}
		}
	}
	e.Args[0] = c.meaning(e.Args[0], want)
	is := func(x *core.Expr) *core.Type {
		if x.Type.Kind == core.Named {
			return c.stands(x.Type)
		}
		return x.Type
	}
	t := is(e.Args[0])
	if turns := e.Kind == core.Add || e.Kind == core.Mul; turns && (t.IsInt() || t.Kind == core.Float) {
		if !both {
			e.Args[1], both = c.raw(e.Args[1]), true
		}
		if !c.swapped(e, is(e.Args[1])) {
			return nil, both
		}
		e.Args[0], e.Args[1] = e.Args[1], e.Args[0]
		t = is(e.Args[0])
	}
	if t.Kind != core.Named {
		return nil, both
	}
	sides := c.sidesOf(e, t, false)
	if len(sides) == 0 {
		c.noOperator(e, t)
	}
	s := sides[0]
	if len(sides) > 1 {
		if !both {
			e.Args[1], both = c.raw(e.Args[1]), true
		}
		s = c.fitting(e, t, is(e.Args[1]), sides, false)
	}
	was := *e
	c.explained(&was, t, sides, func() {
		if len(e.Args) > 1 {
			if both {
				e.Args[1] = c.becomes(e.Args[1], s.right)
			} else {
				e.Args[1] = c.ghost(e.Args[1], s.right)
			}
		}
	})
	d := s.def
	e.Args[0] = c.becomes(e.Args[0], d.Params[0].Type)
	c.spoken(e, d)
	e.Kind, e.Name, e.Index, e.Type = core.Call, d.Name, resolved, d.Result
	return ordering(&was, e), true
}

// settles requires that the method of an operator says of its result what the
// operator means in promises. For a type that stands for a number or a list,
// that is what + and the others are for these. All others have the method itself,
// which therefore has to say what it gives. It returns nil if nothing is left to
// show.
func (c *checker) settles(pos core.Pos, name string, self *core.Type, params []core.Param) *core.Expr {
	of, short, _ := cutLast(plainName(name))
	t := c.stands(self)
	if m := c.made[t.Name].of; t.Kind == core.Named && m != nil && strings.TrimSuffix(m.name, stored) == strings.TrimSuffix(c.made[self.Name].of.name, stored) {
		if c.defs[m.name+"."+name[len(of)+1:]] == nil {
			core.Fail(pos, "type", "%s stands for %s in promises too, so it says what it gives: write return, and not only ensure", strings.ReplaceAll(name, stored, ""), signs[short])
		}
		return nil
	}
	e := node(operations[short].kind, pos)
	if signs[short] == "/" {
		e.Name = "/"
	}
	for _, p := range params {
		x := node(core.Var, pos)
		x.Name = p.Name
		e.Args = append(e.Args, x)
	}
	return e
}

// adoptOperator checks the method that a type has for an operator, or for
// another interface that leaves types open.
func (c *checker) adoptOperator(f *core.Fn, t *fnDecl, of *interfaceDecl, p *fnDecl) {
	name := strings.ReplaceAll(t.Name, stored, "")
	if len(f.Params) != len(p.Params) || f.Params[0].Name != "self" || (f.Result.Kind == core.Unit) != (p.Result.Kind == core.Unit) || len(t.params) != len(c.types[f.Self].params) {
		core.Fail(t.Pos, "signature", "%s needs the parameters and the result that %s gives it", name, of.name)
	}
	c.onlyReads(f, t)
}

// onlyReads refuses a method that changes or takes what it is given.
func (c *checker) onlyReads(f *core.Fn, t *fnDecl) {
	for _, q := range f.Params {
		if q.Mode == core.MutRef || q.Ghost || q.Mode == core.Own && c.owns(q.Type) {
			core.Fail(t.Pos, "signature", "%s only reads what it is given, so %s has no mut, move or ghost", strings.ReplaceAll(t.Name, stored, ""), q.Name)
		}
	}
}

// adoptSign makes a method show that it does what its operator means.
func (c *checker) adoptSign(f *core.Fn, t *fnDecl, self *core.Type) {
	c.onlyReads(f, t)
	c.operators = append(c.operators, f)
	means := c.settles(t.Pos, t.Name, self, f.Params)
	if means == nil {
		return
	}
	result := node(core.Var, t.Pos)
	result.Name = "result"
	called := c.called
	want := &core.Fn{Pos: t.Pos, Name: f.Name, Params: f.Params, Result: f.Result}
	c.contract(want, &fnDecl{decl: t.decl, Fn: &core.Fn{Ensures: []*core.Expr{node(core.Eq, t.Pos, result, means)}}})
	f.Ensures = append(f.Ensures, want.Ensures...)
	c.called = append(called, c.called...)
}

// adoptSignOf does the same for what promises know of the method.
func (c *checker) adoptSignOf(d *core.Def, t *defDecl, self *core.Type) {
	means := c.settles(t.Pos, t.Name, self, d.Params)
	if means == nil {
		return
	}
	result := node(core.Var, t.Pos)
	result.Name = d.ResultName
	c.begin(append(slices.Clone(d.Params), core.Param{Name: d.ResultName, Type: d.Result}), d.Pos)
	d.Checks = append(d.Checks, c.ghost(node(core.Eq, t.Pos, result, means), boolean))
	c.calls[d.Name] = append(c.calls[d.Name], c.called...)
	c.promised[d.Name] = append(c.promised[d.Name], c.called...)
}

// ordered lets a type that stands for whole numbers implement Ordered: what
// its values stand for says which comes first.
func (m *module) ordered(d *typeDecl, alias *core.Type) *defDecl {
	if alias == nil || !alias.IsInt() {
		return nil
	}
	self := named(d.Name)
	first, second := node(core.Var, d.Pos), node(core.Var, d.Pos)
	first.Name, second.Name = "self", "b"
	return &defDecl{decl: decl{mod: m, pos: d.Pos}, promised: true, Def: &core.Def{Pos: d.Pos, Name: d.Name + "." + comes, Ghost: true,
		Params: []core.Param{{Name: "self", Type: self}, {Name: "b", Type: self}}, Result: boolean, ResultName: "result", Body: node(core.Lt, d.Pos, first, second)}}
}

// quiet requires that operators do nothing but compute.
func (c *checker) quiet() {
	for _, f := range c.operators {
		if !c.prog.Sure(f) || c.prog.Varies(f) || f.Acts == core.DoesAct {
			core.Fail(f.Pos, "effect", "%s is there for %s, so it only computes: it cannot use the system, a channel or an Atomic", strings.ReplaceAll(f.Name, stored, ""), signs[plainName(f.Name[strings.LastIndexByte(f.Name, '.')+1:])])
		}
	}
}
