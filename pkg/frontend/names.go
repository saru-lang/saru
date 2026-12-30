package frontend

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// typeEntry joins what the spec and the implementation declare of one type.
type typeEntry struct {
	name    string
	params  []typeParam
	logic   *typeDecl
	machine *typeDecl
	// also has what modules of the library say beside the declaration.
	also []*typeDecl
	// nameless says that this is the record of a nameless function. Its first
	// type parameters are those that it takes, and then the one that it gives.
	// means is, for code that runs, the one that specifications have.
	nameless bool
	takes    int
	means    *typeEntry
	kept     bool   // whether it owns what it reads
	moves    []bool // as in its signature
	unlike   int    // what the checker found of it: 1 no, or not yet, and 2 yes
}

// made says which declaration and arguments an instance of a type came from.
type made struct {
	of   *typeEntry
	args []*core.Type
}

type variantRef struct {
	of *typeEntry
	at int
}

// context is where names are looked up: a module, and what its type
// parameters stand for at the moment.
type context struct {
	mod  *module
	args map[string]*core.Type
	// params are those that args are for, of which some say Clone.
	params []typeParam
}

func inside(m *module, params []typeParam, args []*core.Type) context {
	return context{m, bindings(params, args), params}
}

// builtinTypes are the types that the language has by itself. Their methods
// have the same name in every module. The compiler calls an f64 float, and an int
// that is stored i64, as proofs that were kept do.
var builtinTypes = map[string]*core.Type{
	"int": integer, "bool": boolean, "f64": float, "float": float, "bytes": ownBytes,
	"i64": word64, "u64": long, "u8": octet, "u16": {Kind: core.U16}, "u32": {Kind: core.U32},
}

// methodsOf gives the name that the methods of a type of the language itself
// go by, in specs or in code that runs.
func methodsOf(t *core.Type, machine bool) string {
	for _, n := range []string{"bool", "float", "bytes", "int", "i64", "u64", "u8", "u16", "u32"} {
		of := builtinTypes[n]
		if !machine {
			of = of.Logic()
		} else if t.Kind == core.Slice {
			t = &core.Type{Kind: core.Vec, Elem: t.Elem}
		}
		if core.Same(of, t) {
			return n
		}
	}
	return ""
}

// entry finds the declaration that says what a type implements.
func (c *checker) entry(t *core.Type) *typeEntry {
	if t.Kind == core.Named {
		return c.made[t.Name].of
	}
	return c.types[methodsOf(t, true)]
}

// std says whether a module belongs to the standard library.
func (m *module) std() bool { return m.pkg == nil || m.pkg.Std }

func (m *module) full(name string) string {
	of, rest, _ := strings.Cut(name, ".")
	if other := m.seen[of]; other != nil && rest != "" {
		return other.full(rest) // a method that this module gives a type of that one
	}
	if plain := strings.TrimSuffix(of, stored); m.hasOwn(plain) {
		return "sorted." + name // so that it is another name than that of the language in this module too
	}
	if m.path == operatorsPath && builtinTypes[of] == nil && !owned[of] && !textTypes[of] {
		return inner + name
	}
	if m.path == "" || of == listWord || builtinTypes[of] != nil || owned[of] || textTypes[of] || tableOf(of) != "" || strings.HasPrefix(name, "fn(") || strings.HasPrefix(name, hidden("")) {
		return name
	}
	return m.prefix + "." + name
}

// behind says that a value stands ahead of the module that a call or a field means, as a parameter path does
// ahead of std::path in path.join(path, name).
func (c *checker) behind(e *core.Expr) string {
	r := e.Args[0]
	if r.Kind != core.Var {
		return ""
	}
	of := plain(r.Name)
	m := c.at.mod.seen[of]
	if m == nil {
		return ""
	}
	if full := m.full(e.Name); c.fns[full] == nil && c.defs[full] == nil && c.variants[full] == (variantRef{}) {
		return ""
	}
	return "; " + of + " is a value here, which stands ahead of the module " + usePath(m.path) + ", so give the value another name"
}

// absolute gives the full name of what a name in the program text means. Names
// of a module and names of a type are both written with a dot.
func (c *checker) absolute(name string) string {
	if of, rest, ok := strings.Cut(name, "."); ok {
		if m, ok := c.at.mod.seen[of]; ok {
			c.shown(m, rest)
			return m.full(rest)
		}
	}
	if of, rest, ok := strings.Cut(name, "."); ok && textTypes[of] {
		if m := c.mods[stringPath]; m != nil && !m.open[name] {
			if home := c.homeWith(of, rest); home != nil && !m.open[rest] {
				m = home // a law of char, which the module that declares char does not have
			}
			c.shown(m, rest)
			return m.full(rest)
		}
		return name
	}
	if of, rest, ok := strings.Cut(name, "."); ok {
		if m := c.homeWith(of, rest); m != nil {
			c.shown(m, rest)
			return m.full(rest)
		}
	}
	if path := tables[tableOf(name)]; path != "" && !c.at.mod.hasOwn(tableOf(name)) {
		if m := c.mods[path]; m != nil && strings.Contains(name, ".") {
			_, rest, _ := strings.Cut(name, ".")
			if _, own := m.open[name]; !own && m.open[rest] {
				return m.full(rest) // Map.Entry, or the law Map.putGives
			}
			c.shown(m, name)
		}
		return name
	}
	if m := c.at.mod.ofLanguage(name); m != nil && !capital(name) {
		return m.full(name)
	}
	c.promise(name)
	return c.at.mod.full(name)
}

// called gives a module as a message names it.
func (m *module) called() string {
	if HomeAt(m.path) != "" {
		return usePath(m.path)
	}
	return m.prefix
}

// shown refuses a name of another module that is not among its promises. What the compiler
// writes for a type may use all that the module of the interface has, so nobody else has to
// see what is only there for that.
func (c *checker) shown(m *module, name string) {
	if name = strings.Replace(name, stored, "", 1); m != c.at.mod && !m.open[name] && c.here.Made == 0 {
		if _, known := m.open[name]; known {
			core.Fail(c.here, "private", "only the module %s can use %s; it has no pub", m.called(), name)
		}
		core.Fail(c.here, "private", "%s of the module %s does not declare %s, so other modules cannot use it%s", specFile, m.called(), name, m.now(name))
	}
}

// callable refuses, in code, a function of another module that is only there for
// promises and proofs.
func (c *checker) callable(m *module, name string) {
	if name = strings.Replace(name, stored, "", 1); m != c.at.mod && !m.runs[name] && c.here.Made == 0 {
		core.Fail(c.here, "private", "%s of the module %s is for promises and proofs; code can call it once that module says pub impl %s", name, m.called(), name)
	}
}

// offered refuses a method that neither the module of its type promises nor
// an interface of that type, and in code one that is only there for promises and
// proofs.
func (c *checker) offered(pos core.Pos, t *core.Type, method string, code bool) {
	e := c.entry(t)
	if e == nil || e.nameless || t.Kind != core.Named || c.prog.Type(t.Name).Opaque {
		return
	}
	asked := false
	c.promisesOfAll(e, func(of *interfaceDecl) {
		asked = asked || slices.ContainsFunc(of.fns, func(f *fnDecl) bool { return f.Name == plainName(method) }) ||
			slices.ContainsFunc(of.defs, func(d *defDecl) bool { return d.Name == method })
	})
	d := e.machine
	if d == nil {
		d = e.logic
	}
	if c.here = pos; !asked {
		c.shown(d.mod, d.Name+"."+method)
		if code {
			c.callable(d.mod, d.Name+"."+method)
		}
	}
}

// full gives the full name that a call has.
func (c *checker) full(e *core.Expr) string {
	if e.Index == spelled {
		return e.Name
	}
	c.here = e.Pos
	return c.absolute(e.Name)
}

// promise refuses, in the file with the promises, a name of another file.
func (c *checker) promise(name string) {
	if !promising(c.here) {
		return
	}
	m := c.at.mod
	first, _, _ := strings.Cut(name, ".")
	if _, ok := m.open[first]; !ok && m.declares(first) {
		core.Fail(c.here, "weakened-spec", "a promise cannot use %s, which another file than %s declares", name, specFile)
	}
}

func (m *module) declares(name string) bool {
	is := func(n string) bool { return strings.Replace(n, stored, "", 1) == name }
	return m.consts[name] != nil || slices.ContainsFunc(m.fns, func(f *fnDecl) bool { return is(f.Name) }) ||
		slices.ContainsFunc(m.logic, func(d *typeDecl) bool { return is(d.Name) }) ||
		slices.ContainsFunc(m.machine, func(d *typeDecl) bool { return is(d.Name) }) ||
		slices.ContainsFunc(m.interfaces, func(d *interfaceDecl) bool { return d.name == name })
}

func (c *checker) in(at context, run func()) {
	outer := c.at
	c.at = at
	defer func() { c.at = outer }()
	run()
}

// resolve gives a type written in the program text its meaning.
func (c *checker) resolve(pos core.Pos, t *core.Type, machine bool) *core.Type {
	if t.Kind == core.Lent {
		return c.lent(c.resolve(pos, t.Elem, machine), machine)
	}
	if t.Elem != nil {
		return &core.Type{Kind: t.Kind, Elem: c.resolve(pos, t.Elem, machine)}
	}
	if t.Kind != core.Named {
		return t
	}
	if b := builtinTypes[t.Name]; b != nil {
		if !machine {
			b = b.Logic()
		}
		return b
	}
	if a := c.at.args[t.Name]; a != nil {
		if !machine {
			a = a.Logic()
		}
		if a.IsView() && !a.Given {
			a = &core.Type{Kind: a.Kind, Elem: a.Elem, Given: true}
		}
		return a
	}
	if t.Name == functionWord {
		return c.functionType(pos, t, machine)
	}
	c.here = pos
	name := c.absolute(t.Name)
	e := c.types[name]
	if s := c.types[name+stored]; s != nil && machine {
		e = s
	}
	if of := c.interfaces[name]; e == nil && of != nil {
		return c.mixed(pos, of)
	}
	if e == nil && operatorNames[t.Name] && capital(t.Name) {
		core.Fail(pos, "type", "%s says what an operator does for values of one type, so it cannot be the type of a value; write a type parameter, as in [T: %s]", t.Name, t.Name)
	}
	if e == nil && t.Name == coroutineType {
		return c.coroutine(pos, t, machine)
	}
	if e == nil && (t.Name == senderType || t.Name == receiverType) {
		return c.end(pos, t, machine)
	}
	if e == nil && t.Name == atomicType {
		return c.atomic(pos, t, machine)
	}
	if way := c.ofItsType(t.Name); e == nil && way != "" {
		words, _ := c.homesWith(t.Name)
		if len(words) > 1 {
			core.Fail(pos, "unknown-type", "there is no type named %s%s", t.Name, way)
		}
		c.notes(pos, "unknown-type", "there is no type named %s%s", t.Name, way)
		of := *t
		of.Name = words[0] + "." + t.Name
		return c.resolve(pos, &of, machine)
	}
	if e == nil {
		of, short, _ := strings.Cut(t.Name, ".")
		core.Fail(pos, "unknown-type", "there is no type named %s%s", t.Name, foreign[t.Name]+languageNow(t.Name)+c.nowIn(of, short))
	}
	args := make([]*core.Type, len(t.Args))
	for i, a := range t.Args {
		args[i] = c.resolve(pos, a, machine)
	}
	if d := e.logic; d != nil && d.alias != nil {
		if len(args) != len(d.params) {
			core.Fail(pos, "type", "%s takes %d type arguments, found %d", e.name, len(d.params), len(args))
		}
		if c.depth++; c.depth > 100 {
			core.Fail(d.pos, "type", "%s stands for itself", e.name)
		}
		defer func() { c.depth-- }()
		var out *core.Type
		c.in(inside(d.mod, d.params, args), func() {
			of := d.alias
			if !machine {
				of = meant(of)
			}
			out = c.resolve(pos, of, machine)
		})
		return out
	}
	return c.instance(pos, e, args, machine)
}

// lent gives the type of a view of a value of type t. What holds no memory is
// copied as fast as looked at, and proofs know nothing of views.
func (c *checker) lent(t *core.Type, machine bool) *core.Type {
	switch {
	case !machine:
		return t
	case t.Kind == core.Vec:
		return &core.Type{Kind: core.Slice, Elem: t.Elem}
	case t.Kind == core.Named:
		return &core.Type{Kind: core.Lent, Elem: t}
	}
	return t
}

// unnamed gives what a type stands for if it is another name, with its type
// arguments in place.
func (c *checker) unnamed(at context, t *core.Type) *core.Type {
	var e *typeEntry
	c.here = core.Pos{} // nothing written here is looked up
	c.in(at, func() { e = c.types[c.absolute(t.Name)] })
	if e == nil || e.logic == nil || e.logic.alias == nil || len(e.logic.params) != len(t.Args) {
		return t
	}
	by := map[string]*core.Type{}
	for i, p := range e.logic.params {
		by[p.name] = t.Args[i]
	}
	var put func(t *core.Type) *core.Type
	put = func(t *core.Type) *core.Type {
		if t == nil {
			return nil
		}
		if x := by[t.Name]; x != nil && t.Kind == core.Named {
			return x
		}
		out := *t
		out.Elem, out.Args = put(t.Elem), nil
		for _, a := range t.Args {
			out.Args = append(out.Args, put(a))
		}
		return &out
	}
	return put(e.logic.alias)
}

func instanceName(base string, args []*core.Type) string {
	if len(args) == 0 {
		return base
	}
	names := make([]string, len(args))
	for i, a := range args {
		if names[i] = a.String(); a.Octet {
			names[i] = octetName
		}
	}
	return base + "[" + strings.Join(names, ", ") + "]"
}

// instance gives a declared type for particular arguments.
func (c *checker) instance(pos core.Pos, e *typeEntry, args []*core.Type, machine bool) *core.Type {
	if len(args) != len(e.params) {
		core.Fail(pos, "type", "%s takes %d type arguments, found %d", e.name, len(e.params), len(args))
	}
	noCoroutines(pos, args)
	args = c.unmarkedOf(e, args)
	if machine && e.machine == nil {
		core.Fail(pos, "unknown-type", "nothing says how %s is stored, because it or a part of it has no impl that says so", e.name)
	}
	t := &core.Type{Kind: core.Named, Name: instanceName(e.name, args), Args: args}
	logic := make([]*core.Type, len(args))
	for i, a := range args {
		logic[i] = a.Logic()
	}
	logic = c.unmarkedOf(e, logic)
	if machine {
		c.clonesOf(pos, e.name, e.params, args)
	}
	if spec := instanceName(e.name, logic); spec != t.Name {
		t.Spec = spec
		c.instance(pos, e, logic, false)
	}
	if c.prog.Type(t.Name) != nil {
		return t
	}
	if len(t.Name) > longest+longest/5 { // a function that needs it is named first
		c.grows = true
		core.Fail(pos, "type", "%s needs itself for ever larger types", e.name)
	}
	c.made[t.Name] = made{e, args}
	d := &core.TypeDecl{Name: t.Name, Shared: e.name == sharedType}
	if d.Shared && machine {
		c.shared(pos, args[0])
	}
	c.prog.AddType(d)
	from := e.logic
	if from == nil {
		from = e.machine
	}
	d.Pos, d.Struct = from.Pos, from.Struct
	c.bounds(pos, e.params, args, context{mod: from.mod})
	if e.logic != nil && len(e.logic.Meant) > 0 && t.Spec == "" {
		c.later(func() { c.meantFacts(e, d, t, args) })
	}
	kept := e.machine != nil
	for _, a := range args {
		kept = kept && !mathematical(a)
	}
	if kept {
		c.in(inside(e.machine.mod, e.params, args), func() {
			d.Machine = c.fields(e.machine, e.machine.Machine, true)
		})
	}
	if e.logic != nil {
		c.in(inside(e.logic.mod, e.params, logic), func() {
			d.Logic = c.fields(e.logic, e.logic.Logic, false)
		})
	}
	if e.machine != nil {
		c.in(inside(e.machine.mod, e.params, args), func() {
			shape := c.fields(e.machine, e.machine.Machine, true)
			for i := range shape {
				for k := range shape[i].Fields {
					f := &shape[i].Fields[k]
					f.Type = f.Type.Logic()
				}
			}
			if e.logic == nil {
				d.Logic = shape
			} else if e.logic.Struct != e.machine.Struct || !sameShape(d.Logic, shape) {
				core.Fail(e.machine.Pos, "type", "%s must have the cases and fields that its type gives it", e.name)
			} else if e.machine.Model == nil {
				for i, v := range shape {
					for k, f := range v.Fields {
						if f.Ghost && !d.Logic[i].Fields[k].Ghost {
							unheld(e.machine.Pos, f.Name, e.name)
						}
					}
				}
			}
		})
		if m := c.methodOf(e, dropping); m != nil && !slices.ContainsFunc(args, c.onlySaid) {
			d.Drop = c.fnName(m, args)
			c.later(func() { c.fn(m, args) })
		}
		if len(e.machine.Always) > 0 || e.machine.Model != nil {
			c.later(func() { c.selfFacts(e, d, t, args) })
		}
	}
	return t
}

// selfFacts checks the always and model clauses of an impl.
func (c *checker) selfFacts(e *typeEntry, d *core.TypeDecl, t *core.Type, args []*core.Type) {
	if c.grows {
		return // there are hundreds, and the last of them has no fields
	}
	c.in(inside(e.machine.mod, e.params, args), func() {
		c.begin([]core.Param{{Name: "self", Type: t.Logic()}}, d.Pos)
		c.owner = e.name
		for _, x := range e.machine.Always {
			d.Always = append(d.Always, c.ghost(duplicate(x), boolean))
		}
		if e.machine.Model != nil {
			d.Model = c.standsFor(made{e, args}, d, t.Logic())
		}
	})
}

// meantFacts checks what a file with promises says of all values of a type that is stored in another
// way.
func (c *checker) meantFacts(e *typeEntry, d *core.TypeDecl, t *core.Type, args []*core.Type) {
	if c.grows {
		return
	}
	c.in(inside(e.logic.mod, e.params, args), func() {
		c.begin([]core.Param{{Name: "self", Type: t}}, d.Pos)
		c.owner = e.name
		for _, x := range e.logic.Meant {
			d.Meant = append(d.Meant, c.ghost(duplicate(x), boolean))
		}
	})
}

// onlySaid says whether t is what specifications use for values that are stored
// as another type. No value of it is ever given up.
func (c *checker) onlySaid(t *core.Type) bool {
	if t.Elem != nil && c.onlySaid(t.Elem) || slices.ContainsFunc(t.Args, c.onlySaid) {
		return true
	}
	of := c.made[t.Name].of
	return t.Kind == core.Named && of != nil && c.types[of.name+stored] != nil
}

// mathematical says whether t is a type that only specifications have.
func mathematical(t *core.Type) bool {
	return t.Kind == core.Int || t.Kind == core.List || (t.IsEnd() || t.Kind == core.Atomic) && mathematical(t.Elem) || t.Spec == "" && slices.ContainsFunc(t.Args, mathematical)
}

func (c *checker) fields(d *typeDecl, vs []core.Variant, machine bool) []core.Variant {
	out := make([]core.Variant, len(vs))
	for i, v := range vs {
		out[i] = core.Variant{Name: d.mod.full(v.Name)}
		for _, f := range v.Fields {
			f.Type = c.resolve(d.Pos, f.Type, machine && !f.Ghost)
			if f.Ghost {
				f.Type = f.Type.Logic()
			}
			noCoroutines(d.Pos, []*core.Type{f.Type})
			if e := c.types[d.Name]; machine && e != nil && e.nameless && !e.kept {
				// It holds no values of its own, but looks at those of others.
				if f.Type.Kind == core.Named {
					f.Mode = core.Ref
				} else if f.Type.Kind == core.Vec {
					f.Type = &core.Type{Kind: core.Slice, Elem: f.Type.Elem}
				}
			}
			out[i].Fields = append(out[i].Fields, f)
		}
	}
	return out
}

func sameShape(a, b []core.Variant) bool {
	return slices.EqualFunc(a, b, func(v, w core.Variant) bool {
		return v.Name == w.Name && slices.EqualFunc(v.Fields, w.Fields, func(f, g core.Param) bool {
			return f.Name == g.Name && core.Same(f.Type, g.Type)
		})
	})
}

func bindings(params []typeParam, args []*core.Type) map[string]*core.Type {
	out := map[string]*core.Type{}
	for i, p := range params {
		out[p.name] = args[i]
	}
	return out
}

// provides says whether an impl implements any interface.
func (c *checker) provides(t *core.Type) bool {
	e := c.entry(t)
	return e != nil && e.machine != nil && len(e.machine.implements) > 0
}

// bounds requires each argument to implement the interface its parameter asks for.
func (c *checker) bounds(pos core.Pos, params []typeParam, args []*core.Type, at context) {
	for i, p := range params {
		if p.sig != nil {
			in := inside(at.mod, params[:i], args[:i])
			s, want := c.function(args[i]), c.means(p.sig, in, true)
			if s == nil || !c.serves(s, want) {
				core.Fail(pos, "type", "expected %s, found %s", want, args[i])
			}
			continue
		}
		if p.bound == nil {
			continue
		}
		c.in(at, func() {
			want, arg := c.interfaceOf(p.bound), args[i]
			if arg.Octet {
				arg = octet // or a list of it would have the methods of a list
			}
			if want.open() {
				core.Fail(p.bound.pos, "type", "%s leaves types open, so nothing is known of a %s by it; declare an interface with the method that is needed, as fn plus(self, b: Self) -> Self", want.name, p.name)
			}
			if d := c.prog.Type(arg.Name); arg.Kind == core.Named && d != nil && d.Opaque {
				if c.opaque[arg.Name] == want {
					return
				}
			} else if e := c.entry(arg); e != nil && e.machine != nil {
				for _, n := range e.machine.implements {
					ok := false
					c.in(context{mod: e.machine.mod}, func() { ok = c.interfaceOf(&n) == want })
					if ok {
						return
					}
				}
			}
			if d, inner := c.lends(arg, want); d != nil {
				c.bounds(pos, d.params, inner, context{mod: d.mod})
				return
			}
			if !c.speaksOf(arg, want) {
				if args[i].Octet {
					core.Fail(pos, "type", "bytes stand for a list here, and their elements do not implement %s", want.name)
				}
				advice := ""
				if want.by != nil && isBytes(arg) && c.asksOf(want).form.onlyText() {
					advice = "; " + insteadOfBytes
				}
				core.Fail(pos, "type", "%s does not implement %s%s", arg, want.name, advice)
			}
		})
	}
}

// speaksOf says that promises can use a type as one that implements an interface. They
// need only the meaning of its methods, but methods with the right names are not enough:
// what is proved for every T rests on what the interface says of them, and only a type
// that says that it implements it was asked to show that.
func (c *checker) speaksOf(t *core.Type, want *interfaceDecl) bool {
	name := methodsOf(t, false)
	if e := c.made[t.Name].of; name == "" && e != nil {
		name = e.name
	}
	return name != "" && (mathematical(t) || t.Spec == "") && c.claims(t, want) &&
		!slices.ContainsFunc(want.defs, func(d *defDecl) bool { return c.defs[name+"."+d.Name] == nil })
}

// claims says that a type itself says that it implements an interface. An int of
// promises stands for the one that code has.
func (c *checker) claims(t *core.Type, want *interfaceDecl) (ok bool) {
	e := c.made[t.Name].of
	if t.Kind == core.Int {
		e = c.types["i64"]
	} else if name := methodsOf(t, false); name != "" {
		e = c.types[name]
	}
	if e != nil && e.machine == nil && e.logic == nil {
		return false
	}
	c.promises(e, func(of *interfaceDecl) { ok = ok || of == want })
	return ok
}

func (c *checker) interfaceOf(n *token) *interfaceDecl {
	c.here = n.pos
	if m := c.at.mod.ofLanguage(n.text); m != nil {
		return c.interfaces[m.full(n.text)]
	}
	d := c.interfaces[c.absolute(n.text)]
	if d == nil && operatorNames[n.text] && !c.at.mod.std() {
		core.Fail(n.pos, "unknown-type", "%s is a type of this module and no interface; for that of the language, write use std::builtin::operators as operators and operators.%s", n.text, n.text)
	}
	if d == nil {
		core.Fail(n.pos, "unknown-type", "there is no interface named %s", n.text)
	}
	return d
}

// anyTypes stands in for the type parameters of a declaration, so that it can
// be checked for all types at once.
func (c *checker) anyTypes(params []typeParam, at context) []*core.Type {
	out := make([]*core.Type, len(params))
	for i, p := range params {
		if p.sig != nil {
			out[i] = c.anyFunction(p, inside(at.mod, params[:i], out[:i]))
			continue
		}
		name := p.name
		var bound *interfaceDecl
		if p.bound != nil {
			c.in(at, func() { bound = c.interfaceOf(p.bound) })
			name += ": " + bound.mod.full(bound.name)
		} else if c.types[name] != nil {
			name += ": any type" // the program has declared one of that name
		}
		if c.prog.Type(name) == nil {
			c.prog.AddType(&core.TypeDecl{Name: name, Opaque: true, Owned: bound != nil})
			c.opaque[name] = bound
			c.promisedFn(named(name), core.GivenUp)
		}
		out[i] = &core.Type{Kind: core.Named, Name: name}
	}
	return out
}

// unify finds what the type parameters in t must be for t to mean found.
func (c *checker) unify(at context, t, found *core.Type, solved map[string]*core.Type) {
	if found == nil {
		return
	}
	if t.Kind == core.Named {
		if old, ok := solved[t.Name]; ok {
			if old == nil {
				solved[t.Name] = found
			}
			return
		}
		if u := c.unnamed(at, t); u != t && !c.storesAs(at, t, seenAs(found)) {
			c.unify(at, u, found, solved)
			return
		}
		if found.Kind == core.Lent {
			found = found.Elem
		}
		if s := c.function(found); t.Name == functionWord && s != nil {
			c.alike(at, signatureOf(t.Args), s, solved)
			return
		}
		m := c.made[found.Name]
		if found.Kind == core.Named && len(t.Args) == len(m.args) {
			for i := range t.Args {
				c.unify(at, t.Args[i], m.args[i], solved)
			}
		}
		return
	}
	if t.Kind == core.Lent && found.Kind != core.Lent {
		if found.Kind == core.Slice {
			found = &core.Type{Kind: core.Vec, Elem: found.Elem}
		}
		c.unify(at, t.Elem, found, solved)
		return
	}
	if t.Elem != nil && found.Elem != nil {
		c.unifyElement(t, found, solved, func() { c.unify(at, t.Elem, found.Elem, solved) })
	}
}

// storesAs says that found is how a value of type t, which is another name, is stored.
func (c *checker) storesAs(at context, t, found *core.Type) (is bool) {
	if m := c.made[found.Name]; found.Kind == core.Named && m.of != nil {
		c.in(at, func() { is = m.of.name == c.absolute(t.Name)+stored })
	}
	return is
}

// solve finds the type arguments of a call: those written, then what the
// arguments and the wanted result make of the rest.
func (c *checker) solve(e *core.Expr, d decl, given []*core.Type, ps []core.Param, args []*core.Expr, result, want *core.Type, machine bool) []*core.Type {
	if len(d.params) == 0 {
		return nil
	}
	at := context{mod: d.mod}
	solved := map[string]*core.Type{}
	for _, p := range d.params {
		solved[p.name] = nil
	}
	for i, t := range given {
		if i == len(d.params) {
			core.Fail(e.Pos, "type", "%s takes %d type arguments", e.Name, len(d.params))
		}
		solved[d.params[i].name] = t
	}
	written := maps.Clone(solved)
	open := func() bool { return slices.Contains(slices.Collect(maps.Values(solved)), nil) }
	// What implements an interface is the impl, not what it stands for.
	bound := func(q typeParam) bool { return q.bound != nil }
	var speaks func(t *core.Type) bool // of a type that implements one
	speaks = func(t *core.Type) bool {
		return t != nil && (slices.ContainsFunc(d.params, func(q typeParam) bool { return bound(q) && q.name == t.Name }) || speaks(t.Elem) || slices.ContainsFunc(t.Args, speaks))
	}
	guess := func(i int) *core.Type {
		if ps[i].Type.IsSeq() && c.wording(args[i], machine) {
			return c.listedText(args[i], nil, machine)
		}
		arg := args[i]
		if machine && ps[i].Ghost {
			arg = asNow(arg)
		}
		t := c.guess(arg, machine)
		if b := c.scope[arg.Name]; t == nil && machine && ps[i].Ghost && arg.Kind == core.Var && b != nil {
			t = b.typ // code cannot read it, and it has the type all the same
		}
		if t == nil || machine || ps[i].Name == "self" {
			return t
		}
		m := c.made[t.Name].of
		if p := ps[i].Type; !speaks(p) || t.Kind == core.Named && m != nil && m.machine != nil && m.machine.Model != nil && (p.Elem != nil || len(p.Args) > 0 || !c.provides(t)) {
			t = c.stands(t)
		}
		return t
	}
	for _, literals := range []bool{false, true} {
		for i, p := range ps {
			if !open() || i >= len(args) {
				break
			}
			if args[i].Kind == core.Lambda {
				continue
			}
			if (args[i].Kind == core.Num || c.wording(args[i], machine) || !machine && handmade(args[i])) == literals {
				c.unify(at, p.Type, guess(i), solved)
			}
		}
		if open() && want != nil && result != nil {
			c.unify(at, result, want, solved)
		}
	}
	if machine {
		c.widen(at, d, ps, result, want, solved)
	}
	for i := range given { // no list changes what the text says
		solved[d.params[i].name] = written[d.params[i].name]
	}
	c.functions(e, d, ps, args, solved, machine)
	out := make([]*core.Type, len(d.params))
	for i, p := range d.params {
		if t := solved[p.name]; t != nil && !machine && !bound(p) && i >= len(given) {
			solved[p.name] = c.stands(t)
		} else if t != nil && !machine && p.bound != nil {
			// One type for all values that stand for the same.
			c.in(at, func() {
				if s, want := c.stands(t), c.interfaceOf(p.bound); c.claims(s, want) && c.speaksOf(s, want) {
					solved[p.name] = s
				}
			})
		}
		if out[i] = solved[p.name]; out[i] == nil {
			if machine {
				c.unowned(args)
			}
			if owned[e.Name] {
				core.Fail(e.Pos, "type", "the type %s of %s is not known here; give the value a name with its type, as in x: Option[int] = None", p.name, e.Name)
			}
			core.Fail(e.Pos, "type", "the type %s of %s is not known here; write it in brackets", p.name, e.Name)
		}
	}
	c.caller = e.Pos
	return out
}

// widen has a type parameter stand for the wider number that the result needs, where a
// narrower one was given only as a value by itself: a List[u64] of twice(xs[0]) for
// fn twice[T](x: T) -> List[T] holds a u64 also where xs[0] is a u8.
func (c *checker) widen(at context, d decl, ps []core.Param, result, want *core.Type, solved map[string]*core.Type) {
	if want == nil || result == nil {
		return
	}
	wanted := map[string]*core.Type{}
	for _, p := range d.params {
		wanted[p.name] = nil
	}
	c.unify(at, result, want, wanted)
	for _, p := range d.params {
		t, by := wanted[p.name], solved[p.name]
		if t == nil || by == nil || !t.IsInt() || !by.IsInt() || core.Same(t, by) || result.Name == p.name {
			continue
		}
		// In a list or a function, its size counts.
		if slices.ContainsFunc(ps, func(q core.Param) bool { return q.Type.Name != p.name && speaks(q.Type, p.name) }) ||
			slices.ContainsFunc(d.params, func(q typeParam) bool {
				return q.sig != nil && (speaks(q.sig.gives, p.name) || slices.ContainsFunc(q.sig.takes, func(t *core.Type) bool { return speaks(t, p.name) }))
			}) {
			continue
		}
		solved[p.name] = t
	}
}

// longest is how many letters the name of something for particular types may have. Whatever needs
// itself for a larger type than its own would otherwise be made without an end.
const longest = 1000

// ends refuses a function that needs itself for ever larger types, at the call where they grow.
func (c *checker) ends(at core.Pos, d decl, called, name string, args []*core.Type) {
	if len(name) <= longest {
		return
	}
	if c.here != (core.Pos{}) {
		at = c.here
	}
	how := ""
	for i, q := range d.params {
		if i < len(args) {
			for _, n := range slices.Sorted(maps.Keys(c.at.args)) {
				if grown := around(args[i], c.at.args[n], n); how == "" && grown != nil && grown.Kind != core.Named {
					how = fmt.Sprintf(": this call has %s for its %s where the function around it has %s, so there is no end to what they need", grown.Shown(), q.name, n)
				} else if how == "" && grown != nil && grown.Name != n {
					how = fmt.Sprintf(": this call has %s for its %s where the function around it has %s, so there is no end to what they need", core.PlainName(strings.ReplaceAll(grown.Name, c.at.args[n].String(), n)), q.name, n)
				}
			}
		}
	}
	core.Fail(at, "type", "%s needs itself for ever larger types%s", called, how)
}

// around gives t with name in the place of the type part, or nil if that is no part of it.
func around(t, part *core.Type, name string) *core.Type {
	switch {
	case core.Same(t, part):
		return named(name)
	case t.Elem != nil:
		if of := around(t.Elem, part, name); of != nil {
			out := *t
			out.Elem = of
			return &out
		}
	case t.Kind == core.Named && slices.ContainsFunc(t.Args, func(a *core.Type) bool { return around(a, part, name) != nil }):
		return t
	}
	return nil
}

// asking gives the call that type arguments come from, for what is wrong with them, or
// at if there is none.
func (c *checker) asking(at core.Pos) core.Pos {
	pos := c.caller
	if c.caller = (core.Pos{}); pos == c.caller {
		return at
	}
	return pos
}

// guess gives the type an argument would have, or nil when it depends on what
// is wanted. It leaves no trace.
// asNow gives an expression with what its variables hold now in the place of what they held at first,
// which has the same type and which code knows.
func asNow(e *core.Expr) *core.Expr {
	out := duplicate(e)
	visit(out, func(x *core.Expr) {
		if x.Kind == core.Old {
			x.Kind = core.Var
		}
	})
	return out
}

func (c *checker) guess(e *core.Expr, machine bool) *core.Type {
	t, _ := c.attempt(duplicate(e), machine)
	return t
}

// shadow runs something that leaves no trace but the work it finds.
func (c *checker) shadow(run func()) {
	save := *c
	c.shadowed = true
	c.live = maps.Clone(c.live)
	c.scope = maps.Clone(c.scope)
	c.taken = maps.Clone(c.taken)
	locals := map[string]core.Param(nil)
	if c.fnc != nil {
		locals = maps.Clone(c.fnc.Locals)
	}
	defer func() {
		work := c.queue
		*c = save
		c.queue = work
		if c.fnc != nil {
			c.fnc.Locals = locals
		}
	}()
	run()
}

func (c *checker) attempt(x *core.Expr, machine bool) (t *core.Type, bad *core.Diagnostic) {
	defer core.Catch(&bad)
	c.shadow(func() { t = c.typeOf(x, machine) })
	return t, nil
}

func (c *checker) typeOf(x *core.Expr, machine bool) *core.Type {
	if !machine {
		return c.raw(x).Type
	}
	if x.Kind == core.Borrow {
		return c.spot(x.Args[0]).Type
	}
	if x.Kind == core.Text {
		return c.textType(x.Pos, stringType, true)
	}
	x = c.look(x)
	if b := c.byID(x.Name); x.Kind == core.Var && b != nil {
		return b.declared()
	}
	if x.Type.Kind == core.Slice && x.Kind == core.Borrow {
		return &core.Type{Kind: core.Vec, Elem: x.Type.Elem}
	}
	return x.Type
}
