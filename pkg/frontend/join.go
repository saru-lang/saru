package frontend

import (
	"fmt"
	"maps"
	"path"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// stored ends the internal name of an impl that has other fields than the
// type it stores. No program text can spell it, and no message shows it.
const stored = core.Stored

func isSpec(file string) bool { return path.Base(file) == specFile }

// promising says whether what stands at a place is part of the promises. Code
// that the compiler made for a type has the place of this type.
func promising(at core.Pos) bool { return at.Made >= 0 && isSpec(at.File) }

func cutLast(name string) (before, after string, ok bool) {
	i := strings.LastIndexByte(name, '.')
	if i < 0 {
		return name, "", false
	}
	return name[:i], name[i+1:], true
}

// join brings together what the files of a module say of one name: a type and
// its impl, a fn and its impl, a law and its proof.
func (m *module) join() {
	m.sided()
	m.export()
	m.joinTypes()
	m.joinFns()
}

// export settles which names other modules can use. The mark stands where the
// thing is: before an impl, if there is one to use, or else in the file with the
// promises.
func (m *module) export() {
	for name := range m.pubs {
		m.open[name] = true
	}
	twice := func(name, thing string) {
		if at, ok := m.pubs[name]; ok {
			core.Fail(at, "syntax", "other modules use %s as its impl has it, so pub stands there: pub impl %s", thing, name)
		}
	}
	for _, d := range m.machine {
		_, declared := m.open[d.Name]
		switch {
		case !d.stores:
		case d.public && !declared:
			core.Fail(d.Pos, "unknown-type", "pub impl %s needs a promise: declare type %s in %s", d.Name, d.Name, specFile)
		case d.public && d.bare:
			core.Fail(d.Pos, "syntax", "%s is stored as it is declared, so pub stands there: pub type %s", d.Name, d.Name)
		case d.public:
			twice(d.Name, d.Name)
			m.open[d.Name] = true
		case !d.bare:
			twice(d.Name, d.Name)
		}
	}
	for _, f := range m.contracts {
		twice(f.Name, "what "+f.Name+" does")
	}
	for _, f := range m.fns {
		if _, ok := m.pubs[f.Name]; ok && f.Extern {
			m.runs[f.Name] = true
		}
		if !f.public {
			continue
		}
		if _, declared := m.open[f.Name]; !declared && !m.promised(f) {
			core.Fail(f.Pos, "unknown-spec", "pub impl %s needs a promise: declare fn %s in %s", f.Name, f.Name, specFile)
		}
		twice(f.Name, f.Name)
		if f.Self != "" && !m.open[f.Self] {
			core.Fail(f.Pos, "private", "whoever uses %s has to know %s, so that needs pub as well", f.Name, f.Self)
		}
		m.open[f.Name], m.runs[f.Name] = true, true
	}
	for name, of := range m.cases {
		m.open[name] = m.open[of]
	}
}

// clear requires that those who call a function of the module can name all that
// they have to know: its types and what it requires.
func (m *module) clear() {
	need := func(of string, pos core.Pos, name string) {
		if public, ok := m.open[name]; ok && !public {
			core.Fail(pos, "private", "whoever uses %s has to know %s, so that needs pub as well", of, name)
		}
	}
	var types func(of string, pos core.Pos, t *core.Type)
	types = func(of string, pos core.Pos, t *core.Type) {
		if t == nil {
			return
		}
		if t.Kind == core.Named {
			need(of, pos, t.Name)
		}
		types(of, pos, t.Elem)
		for _, a := range t.Args {
			types(of, pos, a)
		}
	}
	var names func(of string, e *core.Expr)
	names = func(of string, e *core.Expr) {
		if e == nil {
			return
		}
		if e.Kind == core.Call || e.Kind == core.Var && m.made[e.Name] != nil {
			need(of, e.Pos, e.Name)
		}
		for _, a := range e.Args {
			names(of, a)
		}
		for _, a := range e.Arms {
			names(of, a.Result)
			names(of, a.Guard)
		}
	}
	check := func(of string, pos core.Pos, params []core.Param, result *core.Type, requires []*core.Expr) {
		if !m.open[of] {
			return
		}
		for _, q := range params {
			if types(of, pos, q.Type); q.Default != nil && q.Default.Index == spelled {
				_, short, _ := strings.Cut(q.Default.Name, apartBy)
				names(of, m.consts[short]) // what a parameter is if a call leaves it out
			}
		}
		types(of, pos, result)
		for _, e := range requires {
			names(of, e)
		}
	}
	for _, s := range m.specs {
		check(s.Name, s.Pos, s.Params, s.Result.Type, s.Requires)
	}
	for _, f := range m.contracts {
		check(f.Name, f.Pos, f.Params, f.Result, f.Requires)
	}
	for _, d := range m.logic {
		for _, v := range d.Logic {
			check(d.Name, d.Pos, v.Fields, nil, nil)
		}
		if d.alias != nil {
			check(d.Name, d.Pos, nil, d.alias, nil)
		}
	}
}

// aliases tells "type A = B" that names another type from a type with one case.
func (m *module) aliases() {
	names := map[string]bool{}
	for _, d := range slices.Concat(m.logic, m.machine) {
		names[d.Name] = true
	}
	other := func(d *typeDecl, vs []core.Variant) bool {
		if d.stores || d.Struct || len(vs) != 1 || len(vs[0].Fields) > 0 || !names[vs[0].Name] || vs[0].Name == d.Name {
			return false
		}
		d.alias, d.Logic, d.Machine = &core.Type{Kind: core.Named, Name: vs[0].Name}, nil, nil
		return true
	}
	for _, d := range m.logic {
		other(d, d.Logic)
	}
	m.machine = slices.DeleteFunc(m.machine, func(d *typeDecl) bool {
		if !other(d, d.Machine) {
			return false
		}
		if !d.derived {
			m.logic = append(m.logic, d)
		}
		return true
	})
}

// head writes the name of a type with its type parameters.
func (d *typeDecl) head() string {
	if len(d.params) == 0 {
		return d.Name
	}
	var names []string
	for _, q := range d.params {
		names = append(names, q.name)
	}
	return d.Name + "[" + strings.Join(names, ", ") + "]"
}

func (m *module) joinTypes() {
	m.aliases()
	types := map[string]*typeDecl{}
	for _, d := range slices.Concat(m.logic, m.machine) {
		if !d.stores {
			types[d.Name] = d // the storage that follows from a type comes last
		}
	}
	seen := map[string]bool{}
	gone := map[*typeDecl]bool{}
	for _, s := range m.machine {
		m.tried(func() {
			if !s.stores {
				return
			}
			d := types[s.Name]
			if d == nil {
				core.Fail(s.Pos, "unknown-type", "impl %s says how a type is stored, but there is no type %s", s.Name, s.Name)
			}
			if seen[s.Name] {
				core.Fail(s.Pos, "duplicate", "impl %s is declared twice", s.Name)
			}
			if len(s.params) != len(d.params) {
				core.Fail(s.Pos, "type", "an impl has the type parameters of its type: write impl %s", d.head())
			}
			sameClones(s.Pos, s.Name, s.params, d.params)
			seen[s.Name] = true
			switch {
			case s.bare && d.alias == nil:
				gone[s] = true
				d.implements, d.Always = append(d.implements, s.implements...), append(d.Always, s.Always...)
			case s.Model != nil:
				for _, f := range s.Machine[0].Fields {
					if !f.Private {
						core.Fail(s.Pos, "syntax", "%s stands for something else than it stores, so only its methods know its field %s, and that cannot have pub", s.Name, f.Name)
					}
				}
				s.implements, s.clone = append(slices.Clone(d.implements), s.implements...), d.clone
				m.apart(s)
				// What always holds of the values of the type holds of what the
				// impl stands for.
				for _, x := range d.Always {
					s.Always = append(s.Always, inPlaceOfSelf(duplicate(x), s.Model))
				}
				d.Always, d.Meant = nil, d.Always
				if d.derived {
					gone[d] = true
					for _, l := range m.logic {
						if l.Name == d.Name {
							l.implements, l.clone, l.Meant = d.implements, d.clone, d.Meant
						}
					}
				}
			case d.alias != nil:
				core.Fail(s.Pos, "syntax", "impl %s needs a line represents ... that says which value it stands for", s.Name)
			default:
				gone[d] = true
				s.implements, s.Always, s.clone = append(d.implements, s.implements...), append(d.Always, s.Always...), d.clone
				if !d.derived {
					logic := *d
					t := *d.TypeDecl
					t.Machine, t.Always = nil, nil
					for _, v := range d.Machine {
						t.Logic = append(t.Logic, core.Variant{Name: v.Name, Fields: meantFields(v.Fields)})
					}
					logic.TypeDecl = &t
					m.logic = append(m.logic, &logic)
				}
			}
		})
	}
	for _, d := range m.logic {
		if d.alias != nil && len(d.Always) > 0 {
			core.Fail(d.Pos, "unknown-type", "%s needs an impl for which its invariant holds", d.Name)
		}
		if d.alias != nil && len(d.implements) > 0 && !seen[d.Name] {
			core.Fail(d.Pos, "unknown-type", "%s needs an impl to implement %s", d.Name, d.implements[0].text)
		}
	}
	m.machine = slices.DeleteFunc(m.machine, func(d *typeDecl) bool { return gone[d] })
}

// apart gives an impl with fields of its own a name of its own, because
// specifications take its type for something else.
func (m *module) apart(s *typeDecl) {
	old := s.Name
	s.Name += stored
	s.Machine[0].Name = s.Name
	for _, f := range m.fns {
		if f.Self != old || !f.stores {
			continue
		}
		f.Self, f.Name = s.Name, s.Name+strings.TrimPrefix(f.Name, old)
		if len(f.Params) > 0 && f.Params[0].Name == "self" {
			t := *f.Params[0].Type
			t.Name = s.Name
			f.Params[0].Type = &t
		}
	}
}

// inPlaceOfSelf puts model in the place of self.
func inPlaceOfSelf(e, model *core.Expr) *core.Expr {
	if e.Kind == core.Var && e.Name == "self" {
		return duplicate(model)
	}
	for i, a := range e.Args {
		e.Args[i] = inPlaceOfSelf(a, model)
	}
	for _, a := range e.Arms {
		a.Result = inPlaceOfSelf(a.Result, model)
		if a.Guard != nil {
			a.Guard = inPlaceOfSelf(a.Guard, model)
		}
	}
	return e
}

func (m *module) joinFns() {
	specs := map[string]*specDecl{}
	for _, s := range m.specs {
		m.tried(func() {
			if specs[s.Name] != nil {
				core.Fail(s.Pos, "duplicate", "%s is declared twice", s.Name)
			}
			specs[s.Name] = s
		})
	}
	fns := map[string]*fnDecl{}
	for _, f := range m.fns {
		if !f.carries && !f.Proof {
			fns[f.Name] = f
		}
	}
	contracts := map[string]*fnDecl{}
	for _, f := range m.contracts {
		m.tried(func() {
			if contracts[f.Name] != nil || specs[f.Name] != nil {
				core.Fail(f.Pos, "duplicate", "%s is declared twice", f.Name)
			}
			contracts[f.Name] = f
		})
	}
	done := map[string]*fnDecl{}
	gone := map[*fnDecl]bool{}
	shown := map[string]bool{}
	for _, f := range m.fns {
		m.tried(func() {
			s := specs[f.Name]
			if f.Proof {
				switch law := s != nil && s.Law; {
				case law && f.lemma:
					core.Fail(f.Pos, "syntax", "%s is a law, so what shows it is a proof: write proof %s", f.Name, f.Name)
				case f.silent:
					core.Fail(f.Pos, "syntax", "lemma %s has no ensure line, so nobody learns anything from it; say there what it shows", f.Name)
				case !law && !f.lemma && f.Self == "":
					core.Fail(f.Pos, "syntax", "there is no law %s for this to prove; write lemma %s for what only other proofs use", f.Name, f.Name)
				}
				if s != nil && s.Law {
					f.implements = &token{text: f.Name, pos: f.Pos}
					shown[f.Name] = true
				}
				return
			}
			if !f.carries {
				return
			}
			of := fns[f.Name]
			if of == nil && f.Self != "" {
				of = fns[strings.Replace(f.Name, stored, "", 1)]
			}
			promise := contracts[strings.Replace(f.Name, stored, "", 1)]
			if f.echoes {
				f.echo(of)
			}
			switch {
			case promise != nil:
				f.carry(f.lentFunction(promise))
			case s != nil && !s.Law:
				f.implements = &token{text: f.Name, pos: f.Pos}
			case of != nil && of.pure != nil:
				f.adds()
				f.defined = f.lentFunction(of)
				f.Requires, f.Ensures = of.Requires, append([]*core.Expr{f.equalsTo(strings.Replace(f.Name, stored+".", ".", 1))}, f.Ensures...)
			case f.Self != "" && m.promised(f):
				// What an interface asks for says what it does.
			default:
				core.Fail(f.Pos, "unknown-spec", "impl %s carries out a fn of that name, and there is none", strings.ReplaceAll(f.Name, stored, ""))
			}
			if of != nil {
				of.lazy = true
				gone[of] = true
				if !slices.EqualFunc(of.Params, f.Params, func(p, q core.Param) bool { return p.Name == q.Name }) {
					core.Fail(f.Pos, "signature", "impl %s needs the parameters of the fn that it carries out%s", f.Name, otherName(f.Params, of.Params))
				}
			}
			// Several impls of one fn are for several types, and one may be for any.
			if old := done[f.Name]; old != nil {
				if len(old.params) == 0 && len(f.params) > 0 {
					old.Name += "'"
					done[f.Name] = f
				} else if len(f.params) > 0 {
					core.Fail(f.Pos, "duplicate", "there are two impls of %s", f.Name)
				} else {
					f.Name += "'"
				}
				return
			}
			done[f.Name] = f
		})
	}
	for _, f := range m.contracts {
		m.tried(func() {
			if Compiled(m.path) {
				return
			}
			if done[f.Name] == nil && done[strings.Replace(f.Name, ".", stored+".", 1)] == nil {
				if m.without[f.Pos] > 0 {
					alone := *f
					m.fns = append(m.fns, &alone)
					return
				}
				core.Fail(f.Pos, unimplemented, "nothing implements %s", f.Name)
			}
		})
	}
	for _, s := range m.specs {
		if s.Law && !shown[s.Name] {
			f := &core.Fn{Pos: s.Pos, Name: s.Name, Proof: true, Params: slices.Clone(s.Params), Result: nothing, Missing: true}
			m.fns = append(m.fns, &fnDecl{decl: s.decl, Fn: f, implements: &token{text: s.Name, pos: s.Pos}})
		}
		s.plain = s.Returns != nil && done[s.Name] == nil
		if m.mistakes != nil && s.Returns == nil && !s.Law && done[s.Name] == nil {
			m.mistakes.passes(&core.Diagnostic{Pos: s.Pos, Code: unimplemented, Message: "nothing implements " + s.Name})
		}
	}
	// The code of a fn that has an impl is never made; what it means stays.
	for _, f := range m.fns {
		if !gone[f] || f.implements != nil {
			continue
		}
		d := f.def()
		d.Ghost = !f.spec
		m.defs = append(m.defs, d)
	}
	m.fns = slices.DeleteFunc(m.fns, func(f *fnDecl) bool { return gone[f] })
}

// echo gives an impl without a body what the promise says as its code.
func (f *fnDecl) echo(of *fnDecl) {
	name := strings.ReplaceAll(f.Name, stored, "")
	if of == nil || !of.spec || of.pure == nil {
		core.Fail(f.Pos, "syntax", "impl %s needs a body, because no promise says what it gives", name)
	}
	if !f.public {
		core.Fail(f.Pos, "syntax", "impl %s without a body is there for code of other modules, so it has pub; the module itself can call %s without it", name, name)
	}
	f.Body, f.Decreases = repeated(of.Body), duplicates(of.Decreases)
}

// adds refuses an impl that works for fewer inputs than its promise says.
func (f *fnDecl) adds() {
	if len(f.Requires) > 0 {
		core.Fail(f.Requires[0].Pos, "weakened-spec", "%s implements a promise, so it cannot add a require", f.Name)
	}
}

// otherName says which parameter goes by another name than the promise gives it.
func otherName(given, wanted []core.Param) string {
	if len(given) != len(wanted) {
		return ""
	}
	for i, p := range given {
		if name := wanted[i].Name; p.Name != name {
			return fmt.Sprintf(": %s is called %s there", p.Name, name)
		}
	}
	return ""
}

// carry gives an impl the clauses of its promise.
func (f *fnDecl) carry(of *fnDecl) {
	f.adds()
	if len(f.params) != len(of.params) || !slices.EqualFunc(f.params, of.params, func(a, b typeParam) bool { return a.name == b.name }) ||
		!slices.EqualFunc(f.Params, of.Params, func(a, b core.Param) bool {
			return a.Name == b.Name && a.Ghost == b.Ghost && (a.Mode == core.MutRef) == (b.Mode == core.MutRef)
		}) {
		core.Fail(f.Pos, "signature", "impl %s needs the parameters of the fn that it carries out, with the same names%s", strings.ReplaceAll(f.Name, stored, ""), otherName(f.Params, of.Params))
	}
	f.contract, f.Requires, f.Ensures = of, of.Requires, append(slices.Clone(of.Ensures), f.Ensures...)
}

// promised says whether an interface may ask for a method.
func (m *module) promised(f *fnDecl) bool {
	for _, d := range slices.Concat(m.machine, m.extended) {
		if d.Name == f.Self && len(d.implements) > 0 {
			return true
		}
	}
	return false
}

// How the values of a type can be stored if its declaration is all that says so.
const (
	unstored = iota // a part of it has no impl that says how
	byParts         // like it says, but a part of it stands for something else
	asItIs          // just like it says
)

// storable finds how the values of each type without an impl are stored. If a
// part stands for something else, so does the whole: then the type gets a twin
// for code that runs, which holds the parts as they are stored. A value that
// contains others of its type holds those as the twin stores them.
func (c *checker) storable(mods []*module) {
	kinds := map[*typeEntry]int{}
	find := func(m *module, name string) (*module, *typeEntry) {
		if short, rest, ok := strings.Cut(name, "."); ok && m.seen[short] != nil {
			m, name = m.seen[short], rest
		}
		return m, c.types[m.full(name)]
	}
	state := map[*typeEntry]int{} // 1 while it is looked at, 2 if its parts say how they are stored, 3 if not
	var told func(e *typeEntry) bool
	var holds func(m *module, t *core.Type) bool
	holds = func(m *module, t *core.Type) bool {
		if t.Elem != nil {
			return holds(m, t.Elem)
		}
		if t.Kind != core.Named || builtinTypes[t.Name] != nil {
			return true
		}
		for _, a := range t.Args {
			if !holds(m, a) {
				return false
			}
		}
		of, e := find(m, t.Name)
		switch {
		case e == nil || c.types[e.name+stored] != nil:
			return true // a type parameter, or a mistake that is reported later
		case e.logic != nil && e.logic.alias != nil:
			return holds(of, e.logic.alias)
		}
		return state[e] == 1 || told(e)
	}
	told = func(e *typeEntry) bool {
		if state[e] != 0 {
			return state[e] == 2
		}
		state[e] = 1
		ok := e.machine != nil
		if ok && e.machine.derived {
			for _, v := range e.machine.Machine {
				for _, f := range v.Fields {
					ok = ok && holds(e.machine.mod, f.Type)
				}
			}
		}
		state[e] = 3
		if ok {
			state[e] = 2
		}
		return ok
	}
	inside := map[*typeEntry]bool{} // while it is looked at with other arguments
	var kind func(m *module, t *core.Type, args map[string]int) int
	whole := func(e *typeEntry, args map[string]int) int {
		out := asItIs
		for _, v := range e.machine.Machine {
			for _, f := range v.Fields {
				if !f.Ghost {
					out = min(out, kind(e.machine.mod, f.Type, args))
				}
			}
		}
		return out
	}
	kind = func(m *module, t *core.Type, args map[string]int) int {
		if t.Elem != nil {
			return kind(m, t.Elem, args)
		}
		if k, ok := args[t.Name]; ok && t.Kind == core.Named {
			return k
		}
		if t.Kind != core.Named || builtinTypes[t.Name] != nil {
			return asItIs
		}
		of, e := find(m, t.Name)
		if e == nil {
			return asItIs
		}
		given, least := map[string]int{}, asItIs
		for i, a := range t.Args {
			k := kind(m, a, args)
			if least = min(least, k); i < len(e.params) {
				given[e.params[i].name] = k
			}
		}
		switch {
		case least == unstored:
			return unstored
		case c.types[e.name+stored] != nil:
			return byParts
		case e.logic != nil && e.logic.alias != nil:
			return kind(of, e.logic.alias, given)
		case e.machine == nil:
			return unstored
		case least == asItIs:
			return kinds[e]
		case inside[e]:
			return byParts // one in itself is stored as the whole is
		}
		inside[e] = true
		defer delete(inside, e)
		return min(byParts, kinds[e], whole(e, given))
	}
	var all []*typeEntry
	for _, m := range mods {
		for _, d := range m.machine {
			e := c.types[m.full(d.Name)]
			if kinds[e] = unstored; told(e) {
				kinds[e] = asItIs
			}
			if d.derived || d.Model == nil && e.logic != nil && e.logic.alias == nil {
				all = append(all, e)
			}
		}
	}
	for again := true; again; {
		again = false
		for _, e := range all {
			if k := min(kinds[e], whole(e, nil)); k != kinds[e] {
				kinds[e], again = k, true
			}
		}
	}
	for _, e := range all {
		switch d := e.machine; kinds[e] {
		case byParts:
			c.twin(e)
		case unstored:
			if !d.derived {
				break // what it stands for has other fields, which is reported there
			}
			e.machine = nil
			d.mod.machine = slices.DeleteFunc(d.mod.machine, func(x *typeDecl) bool { return x == d })
			if len(d.implements)+len(d.Always) > 0 {
				core.Fail(d.Pos, "unknown-type", "nothing says how %s is stored, because a part of it has no impl that says so", d.Name)
			}
		}
	}
}

// twin gives a type another one for code that runs, with the same cases and
// fields, but of the types that the parts are stored as. Its values stand for
// those of the first, part by part.
func (c *checker) twin(e *typeEntry) {
	d := e.machine
	e.machine = nil
	t := *d.TypeDecl
	d.TypeDecl, d.twin = &t, e
	t.Name += stored
	t.Model = node(core.Truth, t.Pos) // standsFor makes it for each instance
	self := node(core.Var, t.Pos)
	self.Name = "self"
	for i, x := range t.Always {
		t.Always[i] = inPlaceOfSelf(duplicate(x), node(core.Model, x.Pos, self))
	}
	by := &typeEntry{name: e.name + stored, params: e.params, machine: d}
	c.types[by.name] = by
	for i, v := range t.Machine {
		c.variants[d.mod.full(v.Name)+stored] = variantRef{by, i}
	}
}

// standsFor gives what a value of the type d stands for.
func (c *checker) standsFor(m made, d *core.TypeDecl, t *core.Type) *core.Expr {
	of := m.of.machine
	if of.twin == nil {
		means := c.abstract(c.ghost(c.model(m, d.Pos), nil))
		if !m.of.nameless && c.general(m.args) {
			c.standing[d.Name] = standing{means, d}
		}
		return means
	}
	if d.Model != nil {
		return d.Model
	}
	meant, kept := make([]*core.Type, len(m.args)), make([]*core.Type, len(m.args))
	for i, a := range m.args {
		meant[i], kept[i] = c.stands(a), a.Logic()
	}
	c.parts(d, t, c.instance(d.Pos, of.twin, meant, false))
	out := d.Model
	if out == nil {
		// A part whose impl says what it stands for may keep an argument as
		// it is stored.
		out = c.piecewise(d, t, c.instance(d.Pos, of.twin, kept, false))
	}
	if out == nil {
		core.Fail(d.Pos, "unknown-type", "nothing says how %s is stored, so it needs an impl with fields of its own", d.Name)
	}
	return out
}

// twins says that e was made as a twin of another type.
func (e *typeEntry) twins() bool { return e != nil && e.machine != nil && e.machine.twin != nil }

// methodOf finds the code or the proof of a method of a type.
func (c *checker) methodOf(e *typeEntry, name string) *fnDecl {
	if f := c.fns[e.name+"."+name]; f != nil || !e.twins() {
		if f == nil && tableOf(e.name) != "" {
			f = c.fns[tableOf(e.name)+"."+name] // which a module beside that of the type gives it
		}
		return f
	}
	return c.fns[e.machine.twin.name+"."+name]
}

// selves lets an impl with fields of its own implement an interface with what
// its type says in the promises: there a method speaks of the value that the
// impl stands for. An interface knows values only as they are stored, so that
// is what the parameters of its laws are.
func (c *checker) selves(mods []*module) {
	for _, m := range mods {
		for _, d := range m.machine {
			if d.Model == nil {
				continue
			}
			as := func(wanted, given []core.Param) []core.Param {
				out := slices.Clone(given)
				for i, q := range out {
					if i < len(wanted) && wanted[i].Type.Name == selfType && q.Type.Name+stored == d.Name {
						t := *q.Type
						t.Name = d.Name
						out[i].Type = &t
					}
				}
				return out
			}
			c.promises(c.types[m.full(d.Name)], func(of *interfaceDecl) {
				if of.open() {
					return // nobody knows a value by what this asks for
				}
				for _, p := range of.defs {
					name := d.Name + "." + p.Name
					means := c.defs[m.full(strings.Replace(name, stored, "", 1))]
					if short := c.types[m.full(strings.TrimSuffix(d.Name, stored))]; means == nil && of.operates(p.Name) && p.Name == comes && short.logic != nil && c.defs[m.full(name)] == nil {
						if own := m.ordered(d, short.logic.alias); own != nil {
							m.defs = append(m.defs, own)
							c.defs[m.full(name)] = own
						}
						continue
					}
					if means == nil || c.defs[m.full(name)] != nil || d.twin != nil && p.gives(selfType) {
						continue // withMaps finds the one of the declared type
					}
					own, def := *means, *means.Def
					def.Name, def.Ghost, def.Params = name, true, as(p.Params, def.Params)
					def.Body, def.Checks = duplicate(def.Body), duplicates(def.Checks)
					own.Def, own.promised = &def, !means.Ghost
					m.defs = append(m.defs, &own)
					c.defs[m.full(name)] = &own
				}
				for _, p := range of.fns {
					if g := c.fns[m.full(d.Name+"."+p.Name)]; g != nil && g.Proof {
						g.Params = as(p.Params, g.Params)
					}
				}
			})
		}
	}
}

// gives says whether a function gives a value with one of a type in it.
func (d *defDecl) gives(name string) bool {
	var in func(t *core.Type) bool
	in = func(t *core.Type) bool {
		return t != nil && (t.Kind == core.Named && t.Name == name || in(t.Elem) || slices.ContainsFunc(t.Args, in))
	}
	return in(d.Result)
}

// stored says whether a function speaks of how values are stored, so that it is
// for code that runs.
func (f *fnDecl) stored() bool {
	var is func(t *core.Type) bool
	is = func(t *core.Type) bool {
		return t != nil && (t.Kind == core.U64 || t.Narrow() > 0 || t.Elem != nil && t.Elem.Kind != core.U8 && is(t.Elem) || slices.ContainsFunc(t.Args, is))
	}
	return is(f.Result) || f.Result.Kind == core.Slice || slices.ContainsFunc(f.Params, func(q core.Param) bool { return is(q.Type) })
}

// unlike says whether a value of type t is stored in another way than promises
// see it, or holds one that is.
func (c *checker) unlike(m *module, t *core.Type) bool {
	if t.Elem != nil {
		return c.unlike(m, t.Elem)
	}
	if t.Kind != core.Named || builtinTypes[t.Name] != nil {
		return false
	}
	if slices.ContainsFunc(t.Args, func(a *core.Type) bool { return c.unlike(m, a) }) {
		return true
	}
	name := t.Name
	if short, rest, ok := strings.Cut(name, "."); ok && m.seen[short] != nil {
		m, name = m.seen[short], rest
	}
	e := c.types[m.full(name)]
	if e == nil {
		return false
	}
	// An impl that says nothing of what it stands for has the fields of its type, so
	// two values that are equal are stored alike, a number as u32 or as int.
	if c.types[e.name+stored] != nil {
		return true
	}
	if e.unlike == 0 {
		e.unlike = 1
		if d := e.machine; d != nil && slices.ContainsFunc(d.Machine, func(v core.Variant) bool {
			return slices.ContainsFunc(v.Fields, func(f core.Param) bool { return c.unlike(d.mod, f.Type) })
		}) {
			e.unlike = 2
		}
	}
	return e.unlike == 2
}

// definable finds the functions that promises and proofs can use because they
// do no more than compute a value from others that they can use.
func (c *checker) definable(mods []*module) {
	is := map[*fnDecl]bool{}
	given := map[string][]*module{} // whose types or interfaces have a method of the name
	for _, m := range mods {
		for _, d := range m.interfaces {
			for _, f := range d.defs {
				given[f.Name] = append(given[f.Name], m)
			}
		}
		for _, f := range m.fns {
			if f.Self != "" {
				name := f.Name[strings.LastIndexByte(f.Name, '.')+1:]
				given[name] = append(given[name], m)
			}
			is[f] = f.pure != nil && !f.carries && f.implements == nil && !f.Extern
		}
	}
	means := func(m *module, name string) bool {
		if of, rest, ok := strings.Cut(name, "."); ok && m.seen[of] != nil {
			m, name = m.seen[of], rest
		}
		n := m.full(name)
		f := c.fns[n]
		return f == nil || c.defs[n] != nil || is[f]
	}
	var opaque map[string][]*module // whose types have a method of the name that only code can call
	var asked map[string]bool       // the same of the interfaces that a function names
	asks := func(m *module, f *fnDecl) map[string]bool {
		out := map[string]bool{}
		for _, p := range f.params {
			if p.bound == nil {
				continue
			}
			c.in(context{mod: m}, func() {
				of := c.interfaceOf(p.bound)
				for _, g := range of.fns {
					out[g.Name] = out[g.Name] || !g.Proof && !slices.ContainsFunc(of.defs, func(d *defDecl) bool { return d.Name == g.Name })
				}
			})
		}
		return out
	}
	// A string has methods that say what they give and have the name of one that changes
	// a list, as append. That one gives nothing, so it is no part of an expression.
	ofString := func(e *core.Expr) bool { return !commonly(e) && c.defs[stringType+"."+e.Name] != nil }
	// Many types may have a method of a name. Where the declarations tell which type this
	// one belongs to, the others do not count.
	known := func(m *module, in receivers, e *core.Expr) bool {
		t := c.typeAhead(m, in, e.Args[0])
		if d := c.homeAhead(t.typ, e.Name); d != nil || t.typ != nil && t.typ.Kind == core.Named && t.typ.Name == mapType && tableMeans[e.Name] {
			return true
		}
		of := c.simple(t)
		if of == nil {
			return false
		}
		f := c.fns[of.name+"."+e.Name]
		return f != nil && (is[f] || c.defs[of.name+"."+e.Name] != nil)
	}
	met := map[*module]map[*module]bool{}
	meets := func(m *module, of []*module) bool {
		if len(of) > 0 && met[m] == nil {
			met[m] = m.meets()
		}
		return slices.ContainsFunc(of, func(of *module) bool { return met[m][of] })
	}
	// What sends, receives or reads an Atomic is code. A type may have a method of that name.
	talksHere := func(m *module, in receivers, e *core.Expr) bool {
		if !talks[e.Name] && !atomically[e.Name] {
			return false
		}
		t := c.typeAhead(m, in, e.Args[0]).typ
		return t != nil && t.Kind == core.Named && (t.Name == senderType || t.Name == receiverType || t.Name == atomicType) || !meets(m, given[e.Name])
	}
	var meant bool    // whether the function at hand is read past a mistake of form
	var within string // the type of which it is a method
	var plain func(m *module, in receivers, e *core.Expr) bool
	plain = func(m *module, in receivers, e *core.Expr) bool {
		switch e.Kind {
		case core.Start, core.Channel:
			return false
		case core.Call:
			// An impl with fields of its own is made by code only. Where these are hidden, that is
			// the code of its methods, and everywhere else a value is meant as promises see it.
			if v, made := c.variants[m.full(e.Name)+stored]; made && !v.of.twins() && (!v.of.hides() || within == strings.TrimSuffix(v.of.name, stored)) || !means(m, e.Name) || e.Name == atomicType {
				return false
			}
		case core.Method:
			// What another module declares has nothing to do with the methods of
			// the same name.
			if of := e.Args[0]; meant && of.Kind == core.Var && len(e.Args) > 1 && c.isTheirsIn(m, e) {
				break
			} else if of.Kind == core.Var && m.seen[of.Name] != nil && c.fns[m.seen[of.Name].full(e.Name)] != nil {
				if !means(m, of.Name+"."+e.Name) {
					return false
				}
			} else if at, o := c.ofTypeAhead(in, e); o != nil {
				if n := at.full(e.Name); c.fns[n] != nil && c.defs[n] == nil && !is[c.fns[n]] {
					return false
				}
			} else if of.Kind == core.Var && textTypes[of.Name] {
				if c.defs[of.Name+"."+e.Name] == nil { // of the type itself, whose name is no variable
					return false
				}
			} else if e.Name == "clone" && len(e.Args) == 1 && !(of.Kind == core.Var && capital(of.Name)) {
				break // promises take it for the value itself
			} else if builtins[e.Name] && !ofString(e) || meets(m, opaque[e.Name]) && !known(m, in, e) || asked[e.Name] || talksHere(m, in, e) || of.Kind == core.Var && !means(m, of.Name+"."+e.Name) {
				return false
			}
		}
		for i, a := range e.Args {
			if !plain(m, in.within(c, m, e, i), a) {
				return false
			}
		}
		return !slices.ContainsFunc(e.Arms, func(a *core.Arm) bool {
			in := in.inArm(c, m, e, a)
			return a.Result != nil && !plain(m, in, a.Result) || a.Guard != nil && !plain(m, in, a.Guard)
		})
	}
	settle := func() {
		for again := true; again; {
			again = false
			opaque = map[string][]*module{}
			for _, m := range mods {
				for _, f := range m.fns {
					if f.Self != "" && !is[f] && !f.Proof && c.defs[m.full(f.Name)] == nil {
						name := f.Name[strings.LastIndexByte(f.Name, '.')+1:]
						opaque[name] = append(opaque[name], m)
					}
				}
			}
			for _, m := range mods {
				for _, d := range m.interfaces {
					for _, f := range d.defs {
						delete(opaque, f.Name)
					}
				}
			}
			for _, m := range mods {
				for _, f := range m.fns {
					if !is[f] || f.spec {
						continue
					}
					if within = ""; f.Self != "" {
						within = m.full(strings.TrimSuffix(f.Self, stored))
					}
					if asked, meant = asks(m, f), c.pastForm[f.Pos]; !plain(m, receiversOf(m, f), f.pure) {
						is[f], again = false, true
					}
				}
			}
		}
	}
	// Whether one may own what it is given shows in its code alone, as does whether what
	// calls it owns that. So both are checked as code, also where nothing uses them.
	all := maps.Clone(is)
	maps.DeleteFunc(is, func(f *fnDecl, _ bool) bool {
		return !f.spec && slices.ContainsFunc(f.Params, func(q core.Param) bool { return q.Mode == core.Own })
	})
	settle()
	before := is
	is = all
	settle()
	for _, m := range mods {
		for _, f := range m.fns {
			if !is[f] {
				continue
			}
			d := f.def()
			d.Ghost, d.lazy = !f.spec, !f.spec
			// Its code is made when other code calls it, and then known by its
			// whole value and by what it ensures. An opaque one is known by the
			// latter alone, and so is one of which promises could not speak.
			f.lazy = f.lazy || before[f] && !f.stored() && (f.Self == "" || len(f.Ensures) == 0)
			switch {
			case len(f.Ensures) == 0 || f.spec:
				f.Ensures = []*core.Expr{f.equals()}
			case !f.opaque && !slices.ContainsFunc(append([]core.Param{{Type: f.Result}}, f.Params...), func(q core.Param) bool { return c.unlike(m, q.Type) }):
				// The code shows what it ensures, so the def has to do so only
				// if a proof asks for that.
				f.Ensures = append([]*core.Expr{f.equals()}, f.Ensures...)
				d.repeats = true
			}
			d.Checks = where(d.requires, d.Checks)
			n := m.full(f.Name)
			if c.defs[n] != nil {
				core.Fail(f.Pos, "duplicate", "%s is declared twice", f.Name)
			}
			c.defs[n] = d
			m.defs = append(m.defs, d)
		}
	}
}
