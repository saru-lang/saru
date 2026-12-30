package frontend

import (
	"fmt"
	"maps"
	"path"
	"slices"
	"sort"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Library returns the files of a module of the standard library, or nil.
type Library func(module string) map[string]string

// syscallPath is the module with the calls of the system. Only the library can use it, so
// a program reaches files and the network by what the library promises about them.
const syscallPath = "std/internal/syscall"

// Package is a tree of source files and the packages that they may use. The
// file spec.sa of a directory holds its promises, and main.sa makes it a program.
type Package struct {
	Name  string // what tells it from the others, and "" for the package at hand
	Files map[string]string
	Data  map[string]string   // the files that embed may name
	Needs map[string]*Package // by the name that a use line begins with
	Std   bool                // whether this is a module of the standard library
	Path  string              // of a module of the standard library: what use lines call it
	Entry string              // a function that is to run, though no other code may call it
	Saru  string              // the version of Saru that it was written for, if it says so
	Idle  []string            // of the package at hand: what it names in its manifest and nothing needs
	// Others has the directories below its own that have a manifest themselves.
	Others []string
	// Whole says that all modules of the package are wanted, also those that nothing uses.
	Whole bool
	// Declared is how much the package and all modules that it needs declare, once loaded.
	Declared int
	// Shown says that the standard library was proved before, so that its proofs
	// are taken at their word.
	Shown bool
	// Lenient says that a name that nothing reads ends nothing. Unread has these, once loaded.
	Lenient bool
	// Tests says that this is the directory TestsDir of another package, and Named has the
	// tests, once loaded.
	Tests bool
	Named []Test
	// looks says that this is about what modules offer, so it uses any of them.
	looks  bool
	Unread []*core.Diagnostic
}

// Module gives the files of a directory of the package under their full names.
func (p *Package) Module(path string) map[string]string {
	var out map[string]string
	for n, s := range p.Files {
		if of := n[:max(0, strings.LastIndexByte(n, '/'))]; of == path {
			if out == nil {
				out = map[string]string{}
			}
			if p.Name != "" {
				n = p.Name + "/" + n
			}
			out[n] = s
		}
	}
	return out
}

// alone gives the modules of the package that a check has to look at although nothing may use them:
// all but the tests, and what is a program or a package of its own.
func (p *Package) alone() (out []string) {
	if !p.Whole {
		return nil
	}
	for _, at := range p.modules() {
		if !slices.ContainsFunc(p.Apart(), func(of string) bool { return strings.HasPrefix(at+"/", of+"/") }) {
			out = append(out, at)
		}
	}
	return out
}

// modules gives the directories below that of the package that have files of it.
func (p *Package) modules() []string {
	seen := map[string]bool{}
	for n := range p.Files {
		if at := path.Dir(n); at != "." && at != TestsDir && !strings.HasPrefix(at, TestsDir+"/") {
			seen[at] = true
		}
	}
	return slices.Sorted(maps.Keys(seen))
}

// Apart gives the directories in that of the package that hold a program or a package of their own.
func (p *Package) Apart() (out []string) {
	for _, at := range p.modules() {
		if p.Files[at+"/"+EntryFile] != "" {
			out = append(out, at)
		}
	}
	return append(out, p.Others...)
}

// find gives the module that a use line of the package names. The directory
// std of a package is never taken for the standard library.
func (p *Package) find(use string, lib Library) (of *Package, path string, files map[string]string) {
	if strings.HasPrefix(use, "std/") {
		return nil, use, lib(use)
	}
	if p == nil {
		return nil, use, nil
	}
	first, rest, _ := strings.Cut(use, "/")
	if need := p.Needs[first]; need != nil {
		return need, strings.TrimSuffix(need.Name+"/"+rest, "/"), need.Module(rest)
	}
	path = use
	if p.Name != "" {
		path = p.Name + "/" + use
	}
	return p, path, p.Module(use)
}

// Load parses and checks a package with all that it uses.
//
// A function that nothing uses may be meant for code or for proofs. It is taken
// for code, unless no code can compute it.
func Load(root *Package, lib Library) (*core.Program, *core.Diagnostic) {
	return Part(root, lib, nil)
}

// Part loads those functions of a package that among names by their place, with what they
// need, or all if it is nil. What it leaves out may be wrong, so only Load says that a
// package has no mistake.
func Part(root *Package, lib Library, among func(core.Pos) bool) (*core.Program, *core.Diagnostic) {
	proofs := map[string]bool{}
	for {
		prog, trying, diag := load(root, lib, proofs, nil, among)
		if diag == nil || trying == "" {
			return prog, diag
		}
		proofs[trying] = true
	}
}

// load does it. With past it goes on past each mistake.
func load(root *Package, lib Library, proofs map[string]bool, past *mistakes, among func(core.Pos) bool) (prog *core.Program, trying string, diag *core.Diagnostic) {
	defer core.Catch(&diag)
	root.Unread = nil
	c := &checker{
		mistakes: past, pastForm: past.readsAsMeant(), chosen: among,
		prog: &core.Program{}, spokenOf: map[string]core.Pos{}, declares: map[*core.Spec]*specDecl{}, sought: map[string]bool{}, unmade: map[string]func(){}, leads: map[string][]string{}, anyOf: map[string]string{}, usedWith: map[*module][][]*core.Type{}, mods: map[string]*module{}, types: map[string]*typeEntry{}, variants: map[string]variantRef{},
		made: map[string]made{}, opaque: map[string]*interfaceDecl{}, interfaces: map[string]*interfaceDecl{},
		defs: map[string]*defDecl{}, specs: map[string]*specDecl{}, fns: map[string]*fnDecl{},
		calls: map[string][]string{}, promised: map[string][]string{}, required: map[string][]string{}, gathers: map[string]string{}, writers: map[string]*writer{}, listing: map[parameter]bool{}, texts: map[string]*constant{}, brief: map[string]bool{}, mixes: map[string]*mixed{}, lambdas: map[string]*typeEntry{}, over: map[string]string{}, modelling: map[string]bool{}, again: map[string]bool{}, itself: map[string]bool{}, elements: map[string]string{},
		source: map[string]any{}, sides: map[string][]string{}, standing: map[string]standing{}, proofOnly: map[string]bool{}, generic: map[any]string{},
	}
	c.prog.Index()
	first := &module{pkg: root, mistakes: c.mistakes}
	if compiledAt(root.Path) == "" {
		first.read(root.Module(""))
	} else {
		first.names() // it is read with the language
	}
	if root.Tests {
		first.tried(first.testing)
	} else if root.Program() {
		first.tried(first.entry)
	}
	order := []*module{first, language()}
	c.mods[""] = first
	if root.Path != "" {
		c.mods[root.Path] = first
	}
	c.prog.Bits = "bits."
	if root.Path == bitsPath {
		c.prog.Bits = ""
	}
	c.prog.Coroutines = inner + "coroutines."
	if root.Path == coroutinesPath {
		c.prog.Coroutines = ""
	}
	names := map[string]int{"bits": 1, "syscall": 1, "map": 1, "set": 1, "sorted": 1}
	for word := range homes {
		names[word] = 1 // for the module of that type, whatever others are called
	}
	// made gives a module without its text.
	made := func(pkg *Package, path, short, use string) *module {
		// Modules of several packages may have one short name.
		m := &module{pkg: pkg, path: path, prefix: short, mistakes: c.mistakes}
		m.shown = root.Shown && m.std()
		if path == bitsPath {
			m.prefix = "bits"
		} else if path == syscallPath {
			m.prefix = "syscall"
		} else if path == stringPath {
			m.prefix = stringType
		} else if word := HomeAt(path); word != "" {
			m.prefix = word
		} else if word := TypeAt(path); tables[word] != "" {
			m.prefix = word + core.AtHome
		} else if path == sortedPath {
			m.prefix = "sorted"
		} else if path == coroutinesPath || path == machinePath || path == entryPath {
			m.prefix = inner + path[strings.LastIndexByte(path, '/')+1:]
		} else if name := use[strings.LastIndexByte(use, '/')+1:]; names[name] == 0 {
			names[name], m.prefix = 1, name
		} else {
			names[name]++
			m.prefix = fmt.Sprintf("%s'%d", name, names[name])
		}
		return m
	}
	alone := root.alone()
	for i := 0; i < len(order) || len(alone) > 0; i++ {
		if i == len(order) {
			// Nothing leads to this module, and whoever looks at the package takes it for a part of it.
			path := alone[0]
			alone = alone[1:]
			if i--; c.mods[path] == nil {
				c.tried(func() {
					m := made(root, path, path[strings.LastIndexByte(path, '/')+1:], path)
					m.read(root.Module(path))
					c.mods[path], order = m, append(order, m)
				})
			}
			continue
		}
		order[i].needsHomes(lib)
		for _, short := range slices.Sorted(maps.Keys(order[i].uses)) {
			c.tried(func() {
				u := order[i].uses[short]
				outside := order[i].pkg != nil && !order[i].pkg.Std
				if outside && u.text == syscallPath {
					core.Fail(u.pos, "effect", "only the standard library reaches the operating system; files are in std::fs and connections in std::net")
				}
				if outside {
					root.fits(u)
				}
				pkg, path, found := order[i].pkg.find(u.text, lib)
				mine := pkg == order[i].pkg || order[i].std() && (pkg == nil || pkg.Std)
				if !mine && !strings.HasPrefix(short, coroutinesUse) && slices.Contains(strings.Split(u.text, "/"), "internal") {
					core.Fail(u.pos, "internal", "%s is only for the package that it belongs to", usePath(u.text))
				}
				if m := c.mods[path]; m != nil {
					order[i].seen[short] = m
					return
				}
				if found == nil {
					core.Fail(u.pos, "unknown-module", "there is no module named %s%s", usePath(u.text), moduleNow(u.text))
				}
				m := made(pkg, path, short, u.text)
				if Compiled(path) {
					m.names()
				} else if pkg == nil {
					m.readKept(found)
				} else {
					m.read(found)
				}
				c.mods[path], order[i].seen[short] = m, m
				order = append(order, m)
			})
			if c.mistakes != nil && order[i].seen[short] == nil {
				c.mistakes.lost = append(c.mistakes.lost, lost{name: short, by: order[i].uses[short].pos, module: true})
			}
		}
	}
	if past != nil {
		past.unread = slices.Clone(past.left)
		for _, f := range slices.Concat(first.fns, first.contracts) {
			if f.Pos.Made == 0 {
				past.functions = append(past.functions, function{f.Name, f.Pos})
			}
		}
	}
	if past != nil && past.needs != nil {
		for _, m := range order {
			if m.pkg == root {
				past.needs.lacks(m)
			}
		}
	}
	if past != nil && past.without != nil {
		c.without, c.mistakes = past.without, nil
		for _, m := range order {
			m.mistakes = nil
		}
		first.without = past.without
		c.absent = past.lost
		gone := func(f *fnDecl) bool {
			if c.without[f.Pos] != nothingOf {
				return false
			}
			c.absent = append(c.absent, lost{name: f.Name})
			return true
		}
		first.fns, first.contracts = slices.DeleteFunc(first.fns, gone), slices.DeleteFunc(first.contracts, gone)
	}
	looked := []*module{first}
	if root.Whole {
		looked = slices.DeleteFunc(slices.Clone(order), func(m *module) bool { return m.pkg != root || m.language })
	}
	root.Declared = 0
	for _, m := range order {
		root.Declared += len(m.logic) + len(m.machine) + len(m.defs) + len(m.specs) + len(m.fns)
	}
	c.derive(order)
	for _, m := range order {
		if !m.language { // it was joined when it was made
			m.join()
		}
	}
	constants(order)
	for _, m := range order {
		if !m.language {
			m.clear()
		}
	}
	c.prog.Uses = map[string][]string{}
	for _, m := range order {
		m.ownNames = map[string]bool{}
		for _, used := range m.seen {
			c.prog.Uses[m.path] = append(c.prog.Uses[m.path], used.path)
		}
		slices.Sort(c.prog.Uses[m.path])
	}
	for _, m := range order {
		c.declareAll(m)
		c.apartFromConstants(m)
	}
	c.extend(order)
	c.apartHomes()
	c.storable(order)
	for _, m := range order {
		c.lawsOfTypes(m)
	}
	c.definable(order)
	c.selves(order)
	c.list()
	for _, f := range first.fns {
		if f.Name == root.Entry && len(f.params) == 0 {
			f.lazy = false
		}
	}
	for _, m := range order {
		if m.atHome() {
			continue
		}
		c.checkTypes(m)
		if m == first || among == nil && !c.sparing(m) {
			c.checkWanted(m, c.wants)
		} else if m.whole() {
			c.checkWanted(m, func(core.Pos) bool { return true })
		}
	}
	c.work()
	if c.mistakes != nil && c.mistakes.idle != nil {
		c.idleOnes()
		return c.prog, "", nil
	}
	if c.mistakes != nil && c.mistakes.needs != nil {
		for _, m := range order {
			if m.pkg == root {
				c.asCode(m)
			}
		}
	}
	if c.mistakes != nil {
		for _, m := range looked {
			c.unusedOnes(m)
		}
		if len(c.mistakes.left)+len(c.mistakes.unused) > 0 {
			return c.prog, "", nil // what follows takes the package for whole
		}
	}
	// What nothing uses is still worth a look.
	for _, m := range looked {
		if among == nil {
			c.unusedConstants(m)
			c.work()
		}
		for _, d := range m.defs {
			if c.without[d.Pos] > 0 || !d.lazy || !c.wants(d.Pos) {
				continue
			}
			c.at = context{mod: m}
			any, f := c.anyTypes(d.params, c.at), c.fns[m.full(d.Name)]
			n := instanceName(m.full(d.Name), any)
			if f != nil && c.prog.Fn(c.fnName(f, any)) != nil {
				continue
			}
			if c.prog.Def(n) != nil {
				c.seek(n)
				c.work()
				continue
			}
			if f != nil && !proofs[n] {
				trying = n
				c.fn(f, any)
				c.work()
				trying = ""
				continue
			}
			c.def(d, any)
			c.seek(n)
			c.work()
		}
	}
	for before := -1; before < len(c.prog.Fns); c.findCases() { // each may lead to more of the others
		before = len(c.prog.Fns)
		if among != nil || root.Shown {
			c.lemmasNear(first, order)
		}
		for _, m := range order {
			c.handyLaws(m)
		}
		c.work()
	}
	c.mix()
	c.keepable()
	c.layouts()
	c.owned()
	c.sortDefs()
	c.sortFns()
	c.acting()
	c.held()
	c.steadies()
	c.quiet()
	c.fixed()
	c.actsOnce()
	c.borrows()
	if root.Tests || root.Program() {
		c.prog.Main = c.prog.Fn(begin)
	}
	return c.prog, "", nil
}

// work does all that is still to do.
func (c *checker) work() {
	for len(c.queue) > 0 {
		next := c.queue[0]
		c.queue = c.queue[1:]
		next()
	}
}

// names makes room for what the files of the module declare.
func (m *module) names() {
	m.open, m.runs, m.pubs, m.cases = map[string]bool{}, map[string]bool{}, map[string]core.Pos{}, map[string]string{}
	m.consts, m.uses, m.seen = map[string]*core.Expr{}, map[string]token{}, map[string]*module{}
	m.typed, m.made, m.asked = map[string]*core.Type{}, map[string]*constant{}, map[string]core.Pos{}
}

func (m *module) parse(files map[string]string) {
	m.read(files)
	m.join()
}

func (m *module) read(files map[string]string) {
	m.names()
	var names []string
	for n := range files {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		toks := m.lexed(n, files[n])
		if toks == nil {
			continue
		}
		p := &parser{toks: toks, src: m, spec: isSpec(n), shown: m.shown}
		p.file()
		spare.Put(p.toks)
	}
}

// lexed gives the words of a file, or none if it has a mistake and somebody takes that.
func (m *module) lexed(name, src string) (toks []token) {
	if m.mistakes != nil {
		var bad *core.Diagnostic
		defer func() {
			if bad != nil {
				m.mistakes.passes(bad)
			}
		}()
		defer core.Catch(&bad)
	}
	return lex(name, src)
}

// declareAll records what a module declares under its full name.
func (c *checker) declareAll(m *module) {
	c.at = context{mod: m}
	variant := func(e *typeEntry, vs []core.Variant, pos core.Pos) {
		for i, v := range vs {
			n := m.full(v.Name)
			if old, dup := c.variants[n]; dup && old.of != e {
				core.Fail(pos, "duplicate", "constructor %s is declared twice", v.Name)
			}
			c.variants[n] = variantRef{e, i}
		}
	}
	for i, d := range append(m.logic[:len(m.logic):len(m.logic)], m.machine...) {
		c.tried(func() {
			n := m.full(d.Name)
			if !capital(d.Name) && !textTypes[d.Name] {
				core.Fail(d.Pos, "syntax", "the name of a type starts with a capital letter")
			}
			e := c.types[n]
			if e == nil {
				e = &typeEntry{name: n, params: d.params}
				c.types[n] = e
			}
			if len(e.params) != len(d.params) {
				core.Fail(d.Pos, "type", "%s has another number of type parameters in its type", d.Name)
			}
			side, vs := &e.logic, d.Logic
			if i >= len(m.logic) {
				side, vs = &e.machine, d.Machine
			}
			if *side != nil {
				core.Fail(d.Pos, "duplicate", "type %s is declared twice", d.Name)
			}
			*side = d
			variant(e, vs, d.Pos)
		})
	}
	for _, d := range m.interfaces {
		c.tried(func() {
			n := m.full(d.name)
			if c.interfaces[n] != nil || c.types[n] != nil || !capital(d.name) {
				core.Fail(d.pos, "duplicate", "an interface needs a name of its own that starts with a capital letter")
			}
			c.interfaces[n] = d
		})
	}
	define := func(d *defDecl) {
		n := m.full(d.Name)
		if c.defs[n] != nil {
			core.Fail(d.Pos, "duplicate", "%s is declared twice", d.Name)
		}
		c.defs[n] = d
	}
	for _, d := range m.defs {
		c.tried(func() {
			d.Checks = where(d.requires, d.Checks)
			define(d)
		})
	}
	for _, s := range m.specs {
		c.tried(func() {
			n := m.full(s.Name)
			if c.specs[n] != nil {
				core.Fail(s.Pos, "duplicate", "%s is declared twice", s.Name)
			}
			c.specs[n] = s
			// A spec that computes its answer is also a def, so that laws and other
			// specs can speak of it.
			if s.Returns != nil && (c.defs[n] == nil || len(s.promised) > 0) {
				// What is checked of the answer needs to hold only where the spec does.
				checks := where(s.Requires, s.promised)
				define(&defDecl{decl: s.decl, requires: s.Requires, Def: &core.Def{
					Pos: s.Pos, Name: s.Name, Params: s.Params, Result: s.Result.Type, ResultName: s.Result.Name,
					Decreases: s.Decreases, Checks: checks, Body: s.Returns, Opaque: s.opaque,
				}})
			}
		})
	}
	for _, f := range m.fns {
		c.tried(func() {
			n := m.full(f.Name)
			if c.fns[n] != nil {
				core.Fail(f.Pos, "duplicate", "fn %s is declared twice", f.Name)
			}
			c.fns[n] = f
		})
	}
}

// where makes facts say that they hold where some others do.
func where(requires, facts []*core.Expr) (out []*core.Expr) {
	for _, e := range facts {
		for _, r := range requires {
			e = node(core.Or, e.Pos, node(core.Not, e.Pos, duplicate(r)), e)
		}
		out = append(out, e)
	}
	return out
}

// checkTypes asks for the types that a module declares, generic ones for any types.
func (c *checker) checkTypes(m *module) {
	c.at = context{mod: m}
	for _, d := range append(m.logic[:len(m.logic):len(m.logic)], m.machine...) {
		c.tried(func() {
			if d.alias != nil {
				c.in(d.context(c.anyTypes(d.params, c.at)), func() { c.resolve(d.pos, d.alias, false) })
				return
			}
			c.instance(d.Pos, c.types[m.full(d.Name)], c.anyTypes(d.params, c.at), false)
		})
	}
	for _, d := range m.machine {
		c.tried(func() {
			t := c.instance(d.Pos, c.types[m.full(d.Name)], c.anyTypes(d.params, c.at), true)
			if d.clone != nil {
				c.keepsClone(d, t)
			}
			for _, n := range d.implements {
				of := c.interfaceOf(&n)
				if of.clone != nil && !c.types[m.full(d.Name)].saysClone() {
					core.Fail(d.Pos, "owner", "%s asks for values that can be copied, so write implements %s, %s", of.name, cloneWord, n.text)
				}
				c.delivers(d, of)
			}
		})
	}
	for _, d := range m.extended {
		c.tried(func() {
			c.apartFromTexts(d)
			for _, n := range d.implements {
				c.delivers(d, c.interfaceOf(&n))
			}
		})
	}
}

// wants says that somebody asked for what is declared at a place.
func (c *checker) wants(at core.Pos) bool { return c.chosen == nil || c.chosen(at) }

// checkWanted checks the defs, the specs and the functions that somebody asked for.
func (c *checker) checkWanted(m *module, wants func(core.Pos) bool) {
	c.at = context{mod: m}
	for _, d := range m.defs {
		if !d.lazy && wants(d.Pos) {
			c.tried(func() { c.def(d, c.anyTypes(d.params, c.at)) })
		}
	}
	for _, s := range m.specs {
		if !wants(s.Pos) {
			continue
		}
		c.tried(func() {
			if s.Returns != nil {
				c.def(c.defs[m.full(s.Name)], c.anyTypes(s.params, c.at))
			}
			if !s.plain {
				c.spec(s, c.anyTypes(s.params, c.at))
			}
		})
	}
	for _, f := range m.fns {
		if !f.lazy && wants(f.Pos) {
			c.tried(func() { c.anyFn(f) })
		}
	}
}

func (c *checker) later(run func()) {
	at := c.at
	c.queue = append(c.queue, func() {
		c.at = at
		c.tried(run)
	})
}

// general says that args are the stand-ins of anyTypes, or that there are none.
func (c *checker) general(args []*core.Type) bool {
	for _, a := range args {
		if a.Kind != core.Named || !c.prog.Type(a.Name).Opaque || c.prog.Type(a.Name).Mixed {
			return false
		}
	}
	return true
}

// knownTypes notes what a generic declaration says of the types of parameters.
func (c *checker) knownTypes(d decl, ps, written []core.Param) {
	if len(d.params) == 0 {
		return
	}
	c.in(d.context(c.anyTypes(d.params, context{mod: d.mod})), func() {
		for i := range ps {
			ps[i].Known = c.resolve(d.pos, written[i].Type, false)
		}
	})
}

func (c *checker) params(d decl, ps []core.Param, machine bool) []core.Param {
	out := make([]core.Param, len(ps))
	for i, p := range ps {
		p.Type = c.resolve(d.pos, p.Type, machine && !p.Ghost)
		out[i] = p
	}
	return c.settle(d.pos, out)
}

// settle says how parameters are given whose types are known.
func (c *checker) settle(pos core.Pos, ps []core.Param) []core.Param {
	out := make([]core.Param, len(ps))
	for i, p := range ps {
		switch k := p.Type.Kind; {
		case p.Ghost:
		case p.Mode == unsettled && k == core.Coroutine:
			core.Fail(pos, "coroutine", "%s holds a coroutine, so write move before it", p.Name)
		case p.Mode == unsettled && k == core.Vec:
			p.Mode, p.Type = core.Ref, &core.Type{Kind: core.Slice, Elem: p.Type.Elem}
			p.Private = true // the parameter was declared as a sequence, not as a view
		case (k == core.Slice || k == core.Lent) && p.Mode != core.MutRef, p.Mode == unsettled && (k == core.Named || k == core.Atomic || p.Type.IsEnd()):
			p.Mode = core.Ref
		case p.Mode == unsettled:
			p.Mode = core.Own
		}
		for _, q := range ps[:i] {
			if q.Name == p.Name {
				core.Fail(pos, "duplicate", "parameter %s is declared twice", p.Name)
			}
		}
		out[i] = p
	}
	return out
}

func (c *checker) def(t *defDecl, args []*core.Type) *core.Def {
	from := c.asking(t.Pos)
	if c.without[t.Pos] > noCode {
		if from == t.Pos { // whoever speaks of it is left out then
			from = c.here
		}
		core.Fail(from, leftAside, "what %s gives is not known, as there is a mistake in it", t.Name)
	}
	if !strings.Contains(t.Name, stored) { // that would be a method of what is stored, and has its types
		args = c.meantBy(t.params, args)
	}
	args = c.unmarked(t, t.mod, t.params, typesOf(t.Params, t.Result), args)
	name := instanceName(t.mod.full(t.Name), args)
	if d := c.prog.Def(name); d != nil {
		return d
	}
	c.ends(from, t.decl, t.Name, name, args)
	d := &core.Def{Pos: t.Pos, Name: name, Module: t.mod.path, Ghost: t.Ghost, Steady: t.Steady, Opaque: t.Opaque, ResultName: t.ResultName, Instance: !t.nameless && !c.general(args), Asked: t.lazy || t.nameless}
	if (t.lazy || c.sparing(t.mod)) && d.Instance {
		c.anyOf[name] = c.def(t, c.anyTypes(t.params, context{mod: t.mod})).Name
	}
	c.origin(name, t, d.Instance)
	if len(args) > 0 {
		c.usedWith[t.mod] = append(c.usedWith[t.mod], args)
	}
	c.in(t.decl.context(args), func() {
		c.bounds(from, t.params, args, c.at)
		d.Params = c.params(t.decl, c.valued(t.mod, t.Name, t.Params), false)
		for i, p := range t.Params {
			d.Params[i].Free = slices.ContainsFunc(t.params, func(q typeParam) bool {
				return p.Type.Kind == core.Named && p.Type.Name == q.name && q.bound == nil && q.sig == nil
			})
		}
		d.Result = c.resolve(t.Pos, t.Result, false)
		if ofFunctions := t.with[giving] != nil; !d.Ghost && !d.Instance && !t.nameless && !ofFunctions {
			for _, p := range append(d.Params[:len(d.Params):len(d.Params)], core.Param{Type: d.Result}) {
				c.specOnly(t.Pos, p.Type)
			}
		}
		d.Offered = c.offers(t)
		c.prog.AddDef(d)
		check := func() {
			c.begin(append(append([]core.Param{}, d.Params...), core.Param{Name: d.ResultName, Type: d.Result}), d.Pos)
			c.judged, c.requires = !d.Ghost && !t.nameless, t.requires
			c.told = true
			for _, e := range t.Checks {
				d.Checks = append(d.Checks, c.ghost(duplicate(e), boolean))
			}
			c.told = false
			c.calls[d.Name] = append(c.calls[d.Name], c.called...)
			c.promised[d.Name] = append(c.promised[d.Name], c.called...)
		}
		if at := c.at; t.repeats && !c.sought[name] {
			c.unmade[name] = func() { c.in(at, func() { c.later(check) }) }
		}
		run := c.later
		if t.nameless {
			run, c.brief[name] = c.aside, true
		}
		run(func() {
			c.begin(d.Params, d.Pos)
			c.owner, _, _ = strings.Cut(t.Name, ".")
			c.owner = t.mod.full(c.owner)
			if t.nameless {
				c.owner = t.owner
			}
			d.Decreases = duplicates(t.Decreases)
			c.returns = d.Result
			c.measure(d.Decreases)
			c.judged = !d.Ghost && !t.nameless
			if t.Body != nil {
				c.requires = t.requires // which are checked below
				c.making = d.Name
				d.Body = c.ghost(duplicate(t.Body), d.Result)
				c.making, c.requires = "", nil
				if len(t.requires) == 0 {
					c.joins(d)
				}
			}
			c.calls[d.Name], c.called = c.called, nil
			c.making = d.Name
			for _, e := range t.requires {
				d.Requires = append(d.Requires, c.ghost(duplicate(e), boolean))
				c.learns(c.granted(d.Requires[len(d.Requires)-1]))
			}
			c.making = ""
			d.Partial = len(t.requires) > 0 && len(t.Checks) > 0
			c.required[d.Name] = c.called
			c.adoptDef(d, t, args)
			c.lawsFor(t, args)
			if c.unmade[d.Name] == nil {
				check()
			}
		})
	})
	return d
}

// speaks takes note that a proof, a promise or the def at hand speaks of d. If
// one does that is not code, what d is said to give has to be shown of it.
func (c *checker) speaks(d *core.Def) {
	if c.making != "" {
		if c.leads[c.making] = append(c.leads[c.making], d.Name); !c.sought[c.making] {
			return
		}
	}
	c.seek(d.Name)
}

func (c *checker) seek(name string) {
	if c.sought[name] {
		return
	}
	c.sought[name] = true
	if check := c.unmade[name]; check != nil {
		delete(c.unmade, name)
		check()
	}
	if any := c.anyOf[name]; any != "" {
		c.seek(any)
	}
	for _, n := range c.leads[name] {
		c.seek(n)
	}
}

func (c *checker) spec(t *specDecl, args []*core.Type) *core.Spec {
	types := typesOf(t.Params, t.Result.Type)
	if t.about != nil { // the two are for the same types
		if d := c.defs[t.mod.full(t.about.text)]; d != nil {
			types = append(types, d.Result)
		}
	}
	args = c.unmarked(t, t.mod, t.params, types, args)
	name := instanceName(t.mod.full(t.Name), args)
	if s := c.prog.Spec(name); s != nil {
		return s
	}
	c.ends(t.Pos, t.decl, t.Name, name, args)
	s := &core.Spec{Pos: t.Pos, Name: name, Law: t.Law}
	_, s.Public = t.mod.pubs[t.Name]
	s.Instance = name != instanceName(t.mod.full(t.Name), c.anyTypes(t.params, context{mod: t.mod}))
	c.declares[s] = t
	c.prog.Specs = append(c.prog.Specs, s)
	c.in(t.decl.context(args), func() {
		c.bounds(t.Pos, t.params, args, c.at)
		s.Params = c.params(t.decl, t.Params, false)
		if t.Law {
			c.knownTypes(t.decl, s.Params, t.Params)
		}
		s.Result = core.Param{Name: t.Result.Name, Type: c.resolve(t.Pos, t.Result.Type, false)}
		if !s.Instance { // the types that others give it are not its own
			for _, p := range append(s.Params[:len(s.Params):len(s.Params)], s.Result) {
				c.specOnly(t.Pos, p.Type)
			}
		}
		c.later(func() {
			c.begin(s.Params, s.Pos)
			c.judged = true
			for _, e := range t.Requires {
				s.Requires = append(s.Requires, c.ghost(duplicate(e), boolean))
				c.learns(c.granted(s.Requires[len(s.Requires)-1]))
			}
			if t.Returns != nil {
				c.returns = s.Result.Type
				s.Returns = c.ghost(duplicate(t.Returns), s.Result.Type)
				return
			}
			if !s.Law {
				known := c.facts
				c.begin(append(append([]core.Param{}, s.Params...), s.Result), s.Pos)
				c.judged, c.facts = true, known
			}
			for _, e := range t.Checks {
				s.Checks = append(s.Checks, c.ghost(duplicate(e), boolean))
			}
			c.about(s, t, args)
		})
	})
	if f := c.fns[t.mod.full(t.Name)]; f != nil && !t.Law && t.Returns == nil && c.sparing(t.mod) {
		c.anyFn(f) // a promise speaks of it, and only its code shows that there is such a value
	}
	return s
}

// about links a law to the def that it is for.
func (c *checker) about(s *core.Spec, t *specDecl, args []*core.Type) {
	if t.about == nil {
		return
	}
	d := c.defs[c.absolute(t.about.text)]
	if d == nil {
		core.Fail(t.about.pos, "unknown-name", "a law can be for a fn that says what it gives, and %s is none", t.about.text)
	}
	if !slices.EqualFunc(d.params, t.params, func(p, q typeParam) bool {
		return p.name == q.name && (p.sig == nil) == (q.sig == nil) && (p.sig == nil || p.sig.String() == q.sig.String()) && (p.bound == nil) == (q.bound == nil) && (p.bound == nil || c.interfaceOf(q.bound) == c.boundOf(d, p))
	}) {
		core.Fail(t.about.pos, "signature", "a law for %s has the type parameters of %s", t.about.text, t.about.text)
	}
	of := c.def(d, args)
	if !slices.EqualFunc(of.Params, s.Params, func(p, q core.Param) bool { return p.Name == q.Name && core.Same(p.Type, q.Type) }) {
		core.Fail(t.about.pos, "signature", "a law for %s has the parameters of %s", t.about.text, t.about.text)
	}
	s.About = of.Name
}

func (c *checker) boundOf(d *defDecl, p typeParam) (of *interfaceDecl) {
	c.in(context{mod: d.mod}, func() { of = c.interfaceOf(p.bound) })
	return of
}

// lawsFor gives the laws for a def of any type their meaning for the types
// that it is used with.
func (c *checker) lawsFor(d *defDecl, args []*core.Type) {
	if len(args) == 0 {
		return
	}
	for _, t := range d.mod.specs {
		if t.about != nil && t.about.text == d.Name {
			c.spec(t, args)
			if f := d.mod.proofOf(t.Name); f != nil && c.sparing(d.mod) {
				c.anyFn(f) // or nothing proves it
			}
		}
	}
}

// lemmasNear adds to a part of a package, and to a program that uses the library, what proofs
// may use without a call: laws for a def that is there, and lemmas of the package and laws of
// the modules that it uses if all that they speak of is there. A lemma that the library keeps
// to itself is for what its module makes for types of the program.
func (c *checker) lemmasNear(first *module, order []*module) {
	for before := -1; before < len(c.prog.Fns); c.work() {
		before = len(c.prog.Fns)
		asked := map[string]bool{}
		for _, f := range c.prog.Fns {
			asked[f.Module] = asked[f.Module] || f.Instance && !f.Proof && !f.Extern
		}
		for _, m := range order {
			c.at = context{mod: m}
			for _, t := range m.specs {
				if t.about != nil && !(m.atHome() && len(t.params) > 0) && c.prog.Def(instanceName(m.full(t.about.text), c.anyTypes(t.params, c.at))) != nil {
					if f := m.proofOf(t.Name); f != nil {
						c.tried(func() { c.anyFn(f) })
					}
				}
			}
			if m.atHome() {
				continue // the laws for types are there already, and any other is used by name
			}
			for _, f := range m.fns {
				if !f.Proof || f.Self != "" || f.Missing || len(f.params) > 0 && !m.shown {
					continue
				}
				args := c.anyTypes(f.params, c.at)
				if c.prog.Fn(c.fnName(f, args)) != nil {
					continue
				}
				if m.shown && asked[m.path] && !f.lazy {
					c.tried(func() { c.fn(f, args) })
					continue
				}
				says, near := slices.Concat(f.Requires, f.Ensures), m == first
				if f.implements != nil {
					t := c.specs[m.full(f.implements.text)]
					if t == nil {
						continue
					}
					says = slices.Concat(says, t.Requires, t.Checks)
					near = near || m.shown || m.usedBy(first)
				}
				if !near {
					continue
				}
				if some, all := c.allUsed(m, says, args); all && (some || m.shown) {
					c.tried(func() { c.fn(f, args) })
				}
			}
		}
	}
}

func (m *module) usedBy(other *module) bool {
	for _, used := range other.seen {
		if used == m {
			return true
		}
	}
	return false
}

// handyLaws gives the laws of a module that proofs may need without a call their meaning for
// the types that all functions of the module that they speak of are used with.
func (c *checker) handyLaws(m *module) {
	for _, args := range c.usedWith[m] {
		for _, t := range m.specs {
			if !t.Law || t.about != nil || len(t.params) != len(args) || slices.ContainsFunc(t.params, func(p typeParam) bool { return p.sig != nil }) {
				continue
			}
			if some, all := c.allUsed(m, slices.Concat(t.Requires, t.Checks), args); some && all {
				if f := m.proofOf(t.Name); f != nil && !f.Missing {
					c.fn(f, args)
				}
			}
		}
	}
}

// allUsed says that what a law says is about functions of its module, all of which are used
// with these types.
func (c *checker) allUsed(m *module, says []*core.Expr, args []*core.Type) (some, all bool) {
	all = true
	for _, e := range says {
		visit(e, func(e *core.Expr) {
			if n := m.full(e.Name); c.defs[n] != nil && e.Kind != core.Var && e.Kind != core.Method {
				some, all = true, all && c.prog.Def(instanceName(n, args)) != nil
			}
		})
	}
	return some, all
}

// proofOf finds what proves a law of the module.
func (m *module) proofOf(law string) *fnDecl {
	i := slices.IndexFunc(m.fns, func(f *fnDecl) bool { return f.Proof && f.Self == "" && f.Name == law })
	if i < 0 {
		return nil
	}
	return m.fns[i]
}

// specOnly keeps a specification from resting on what the implementer wrote.
func (c *checker) specOnly(pos core.Pos, t *core.Type) {
	if t.Elem != nil {
		c.specOnly(pos, t.Elem)
	}
	if c.functional(t) {
		for _, a := range t.Args {
			c.specOnly(pos, a)
		}
		return
	}
	if t.Kind != core.Named || c.prog.Type(t.Name).Opaque {
		return
	}
	if c.made[t.Name].of.logic == nil {
		core.Fail(pos, "weakened-spec", "a promise cannot use %s, which another file declares", t.Name)
	}
	for _, a := range t.Args {
		c.specOnly(pos, a)
	}
}

// lawsOfTypes makes the laws that a type of spec.sa promises, because it says
// there which interface it implements, laws of all its values, and not only of
// those that its impl can stand for: promises speak of the former.
func (c *checker) lawsOfTypes(m *module) {
	c.at = context{mod: m}
	for _, d := range m.machine {
		short, apart := strings.CutSuffix(d.Name, stored)
		if !apart {
			continue
		}
		e := c.types[m.full(short)]
		if e == nil || e.logic == nil || e.logic.alias != nil {
			continue
		}
		for _, n := range e.logic.implements {
			for _, p := range c.interfaceOf(&n).fns {
				f := c.fns[m.full(d.Name+"."+p.Name)]
				if f == nil || !f.Proof || !p.Proof {
					continue
				}
				delete(c.fns, m.full(f.Name))
				self := *f.Params[0].Type
				f.Self, f.Name, self.Name = short, short+"."+p.Name, short
				f.Params[0].Type = &self
				c.fns[m.full(f.Name)] = f
			}
		}
	}
}

// delivers requires a type to have what an interface promises.
func (c *checker) delivers(d *typeDecl, of *interfaceDecl) {
	missing := func(what, name string) {
		core.Fail(d.Pos, "missing-method", "%s implements %s, so it needs %s %s%s", strings.TrimSuffix(d.Name, stored), of.name, what, name, c.calledBefore(d, of, name))
	}
	if of.open() {
		for _, f := range of.fns {
			e := c.types[d.mod.full(d.Name)]
			names := c.forms(e, f.Name)
			for _, n := range names {
				if g := c.methodOf(e, n); g != nil && !g.Proof {
					c.anyFn(g) // also if this module has no use for it
				}
			}
			if names == nil && c.methodOf(e, f.Name) == nil {
				missing("fn", f.Name)
			}
		}
		return
	}
	for _, f := range of.defs {
		owner := d.Name
		if b := builtinTypes[owner]; b != nil {
			owner = methodsOf(b.Logic(), false)
		}
		if d.twin != nil && f.gives(selfType) {
			owner = strings.TrimSuffix(owner, stored)
		}
		if c.defs[d.mod.full(owner+"."+f.Name)] == nil {
			missing("fn", f.Name)
		}
	}
	for _, f := range of.fns {
		if f.Name == core.GivenUp {
			c.givenUp(d)
			continue
		}
		what := "fn"
		if f.Proof {
			what = "proof"
		}
		g := c.methodOf(c.types[d.mod.full(d.Name)], f.Name)
		if g == nil && f.Proof {
			g = c.fns[d.mod.full(strings.TrimSuffix(d.Name, stored)+"."+f.Name)]
		}
		if g == nil && f.Proof && c.mistakes != nil && c.mistakes.needs != nil {
			at := d.Pos
			if e := c.types[d.mod.full(strings.TrimSuffix(d.Name, stored))]; e != nil && e.logic != nil {
				at = e.logic.Pos // where spec.sa says that it implements this
			}
			c.mistakes.needs.proves(at, d, of, f)
		} else if g == nil || g.Proof != f.Proof {
			missing(what, f.Name)
		}
	}
}

// promises lists the interfaces that a type implements.
func (c *checker) promises(e *typeEntry, visit func(of *interfaceDecl)) {
	if e == nil {
		return
	}
	d := e.machine
	if d == nil {
		d = e.logic
	}
	for _, n := range d.implements {
		c.in(context{mod: d.mod}, func() { visit(c.interfaceOf(&n)) })
	}
}

// adoptDef makes a def of a type show what the interfaces of the type promise
// of it, because generic code relies on that.
func (c *checker) adoptDef(d *core.Def, t *defDecl, args []*core.Type) {
	of, short, method := strings.Cut(t.Name, ".")
	e := c.types[t.mod.full(of)]
	if !method || e == nil || t.self != nil || builtinTypes[of] != nil || of == listWord {
		return // delivers looks at those of the language's own types
	}
	c.promisesOfAll(e, func(i *interfaceDecl) {
		for _, p := range i.defs {
			if plainName(short) != p.Name || p.Name != short && !i.operates(p.Name) {
				continue
			}
			self := (*core.Type)(nil)
			if of == mapType {
				self = c.mapOf(t.Pos, args[:len(e.params)])
			} else {
				self = c.instance(t.Pos, e, args[:len(e.params)], false)
			}
			if i.operates(p.Name) {
				c.adoptSignOf(d, t, self)
			}
			if i.open() || p.Name != short {
				continue
			}
			c.in(context{mod: i.mod, args: map[string]*core.Type{selfType: self}}, func() {
				ps := c.params(p.decl, p.Params, false)
				result := c.resolve(p.Pos, p.Result, false)
				if !core.Same(result, d.Result) || !slices.EqualFunc(ps, d.Params, func(a, b core.Param) bool { return core.Same(a.Type, b.Type) }) {
					core.Fail(t.Pos, "signature", "%s needs the parameters and the result that %s gives it", t.Name, i.name)
				}
				c.begin(append(ps, core.Param{Name: p.ResultName, Type: result}), d.Pos)
				for k, q := range d.Params {
					c.scope[ps[k].Name].id = q.Name
				}
				c.scope[p.ResultName].id = d.ResultName
				for _, x := range p.Checks {
					d.Checks = append(d.Checks, c.ghost(duplicate(x), boolean))
				}
				c.calls[d.Name] = append(c.calls[d.Name], c.called...)
				c.promised[d.Name] = append(c.promised[d.Name], c.called...)
			})
		}
	})
}

// ofCode stands ahead of the name of a function where the name of a def may stand as
// well, since the two can have one name.
const ofCode = "fn "

// origin remembers which declaration a function or a def came from.
func (c *checker) origin(name string, decl any, instance bool) {
	c.source[name] = decl
	if !instance {
		c.generic[decl] = strings.TrimPrefix(name, ofCode)
	}
}

// around refuses a circle that closes only for particular types. That calls
// lead to smaller cases is shown for generic code as it stands, where a method
// that an interface promises is no part of any circle. One that chooses by the
// type of a value may be, for terms.go shows that this ends. of is ofCode for functions.
func (c *checker) around(pos core.Pos, of, name string, instance bool, group map[string]int, calls map[string][]string) {
	if !instance || c.chosen != nil {
		return
	}
	chooses := func(name string) bool { return c.mixes[name[:max(0, strings.LastIndexByte(name, '.'))]] != nil }
	if chooses(name) {
		return
	}
	plain := c.generic[c.source[of+name]]
	for _, n := range calls[name] {
		if g, ok := group[n]; !ok || g != group[name] {
			continue
		}
		found := false
		for _, m := range calls[plain] {
			if m == n || c.source[of+m] == c.source[of+n] && !chooses(m) && !chooses(n) {
				found = true
				if group[m] != group[plain] {
					found = false
					break
				}
			}
		}
		if !found {
			core.Fail(pos, "termination", "%s and %s call each other through an interface, so nothing shows that this ends", name, n)
		}
	}
}

// owned refuses types that look into the memory of others where their
// interface promises that they do not.
func (c *checker) owned() {
	for _, d := range c.prog.Types {
		if args := c.made[d.Name].args; len(args) > 0 && c.general(args) {
			continue // what it holds is seen where the type is used
		}
		c.promises(c.made[d.Name].of, func(of *interfaceDecl) {
			if c.prog.Views(&core.Type{Kind: core.Named, Name: d.Name}) {
				core.Fail(d.Pos, "reference", "%s holds a view, so it cannot implement %s", d.Name, of.name)
			}
		})
	}
}

// layouts gives the fields that may hold a value of the type that they are part
// of memory of their own, and refuses types that have no values, because each
// would need another one first.
func (c *checker) layouts() {
	// parts visits the types that lie within a value of type t.
	parts := func(d *core.TypeDecl, visit func(f *core.Param, of *core.TypeDecl)) {
		for v := range d.Machine {
			for i := range d.Machine[v].Fields {
				if f := &d.Machine[v].Fields[i]; f.Type.Kind == core.Named && !f.Ghost {
					visit(f, c.prog.Type(f.Type.Name))
				}
			}
		}
	}
	for _, d := range c.prog.Types {
		if d.Shared && d.Machine != nil {
			d.Machine[0].Fields[0].Boxed = true
		}
	}
	// Types without arguments come first, so that Option[T] stays as it is.
	for _, plain := range []bool{true, false} {
		for _, d := range c.prog.Types {
			if (len(c.made[d.Name].args) == 0) != plain {
				continue
			}
			parts(d, func(f *core.Param, of *core.TypeDecl) {
				seen := map[*core.TypeDecl]bool{}
				var leads func(from *core.TypeDecl) bool
				leads = func(from *core.TypeDecl) bool {
					if from == d {
						return true
					}
					if seen[from] {
						return false
					}
					seen[from] = true
					found := false
					parts(from, func(f *core.Param, of *core.TypeDecl) { found = found || !f.Boxed && leads(of) })
					return found
				}
				f.Boxed = f.Boxed || leads(of)
			})
		}
	}
	if c.chosen != nil { // a value of an interface may be of a type that was left out
		return
	}
	made := c.firsts()
	for _, d := range c.prog.Types {
		if !made[d] {
			core.Fail(d.Pos, "type", "%s always contains another one, so there is no first; hold it in an Option, a List or a Map", d.Name)
		}
	}
}

// firsts gives the types of which there can be a first value, that needs no other one of them. What
// a value stands for and what it holds in proofs alone counts too: where every value needs another
// one, a proof by size shows whatever an interface promises, and proofs take it that some value
// keeps that. Functions promise nothing, so of a type of functions that are kept nobody asks for the
// first: others may have it.
func (c *checker) firsts() map[*core.TypeDecl]bool {
	made := map[*core.TypeDecl]bool{}
	some := func(vs []core.Variant) bool {
		return len(vs) == 0 || slices.ContainsFunc(vs, func(v core.Variant) bool {
			return !slices.ContainsFunc(v.Fields, func(f core.Param) bool { return !c.isIn(f.Type, made) })
		})
	}
	for again := true; again; {
		again = false
		for _, d := range c.prog.Types {
			if made[d] {
				continue
			}
			ok := c.functional(named(d.Name)) || some(d.Machine) && some(d.Logic) && (d.Model == nil || c.isIn(d.Model.Type, made))
			if m := c.mixes[d.Name]; ok && m != nil && m.of.sig == nil && len(m.cases) > 0 {
				ok = c.hasFirst(m, made)
			}
			if ok {
				made[d], again = true, true
			}
		}
	}
	return made
}

// isIn says whether there can be a first value of a type, as firsts has it.
func (c *checker) isIn(t *core.Type, made map[*core.TypeDecl]bool) bool {
	return t.Kind != core.Named || made[c.prog.Type(t.Name)]
}

// requirements says for which defs their require may count, and lets these come after
// what it speaks of. Those are the ones that call what promises something only
// within a require, as they stand or for any type.
func (c *checker) requirements() {
	leans := func(name string) bool {
		return slices.ContainsFunc(c.calls[name], func(n string) bool { d := c.prog.Def(n); return d != nil && d.Partial })
	}
	for _, d := range c.prog.Defs {
		if d.Instance {
			d.Generic = c.generic[c.source[d.Name]]
		}
		if d.Requires == nil {
			continue
		}
		if !leans(d.Name) && !(d.Instance && leans(d.Generic)) {
			d.Requires = nil
			continue
		}
		c.calls[d.Name] = append(c.calls[d.Name], c.required[d.Name]...)
	}
}

// invariants lets a def come after what the invariants of its parameters speak of, because
// what it promises may rest on them. Where that leads in a circle, with all such invariants
// counted, no def of the circle rests on them, so it does not matter which one comes first.
// The circle is looked for ahead of given, which parts circles, and whoever makes a nameless
// function leads to it here, whether what is given it calls it or not.
func (c *checker) invariants() {
	in := circles{lent: c.lentDefs()}
	rests, of := map[string][]string{}, map[string][]string{}
	for n, calls := range c.calls {
		rests[n] = in.made(calls)
	}
	for _, d := range c.prog.Defs {
		for _, p := range d.Params {
			if p.Free || p.Type.Kind != core.Named {
				continue
			}
			for _, x := range c.prog.Type(p.Type.Name).Always {
				for _, n := range in.made(callees(x)) {
					if by := c.prog.Def(n); by != nil && !by.Opaque && !slices.Contains(of[d.Name], n) {
						of[d.Name] = append(of[d.Name], n)
					}
				}
			}
		}
		rests[d.Name] = slices.Concat(rests[d.Name], of[d.Name])
	}
	_, circle := components(len(c.prog.Defs), func(i int) string { return c.prog.Defs[i].Name }, rests)
	for _, d := range c.prog.Defs {
		d.Circular = nil
		for _, n := range of[d.Name] {
			if circle[n] == circle[d.Name] {
				d.Circular = append(d.Circular, n)
			} else {
				c.calls[d.Name] = append(c.calls[d.Name], n)
			}
		}
	}
}

func (c *checker) sortDefs() {
	c.requirements()
	c.invariants()
	sort := func() ([]int, map[string]int) {
		return components(len(c.prog.Defs), func(i int) string { return c.prog.Defs[i].Name }, c.calls)
	}
	if _, group := sort(); c.together(group) {
		c.invariants()
	}
	c.meanings()
	order, group := sort()
	c.unproved(group)
	names := make([]string, len(c.prog.Defs))
	for i, d := range c.prog.Defs {
		names[i] = d.Name
	}
	in := given(names, circles{order: order, group: group, calls: c.calls}, c.lentDefs(), func(of, name string) {
		c.prog.Type(of).Lends, c.prog.Def(name).Lent = name, true
	})
	order, group = in.order, in.group
	c.smallerDefs(in)
	c.nested(in)
	sorted := make([]*core.Def, len(order))
	for at, i := range order {
		d := c.prog.Defs[i]
		d.Group = group[d.Name]
		sorted[at] = d
		c.tried(func() {
			for _, n := range in.made(c.promised[d.Name]) {
				// While a group is proved, its defs are names of which nothing is
				// known, so a list may say that it holds what they give.
				if group[n] == group[d.Name] && c.over[d.Name] == "" {
					core.Fail(d.Checks[0].Pos, "termination", "a check of %s cannot use %s, which depends on it", d.Name, n)
				}
			}
			for _, n := range in.made(c.required[d.Name]) {
				if d.Requires != nil && group[n] == group[d.Name] {
					core.Fail(d.Requires[0].Pos, "termination", "the require of %s cannot use %s, which depends on it", d.Name, n)
				}
			}
			if c.around(d.Pos, "", d.Name, d.Instance, group, in.calls); d.Constant {
				fromItself(d.Pos, d.Name, group, in.calls)
			}
			recursion(d.Pos, d.Name, d.Decreases, group, in.calls, func(n string) []*core.Expr { return c.prog.Def(n).Decreases },
				func() string { return c.shrinks(d.Name, d.Params, group, d.Body, nil) })
		})
	}
	c.prog.Defs = sorted
}

func (c *checker) sortFns() {
	calls := map[string][]string{}
	for _, f := range c.prog.Fns {
		calls[f.Name] = c.calls["fn "+f.Name]
	}
	order, group := components(len(c.prog.Fns), func(i int) string { return c.prog.Fns[i].Name }, calls)
	names := make([]string, len(c.prog.Fns))
	for i, f := range c.prog.Fns {
		names[i] = f.Name
	}
	in := given(names, circles{order: order, group: group, calls: calls}, c.lentFns(), func(of, name string) {
		c.prog.Type(of).Lends, c.prog.Fn(name).Lent = name, true
	})
	c.smallerFns(in.group, in.calls)
	for _, f := range c.prog.Fns {
		f.Group, f.Calls = in.group[f.Name], calledOnly(calls[f.Name])
		c.tried(func() {
			if c.around(f.Pos, ofCode, f.Name, f.Instance, in.group, in.calls); f.Constant {
				fromItself(f.Pos, f.Name, in.group, in.calls)
			}
			recursion(f.Pos, f.Name, f.Decreases, in.group, in.calls, func(n string) []*core.Expr { return c.prog.Fn(n).Decreases },
				func() string { return c.shrinks(f.Name, f.Params, in.group, nil, f.Body) })
		})
	}
	for _, w := range c.waiting {
		if !slices.ContainsFunc(w.calls, func(n string) bool { f := c.prog.Fn(n); return f != nil && !f.Proof && !c.prog.Sure(f) }) {
			core.Fail(w.pos, "termination", "this loop waits for nothing outside of the program, so it needs a decreases line")
		}
	}
}

func recursion(pos core.Pos, name string, own []*core.Expr, group map[string]int, calls map[string][]string, of func(string) []*core.Expr, shrinks func() string) {
	for _, n := range calls[name] {
		if g, ok := group[n]; !ok || g != group[name] {
			continue
		}
		if own == nil {
			if p := shrinks(); p != "" {
				core.Fail(pos, "termination", "%s can call itself, so it needs a decreases line; each call gets a part of %s, so write decreases size(%s)", name, p, p)
			}
			core.Fail(pos, "termination", "%s can call itself, so it needs a decreases line", name)
		}
		if of(n) != nil && len(of(n)) != len(own) {
			core.Fail(pos, "termination", "%s and %s call each other, so their decreases clauses need one length", name, n)
		}
	}
}

// components orders names so that each comes after what it calls, and numbers
// the groups of names that call each other.
func components(n int, name func(int) string, calls map[string][]string) ([]int, map[string]int) {
	at := map[string]int{}
	for i := 0; i < n; i++ {
		at[name(i)] = i
	}
	index, low, on := map[int]int{}, map[int]int{}, map[int]bool{}
	var stack, order []int
	group := map[string]int{}
	groups := 0
	var visit func(i int)
	visit = func(i int) {
		index[i], low[i], on[i] = len(index)+1, len(index)+1, true
		stack = append(stack, i)
		for _, m := range calls[name(i)] {
			j, ok := at[m]
			if !ok {
				continue
			}
			if index[j] == 0 {
				visit(j)
				low[i] = min(low[i], low[j])
			} else if on[j] {
				low[i] = min(low[i], index[j])
			}
		}
		if low[i] != index[i] {
			return
		}
		groups++
		for {
			j := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			on[j] = false
			group[name(j)] = groups
			order = append(order, j)
			if j == i {
				return
			}
		}
	}
	for i := 0; i < n; i++ {
		if index[i] == 0 {
			visit(i)
		}
	}
	return order, group
}
