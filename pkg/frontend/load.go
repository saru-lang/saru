package frontend

import (
	"math/big"
	"sort"
	"strings"

	"github.com/saltbo/attest/pkg/core"
)

// Library returns the files of a module named in a use line, or nil.
type Library func(module string) map[string]string

// Load parses and checks a package. Names ending in .spec hold the
// specification language, names ending in .impl the implementation language.
func Load(files map[string]string, lib Library) (prog *core.Program, diag *core.Diagnostic) {
	defer core.Catch(&diag)
	src := &source{consts: map[string]*big.Int{}, link: map[*core.Fn]token{}}
	seen := map[string]bool{}
	parse(src, files)
	for i := 0; i < len(src.uses); i++ {
		u := src.uses[i]
		if seen[u.text] {
			continue
		}
		seen[u.text] = true
		found := lib(u.text)
		if found == nil {
			core.Fail(u.pos, "unknown-module", "there is no module named %s", strings.ReplaceAll(u.text, "/", "."))
		}
		parse(src, found)
	}
	c := &checker{src: src, prog: &core.Program{Specs: src.specs, Defs: src.defs, Fns: src.fns}, variants: map[string]variantRef{}}
	c.types()
	c.prog.Index()
	c.layouts()
	c.callable()
	c.definitions()
	c.functions()
	return c.prog, nil
}

func parse(src *source, files map[string]string) {
	var names []string
	for n := range files {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		p := &parser{toks: lex(n, files[n])}
		if strings.HasSuffix(n, ".spec") {
			p.specFile(src)
		} else {
			p.implFile(src)
		}
	}
}

type variantRef struct {
	decl *core.TypeDecl
	at   int
}

// types pairs each stored type with its mathematical counterpart. A type the
// spec declares and the implementation stores must have one shape.
func (c *checker) types() {
	logic := map[string]*core.TypeDecl{}
	add := func(d *core.TypeDecl) {
		logic[d.Name] = d
		c.prog.Types = append(c.prog.Types, d)
		for i, v := range d.Logic {
			if _, dup := c.variants[v.Name]; dup {
				core.Fail(d.Pos, "duplicate", "constructor %s is declared twice", v.Name)
			}
			c.variants[v.Name] = variantRef{d, i}
		}
	}
	for _, d := range c.src.logic {
		if logic[d.Name] != nil {
			core.Fail(d.Pos, "duplicate", "type %s is declared twice", d.Name)
		}
		add(d)
	}
	c.specTypes = len(c.prog.Types)
	for _, m := range c.src.machine {
		var shape []core.Variant
		for _, v := range m.Machine {
			w := core.Variant{Name: v.Name}
			for _, f := range v.Fields {
				if f.Mode != core.Own {
					core.Fail(m.Pos, "reference", "a reference cannot be stored in a field")
				}
				w.Fields = append(w.Fields, core.Param{Name: f.Name, Type: f.Type.Logic()})
			}
			shape = append(shape, w)
		}
		d := logic[m.Name]
		if d == nil {
			m.Logic = shape
			add(m)
			continue
		}
		if d.Machine != nil {
			core.Fail(m.Pos, "duplicate", "type %s is stored in two ways", m.Name)
		}
		if d.Struct != m.Struct || !sameShape(d.Logic, shape) {
			core.Fail(m.Pos, "type", "%s must have the constructors and fields its spec gives it", m.Name)
		}
		d.Machine = m.Machine
	}
}

func sameShape(a, b []core.Variant) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Name != b[i].Name || len(a[i].Fields) != len(b[i].Fields) {
			return false
		}
		for k, f := range a[i].Fields {
			if g := b[i].Fields[k]; f.Name != g.Name || !core.Same(f.Type, g.Type) {
				return false
			}
		}
	}
	return true
}

func (c *checker) known(pos core.Pos, t *core.Type, machine bool) {
	if t.Elem != nil {
		c.known(pos, t.Elem, machine)
	}
	if t.Kind != core.Named {
		return
	}
	d := c.prog.Type(t.Name)
	if d == nil {
		core.Fail(pos, "unknown-type", "there is no type named %s", t.Name)
	}
	if machine && d.Machine == nil {
		core.Fail(pos, "unknown-type", "%s has no struct or enum in the implementation", t.Name)
	}
}

// layouts refuses types that name unknown types or would hold themselves.
func (c *checker) layouts() {
	for i, d := range c.prog.Types {
		for _, v := range d.Logic {
			for _, f := range v.Fields {
				c.known(d.Pos, f.Type, false)
				if i < c.specTypes {
					c.specOnly(d.Pos, f.Type)
				}
			}
		}
		for _, v := range d.Machine {
			for _, f := range v.Fields {
				c.known(d.Pos, f.Type, true)
			}
		}
	}
	state := map[string]int{}
	var visit func(d *core.TypeDecl)
	visit = func(d *core.TypeDecl) {
		if state[d.Name] == 1 {
			core.Fail(d.Pos, "type", "%s contains itself, so it has no size; hold it in a Vec", d.Name)
		}
		if state[d.Name] == 2 {
			return
		}
		state[d.Name] = 1
		for _, v := range d.Machine {
			for _, f := range v.Fields {
				if f.Type.Kind == core.Named {
					visit(c.prog.Type(f.Type.Name))
				}
			}
		}
		state[d.Name] = 2
	}
	for _, d := range c.prog.Types {
		visit(d)
	}
}

// specOnly keeps a specification from resting on what the implementer wrote.
func (c *checker) specOnly(pos core.Pos, t *core.Type) {
	if t.Elem != nil {
		c.specOnly(pos, t.Elem)
	}
	if t.Kind != core.Named {
		return
	}
	for _, d := range c.prog.Types[:c.specTypes] {
		if d.Name == t.Name {
			return
		}
	}
	core.Fail(pos, "weakened-spec", "a spec cannot use %s, which the implementation declares", t.Name)
}

// callable makes each spec that computes its answer a def of the same name, so
// that laws and other specs can speak of it.
func (c *checker) callable() {
	for _, s := range c.prog.Specs {
		if s.Returns == nil || c.prog.Def(s.Name) != nil {
			continue
		}
		c.prog.Defs = append(c.prog.Defs, &core.Def{
			Pos: s.Pos, Name: s.Name, Params: s.Params, Result: s.Result.Type, ResultName: s.Result.Name,
			Decreases: s.Decreases, Body: duplicate(s.Returns),
		})
	}
	c.prog.Index()
}

func (c *checker) definitions() {
	names := map[string]bool{}
	for _, d := range c.prog.Defs {
		if names[d.Name] {
			core.Fail(d.Pos, "duplicate", "def %s is declared twice", d.Name)
		}
		names[d.Name] = true
		for _, p := range d.Params {
			c.known(d.Pos, p.Type, false)
		}
		c.known(d.Pos, d.Result, false)
	}
	calls, promised := map[string][]string{}, map[string][]string{}
	for _, d := range c.prog.Defs {
		c.begin(d.Params, d.Pos)
		c.measure(d.Decreases)
		c.spec = !d.Ghost
		d.Body = c.ghost(d.Body, d.Result)
		calls[d.Name] = c.called
		c.begin(append(append([]core.Param{}, d.Params...), core.Param{Name: d.ResultName, Type: d.Result}), d.Pos)
		c.spec = !d.Ghost
		for i, e := range d.Checks {
			d.Checks[i] = c.ghost(e, boolean)
		}
		calls[d.Name] = append(calls[d.Name], c.called...)
		promised[d.Name] = c.called
	}
	order, group := components(len(c.prog.Defs), func(i int) string { return c.prog.Defs[i].Name }, calls)
	sorted := make([]*core.Def, len(order))
	for at, i := range order {
		d := c.prog.Defs[i]
		d.Group = group[d.Name]
		sorted[at] = d
		for _, n := range promised[d.Name] {
			if group[n] == group[d.Name] {
				core.Fail(d.Checks[0].Pos, "termination", "a check of %s cannot use %s, which depends on it", d.Name, n)
			}
		}
		recursion(d.Pos, d.Name, d.Decreases, group, calls, func(n string) []*core.Expr { return c.prog.Def(n).Decreases })
	}
	c.prog.Defs = sorted
	names = map[string]bool{}
	for _, s := range c.prog.Specs {
		if names[s.Name] {
			core.Fail(s.Pos, "duplicate", "spec %s is declared twice", s.Name)
		}
		names[s.Name] = true
		c.declareSpec(s)
	}
}

func recursion(pos core.Pos, name string, own []*core.Expr, group map[string]int, calls map[string][]string, of func(string) []*core.Expr) {
	for _, n := range calls[name] {
		if group[n] != group[name] {
			continue
		}
		if own == nil {
			core.Fail(pos, "termination", "%s can call itself, so it needs a decreases clause", name)
		}
		if len(of(n)) != len(own) {
			core.Fail(pos, "termination", "%s and %s call each other, so their decreases clauses need one length", name, n)
		}
	}
}

func (c *checker) declareSpec(s *core.Spec) {
	for _, p := range append([]core.Param{s.Result}, s.Params...) {
		c.known(s.Pos, p.Type, false)
		c.specOnly(s.Pos, p.Type)
	}
	c.begin(s.Params, s.Pos)
	c.spec = true
	for i, e := range s.Requires {
		s.Requires[i] = c.ghost(e, boolean)
	}
	if s.Returns != nil {
		s.Returns = c.ghost(s.Returns, s.Result.Type)
		return
	}
	if !s.Law {
		c.begin(append(append([]core.Param{}, s.Params...), s.Result), s.Pos)
		c.spec = true
	}
	for i, e := range s.Checks {
		s.Checks[i] = c.ghost(e, boolean)
	}
}

func (c *checker) functions() {
	names := map[string]bool{}
	for _, f := range c.prog.Fns {
		if names[f.Name] {
			core.Fail(f.Pos, "duplicate", "fn %s is declared twice", f.Name)
		}
		names[f.Name] = true
		for _, p := range f.Params {
			c.known(f.Pos, p.Type, !f.Proof)
		}
		c.known(f.Pos, f.Result, true)
		if n, ok := c.src.link[f]; ok {
			f.Implements = c.prog.Spec(n.text)
			if f.Implements == nil {
				core.Fail(n.pos, "unknown-spec", "there is no spec named %s", n.text)
			}
			c.implements(f)
		}
	}
	calls := map[string][]string{}
	for _, f := range c.prog.Fns {
		c.fn(f)
		calls[f.Name] = c.called
	}
	_, group := components(len(c.prog.Fns), func(i int) string { return c.prog.Fns[i].Name }, calls)
	for _, f := range c.prog.Fns {
		f.Group = group[f.Name]
		recursion(f.Pos, f.Name, f.Decreases, group, calls, func(n string) []*core.Expr { return c.prog.Fn(n).Decreases })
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
