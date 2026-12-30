package frontend

import (
	"cmp"
	"fmt"
	"maps"
	"math"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// cases reads the cases of a match, each with what body makes of it.
func (p *parser) arms(of int, body func(a *core.Arm, of int), out *[]*core.Arm) {
	p.block(of, func() {
		at := p.expect("case")
		var names []token
		pat := p.pattern(&names)
		a := &core.Arm{Pos: pat.Pos, Name: pat.Name}
		p.enter()
		for _, n := range names {
			p.know(n, false)
			a.Binds = append(a.Binds, n.text)
		}
		if p.accept("if") {
			a.Guard = p.expr()
			if tries(a.Guard) {
				misplacedTry(a.Guard.Pos)
			}
		}
		if a.Guard != nil || !plainly(pat) {
			a.Name, a.Pattern = "", pat
		} else {
			a.Binds = nil
			if pat.Kind == core.Anything {
				a.Name = unwanted
			}
			for _, f := range pat.Of {
				a.Binds = append(a.Binds, orUnwanted(f.Name))
			}
		}
		p.beside = true
		body(a, at.col)
		p.leave()
		*out = append(*out, a)
	})
}

func orUnwanted(name string) string {
	if name == "" {
		return unwanted
	}
	return name
}

// plainly says that a pattern is a constructor with names for its fields, or
// takes anything without a name.
func plainly(pat *core.Pattern) bool {
	if pat.Kind == core.Anything {
		return pat.Name == ""
	}
	return pat.Kind == core.Made && !slices.ContainsFunc(pat.Of, func(f *core.Pattern) bool { return f.Kind != core.Anything })
}

// pattern reads what a value has to look like, and adds the names in it.
func (p *parser) pattern(names *[]token) *core.Pattern {
	from, bars := p.at, []int(nil)
	first := p.shape(names)
	if !p.is("|") {
		return first
	}
	either := &core.Pattern{Kind: core.Either, Pos: first.Pos, Of: []*core.Pattern{first}}
	for p.is("|") {
		bars = append(bars, p.at)
		at := p.next()
		var here []token
		either.Of = append(either.Of, p.shape(&here))
		text := func(ns []token) (out []string) {
			for _, n := range ns {
				out = append(out, n.text)
			}
			slices.Sort(out)
			return out
		}
		if a, b := text(patternNames(first)), text(here); !slices.Equal(a, b) {
			core.Fail(at.pos, "syntax", "each side of | gives the same names, and here they are (%s) and (%s)", strings.Join(a, ", "), strings.Join(b, ", "))
		}
	}
	p.out.joined(from, p.at, bars)
	return either
}

func isConst(name string, pos core.Pos) {
	core.Fail(pos, "duplicate", "%s is a constant, and a name in a pattern is a new one; write case x if x == %s", name, name)
}

func patternNames(pat *core.Pattern) (out []token) {
	if pat.Kind == core.Anything && pat.Name != "" {
		return []token{{text: pat.Name, pos: pat.Pos}}
	}
	if pat.Kind == core.Either {
		return patternNames(pat.Of[0])
	}
	for _, f := range pat.Of {
		out = append(out, patternNames(f)...)
	}
	return out
}

func (p *parser) shape(names *[]token) *core.Pattern {
	t := p.peek()
	pat := &core.Pattern{Pos: t.pos}
	switch {
	case t.kind == 'd' || t.kind == 't' || t.kind == 'c' || p.is("-") || p.is("true") || p.is("false"):
		pat.Kind, pat.Is = core.Equal, p.unary()
		return pat
	case t.kind == 'f' || t.kind == 'w':
		core.Fail(t.pos, "syntax", "a pattern holds names, whole numbers and texts; compare other values behind an if")
	case p.is("("):
		pat.Kind = core.Made
		p.list("(", ")", func() { pat.Of = append(pat.Of, p.pattern(names)) })
		if len(pat.Of) < 2 {
			core.Fail(t.pos, "syntax", "a pattern needs no brackets around it")
		}
		enough(t.pos, len(pat.Of))
		pat.Name = severalOf(len(pat.Of))
		return pat
	}
	n := p.path()
	p.valued(n)
	if last := n.text[strings.LastIndexByte(n.text, '.')+1:]; !capital(last) && !p.is("(") {
		if last != n.text {
			core.Fail(n.pos, "syntax", "%s is no constructor; compare with a value behind an if, as in case x if x == %s", n.text, n.text)
		}
		p.out.declares(p.at - 1)
		if p.src.consts[n.text] != nil {
			isConst(n.text, n.pos)
		}
		if n.text != unwanted {
			for _, m := range *names {
				if m.text == n.text {
					core.Fail(n.pos, "duplicate", "%s is given twice", n.text)
				}
			}
			pat.Name, *names = n.text, append(*names, n)
		}
		return pat
	}
	pat.Kind, pat.Name = core.Made, n.text
	if p.is("(") {
		p.list("(", ")", func() { pat.Of = append(pat.Of, p.pattern(names)) })
	}
	return pat
}

// chosen reads the value that a statement gives to a name or to the caller,
// which may be that of a match. Behind a name, a case may leave the function with a
// value of its own instead, which given says is what the statement does anyway.
func (p *parser) chosen(of int, given bool) *core.Expr {
	t := p.peek()
	if !p.is("match") {
		return p.expr()
	}
	p.next()
	moves := p.accept("move")
	e := node(core.Case, t.pos, p.expr())
	e.Move = moves
	p.arms(of, func(a *core.Arm, of int) {
		p.block(of, func() {
			at := p.peek()
			if a.Result != nil {
				core.Fail(at.pos, "syntax", "each case of this match gives one value")
			}
			if !p.accept("return") {
				a.Result = p.expr()
				return
			}
			switch a.Result = node(core.Leave, at.pos); {
			case given:
				core.Fail(at.pos, "syntax", "return stands ahead of the match already, so each case has the value alone")
			case p.ghost:
				core.Fail(at.pos, "ghost", "each case gives a value here, because a proof returns nothing to leave with")
			case !p.peek().newline:
				a.Result.Args = []*core.Expr{p.expr()}
			}
		})
	}, &e.Arms)
	if !given && !slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return a.Result.Kind != core.Leave }) {
		core.Fail(t.pos, "syntax", "each case leaves the function, so nothing gives a value here; write the match without a name for its value")
	}
	return e
}

// leaves says that some case of a match leaves the function in place of giving a value.
func leaves(e *core.Expr) bool {
	return e.Kind == core.Case && slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return a.Result.Kind == core.Leave })
}

// chooses says that a statement of code takes its value from a match.
func chooses(s *core.Stmt) bool {
	return !s.Ghost && s.Expr != nil && s.Expr.Kind == core.Case && (s.Kind == core.Let || s.Kind == core.Assign || s.Kind == core.Return)
}

// split makes a statement that takes its value from a match a match whose cases
// give the value.
func split(s *core.Stmt) []*core.Stmt {
	e := s.Expr
	m := &core.Stmt{Kind: core.Match, Pos: e.Pos, Move: e.Move, Expr: e.Args[0]}
	give := *s
	out := []*core.Stmt{m}
	if s.Kind == core.Let {
		first := *s
		first.Expr, first.Later = nil, true
		out = []*core.Stmt{&first, m}
		give = core.Stmt{Kind: core.Assign, Pos: s.Pos, Place: node(core.Var, s.Pos), First: true}
		give.Place.Name = s.Name
	}
	for _, a := range e.Arms {
		g, arm := give, *a
		g.Place, g.Expr, arm.Result = duplicate(give.Place), a.Result, nil
		if a.Result.Kind == core.Leave {
			g = core.Stmt{Kind: core.Return, Pos: a.Result.Pos}
			if len(a.Result.Args) > 0 {
				g.Expr = a.Result.Args[0]
			}
		}
		arm.Body = []*core.Stmt{&g}
		m.Arms = append(m.Arms, &arm)
	}
	return out
}

// A match with patterns in patterns becomes several, one within the other, that
// each look at one value. rows has the cases that are left, with a pattern for
// each of the values.
type row struct {
	arm   *core.Arm
	pats  []*core.Pattern
	names []called
	used  *bool
}

// called is a name that a case gives to a value.
type called struct {
	as, value string
	moves     bool
}

// column is a value that a match looks at. If it moves, so do its parts.
type column struct {
	name  string
	typ   *core.Type
	moves bool
	ghost bool // it has no value when the program runs
}

// road is one step to find the case for a value.
type road struct {
	row   *row
	built map[string]*core.Expr // see matching.built
	no    *road                 // what follows a guard that does not hold, or a value that is another one
	yes   *road
	on    string
	moves bool
	takes bool // what moves has memory or a drop, which only one of the ways can give up
	is    *core.Expr
	of    []choice
}

type choice struct {
	pos   core.Pos
	name  string
	binds []string
	then  *road
}

type matching struct {
	c       *checker
	pos     core.Pos
	machine bool // whether the match is in code
	// built says how a value is made again of its parts, which have moved.
	built map[string]*core.Expr
	seen  map[string]string // what is known of each value, for a case that is missing
}

func intricate(arms []*core.Arm) bool {
	return slices.ContainsFunc(arms, func(a *core.Arm) bool { return a.Pattern != nil })
}

// waysOf plans a match on one value, or on several that stand beside each other.
func (c *checker) waysOf(pos core.Pos, on []column, arms []*core.Arm, machine bool) *road {
	m := &matching{c: c, pos: pos, machine: machine, built: map[string]*core.Expr{}, seen: map[string]string{}}
	root := on[0].name
	if len(on) > 1 {
		root = beside
		m.seen[root] = "(<" + strings.Join(namesOf(on), ">, <") + ">)"
	}
	var rows []*row
	for _, a := range arms {
		pat := a.Pattern
		if pat == nil {
			pat = &core.Pattern{Kind: core.Made, Pos: a.Pos, Name: a.Name}
			if a.Name == unwanted {
				pat = &core.Pattern{Pos: a.Pos}
			}
			for _, n := range a.Binds {
				if n == unwanted {
					n = ""
				}
				pat.Of = append(pat.Of, &core.Pattern{Pos: a.Pos, Name: n})
			}
		}
		for _, n := range patternNames(pat) {
			if c.at.mod.consts[n.text] != nil {
				isConst(n.text, n.pos)
			}
		}
		for _, one := range alternatives(pat) {
			rows = append(rows, &row{arm: a, pats: c.apiece(one, on), used: new(bool)})
		}
	}
	all := slices.Clone(rows)
	w := m.plan(rows, on, root)
	for _, r := range all {
		if !*r.used {
			core.Fail(r.pos(), "duplicate", "nothing is left for this case")
		}
	}
	return w
}

// beside stands for the values of a match that nothing puts together.
const beside = ".beside"

func namesOf(cols []column) (out []string) {
	for _, c := range cols {
		out = append(out, c.name)
	}
	return out
}

// apiece gives a pattern for each of the values of a match.
func (c *checker) apiece(pat *core.Pattern, on []column) []*core.Pattern {
	n := len(on)
	switch {
	case n == 1:
		return []*core.Pattern{pat}
	case pat.Kind == core.Anything:
		out := make([]*core.Pattern, n)
		for i := range out {
			out[i] = &core.Pattern{Pos: pat.Pos}
		}
		return out
	case pat.Kind != core.Made || !strings.HasPrefix(pat.Name, core.Several):
		core.Fail(pat.Pos, "type", "%d values stand behind match, so this needs a pattern for each, in brackets", n)
	case len(pat.Of) != n:
		core.Fail(pat.Pos, "type", "%d values stand behind match, and this pattern is for %d", n, len(pat.Of))
	}
	return pat.Of
}

func (r *row) pos() core.Pos {
	if r.arm.Pattern != nil {
		return r.arm.Pattern.Pos
	}
	return r.arm.Pos
}

// alternatives gives a pattern without | for each road to choose.
func alternatives(pat *core.Pattern) []*core.Pattern {
	if pat.Kind == core.Either {
		var out []*core.Pattern
		for _, p := range pat.Of {
			out = append(out, alternatives(p)...)
		}
		return out
	}
	out := []*core.Pattern{pat}
	for i, f := range pat.Of {
		ways := alternatives(f)
		if len(ways) == 1 && ways[0] == f {
			continue
		}
		var next []*core.Pattern
		for _, p := range out {
			for _, w := range ways {
				q := *p
				q.Of = slices.Clone(p.Of)
				q.Of[i] = w
				next = append(next, &q)
			}
		}
		out = next
	}
	return out
}

// known writes what is known of a value, as a pattern.
func (m *matching) known(name string) string {
	s, ok := m.seen[name]
	if !ok {
		return unwanted
	}
	for n := range m.seen {
		if strings.Contains(s, "<"+n+">") {
			s = strings.ReplaceAll(s, "<"+n+">", m.known(n))
		}
	}
	for i := strings.IndexByte(s, '<'); i >= 0; i = strings.IndexByte(s, '<') {
		s = s[:i] + unwanted + s[i+strings.IndexByte(s[i:], '>')+1:]
	}
	return s
}

func (m *matching) with(name, what string, run func() *road) *road {
	outer, built := m.seen, m.built
	m.seen = maps.Clone(outer)
	m.seen[name] = what
	defer func() { m.seen, m.built = outer, built }()
	return run()
}

func (m *matching) plan(rows []*row, cols []column, root string) *road {
	if len(rows) == 0 {
		left := m.known(root)
		if strings.Trim(left, "(_, )") == "" {
			core.Fail(m.pos, "missing-case", "the cases do not cover every value; end with case _ for the rest")
		}
		core.Fail(m.pos, "missing-case", "the match does not cover %s", left)
	}
	first := rows[0]
	at := slices.IndexFunc(first.pats, func(p *core.Pattern) bool { return p.Kind != core.Anything })
	if at < 0 {
		*first.used = true
		leaf := &row{arm: first.arm, names: slices.Clone(first.names), used: first.used}
		for i, p := range first.pats {
			if p.Name != "" {
				leaf.names = append(leaf.names, called{p.Name, cols[i].name, cols[i].moves})
			}
		}
		w := &road{row: leaf, built: m.built}
		if first.arm.Guard != nil {
			w.no = m.plan(rows[1:], cols, root)
		}
		return w
	}
	on := cols[at]
	// without gives a row that asks nothing more of the value, but names it.
	without := func(r *row, more []*core.Pattern) *row {
		q := *r
		if n := r.pats[at].Name; r.pats[at].Kind == core.Anything && n != "" {
			q.names = append(slices.Clone(r.names), called{n, on.name, on.moves})
		}
		q.pats = slices.Concat(r.pats[:at], more, r.pats[at+1:])
		return &q
	}
	pat := first.pats[at]
	if on.ghost {
		core.Fail(pat.Pos, "ghost", "this field exists only in proofs, so code cannot choose a case by what it has; write _ or a name in its place")
	}
	if pat.Kind == core.Equal {
		return m.equal(rows, cols, at, root, without)
	}
	return m.made(rows, cols, at, root, without)
}

// equal plans what to do with a value that some rows compare with a number, a
// text or a truth.
func (m *matching) equal(rows []*row, cols []column, at int, root string, without func(*row, []*core.Pattern) *row) *road {
	on, is := cols[at], rows[0].pats[at].Is
	m.fits(is, on.typ)
	rest := slices.Concat(cols[:at], cols[at+1:])
	var yes, no []*row
	truth := is.Kind == core.Truth
	for _, r := range rows {
		q := r.pats[at]
		if q.Kind == core.Made {
			core.Fail(q.Pos, "type", "%s is not a constructor of %s", q.Name, on.typ)
		}
		same := q.Kind == core.Equal && sameLiteral(q.Is, is)
		if q.Kind == core.Anything || same {
			yes = append(yes, without(r, nil))
		}
		switch {
		case truth && q.Kind == core.Equal && !same, truth && q.Kind == core.Anything:
			m.fitsAll(q, on.typ)
			no = append(no, without(r, nil))
		case !truth && !same:
			no = append(no, r)
		}
	}
	w := &road{on: on.name, is: is}
	w.yes = m.with(on.name, literalText(is), func() *road { return m.plan(yes, rest, root) })
	if truth {
		other := map[string]string{"True": "false", "False": "true"}[is.Name]
		w.no = m.with(on.name, other, func() *road { return m.plan(no, rest, root) })
	} else {
		w.no = m.with(on.name, unwanted, func() *road { return m.plan(no, cols, root) })
	}
	return w
}

func (m *matching) fitsAll(q *core.Pattern, t *core.Type) {
	if q.Kind == core.Equal {
		m.fits(q.Is, t)
	}
}

// fits requires a literal to be of the type of the value it is compared with.
func (m *matching) fits(is *core.Expr, t *core.Type) {
	ok := false
	switch is.Kind {
	case core.Truth:
		ok = t.Kind == core.Bool
	case core.Text:
		ok = t.IsSeq() && t.Elem.IsInt() || isString(t)
	default:
		ok = t.IsInt() || character(is) && isChar(t)
	}
	if !ok {
		core.Fail(is.Pos, "type", "%s is no value of %s", literalText(is), t)
	}
}

func sameLiteral(a, b *core.Expr) bool { return literalText(a) == literalText(b) }

func literalText(e *core.Expr) string {
	switch e.Kind {
	case core.Truth:
		return strings.ToLower(e.Name)
	case core.Text:
		return fmt.Sprintf("%q", e.Name)
	case core.Neg:
		return "-" + literalText(e.Args[0])
	case core.Num:
		return e.Num.String()
	}
	core.Fail(e.Pos, "syntax", "a pattern holds names, whole numbers and texts; compare other values behind an if")
	return ""
}

// made plans what to do with a value by its constructor.
func (m *matching) made(rows []*row, cols []column, at int, root string, without func(*row, []*core.Pattern) *row) *road {
	c, on := m.c, cols[at]
	if on.typ.Kind != core.Named {
		core.Fail(rows[0].pats[at].Pos, "type", "%s has no constructors", on.typ)
	}
	decl := c.prog.Type(on.typ.Name)
	fieldsOf := func(v int) []core.Param {
		if m.machine {
			return decl.Machine[v].Fields
		}
		return decl.Logic[v].Fields
	}
	// parts gives the patterns for the fields. Ok has none to give where it has
	// nothing to tell.
	parts := func(q *core.Pattern) []*core.Pattern {
		if kind, _ := c.outcome(on.typ); q.Name == "Ok" && kind == resultType && isVoid(c.made[on.typ.Name].args[0]) && len(q.Of) == 0 {
			return []*core.Pattern{{Pos: q.Pos}}
		}
		return q.Of
	}
	// A row that names a value whose parts move gets it made again of them, so
	// all of them need names.
	whole := on.moves && c.owns(on.typ) && slices.ContainsFunc(rows, func(r *row) bool {
		return len(r.names) > 0 || r.pats[at].Kind == core.Anything && r.pats[at].Name != ""
	})
	var order []int
	for _, r := range rows {
		q := r.pats[at]
		if q.Kind == core.Equal {
			m.fits(q.Is, on.typ)
		}
		if q.Kind != core.Made {
			continue
		}
		v := c.variant(q.Pos, on.typ, q.Name)
		n := len(decl.Logic[v].Fields)
		if of := parts(q); len(of) != n {
			core.Fail(q.Pos, "type", "%s has %d fields, the pattern names %d", q.Name, n, len(of))
		}
		if !slices.Contains(order, v) {
			order = append(order, v)
		}
	}
	if whole {
		for v := range decl.Logic {
			if !slices.Contains(order, v) {
				order = append(order, v)
			}
		}
	}
	w := &road{on: on.name, moves: on.moves, takes: on.moves && c.prog.Owns(on.typ)}
	for _, v := range order {
		fields := fieldsOf(v)
		var here []*row
		name := decl.Logic[v].Name
		name = name[strings.LastIndexByte(name, '.')+1:]
		for _, r := range rows {
			q := r.pats[at]
			switch {
			case q.Kind == core.Anything:
				blank := make([]*core.Pattern, len(fields))
				for i := range blank {
					blank[i] = &core.Pattern{Pos: q.Pos}
				}
				here = append(here, without(r, blank))
			case c.variant(q.Pos, on.typ, q.Name) == v:
				name = q.Name
				here = append(here, without(r, parts(q)))
			}
		}
		ch := choice{pos: rows[0].pats[at].Pos, name: name}
		var more []column
		shape := ""
		again := node(core.Make, m.pos)
		again.Type, again.Variant = on.typ, v
		for i, f := range fields {
			ghost := m.machine && f.Ghost
			col := column{unwanted, seenAs(f.Type), on.moves && !ghost, ghost}
			if whole || slices.ContainsFunc(here, func(r *row) bool { q := r.pats[at+i]; return q.Kind != core.Anything || q.Name != "" }) {
				col.name = m.nameFor(here, at+i)
			}
			ch.binds = append(ch.binds, col.name)
			if col.name == unwanted {
				c.taken[".blank"]++
				col.name = fmt.Sprintf(".blank%d", c.taken[".blank"])
			}
			more = append(more, col)
			again.Args = append(again.Args, variableAt(m.pos, col.name))
			if shape != "" {
				shape += ", "
			}
			shape += "<" + col.name + ">"
		}
		if shape = core.Plain(decl.Logic[v].Name) + "(" + shape + ")"; len(fields) == 0 {
			shape = core.Plain(decl.Logic[v].Name)
		}
		cols := slices.Concat(cols[:at], more, cols[at+1:])
		ch.then = m.with(on.name, shape, func() *road {
			if whole {
				m.built = maps.Clone(m.built)
				m.built[on.name] = again
			}
			return m.plan(here, cols, root)
		})
		w.of = append(w.of, ch)
	}
	if len(order) == len(decl.Logic) {
		return w
	}
	left := slices.IndexFunc(decl.Logic, func(v core.Variant) bool { return core.Plain(v.Name) != "" })
	for v := range decl.Logic {
		if !slices.Contains(order, v) {
			left = v
			break
		}
	}
	var rest []*row
	for _, r := range rows {
		if r.pats[at].Kind == core.Anything {
			rest = append(rest, without(r, nil))
		}
	}
	shape := core.Plain(decl.Logic[left].Name)
	if n := len(decl.Logic[left].Fields); n > 0 {
		shape += "(" + strings.TrimSuffix(strings.Repeat(unwanted+", ", n), ", ") + ")"
	}
	then := m.with(on.name, shape, func() *road { return m.plan(rest, slices.Concat(cols[:at], cols[at+1:]), root) })
	w.of = append(w.of, choice{pos: rest[0].pos(), name: unwanted, then: then})
	return w
}

// nameFor names a part of a value: as the program text does, if all cases that
// come to it agree.
func (m *matching) nameFor(rows []*row, at int) string {
	name := rows[0].pats[at].Name
	for _, r := range rows {
		if q := r.pats[at]; q.Kind != core.Anything || q.Name == "" || q.Name != name {
			name = ""
			break
		}
	}
	if name != "" {
		return name
	}
	m.c.taken[".part"]++
	// A message about it calls it what the first case does that has a name for it.
	called := unwanted
	for _, r := range rows {
		if q := r.pats[at]; q.Kind == core.Anything && q.Name != "" {
			called = q.Name
			break
		}
	}
	return fmt.Sprintf(".part%d %s", m.c.taken[".part"], called)
}

func variableAt(pos core.Pos, name string) *core.Expr {
	v := node(core.Var, pos)
	v.Name = name
	return v
}

// once writes the plan as steps does, but those of a case that several ways come to, and that has
// no name for anything, are there once if they are many. A match in them would otherwise double
// with each one around it.
func (c *checker) once(w *road, s *core.Stmt) []*core.Stmt {
	comes, plain := map[*core.Arm]int{}, !c.proof && !s.Ghost
	var walk func(w *road)
	walk = func(w *road) {
		if w == nil {
			return
		}
		if w.row != nil {
			if comes[w.row.arm]++; len(w.row.names) > 0 {
				comes[w.row.arm] = math.MinInt32
			}
			// What a condition needs ahead of it would be given up only behind its case.
			plain = plain && w.row.arm.Guard == nil
		}
		plain = plain && !w.takes
		walk(w.yes)
		walk(w.no)
		for _, ch := range w.of {
			walk(ch.then)
		}
	}
	walk(w)
	leads := map[*core.Arm]string{}
	for _, a := range s.Arms {
		if n, inner := stepsIn(a.Body); plain && comes[a] > 1 && (inner || (comes[a]-1)*n >= 16) {
			c.taken[".lead"]++
			leads[a] = fmt.Sprintf(".lead%d", c.taken[".lead"])
		}
	}
	out := w.steps(s, leads)
	for _, a := range s.Arms {
		if name := leads[a]; name != "" {
			yes := node(core.Truth, a.Pos)
			yes.Name = "True"
			out = []*core.Stmt{{Kind: core.If, Leads: true, Name: name, Pos: a.Pos, Expr: yes, Then: out, Else: a.Body}}
		}
	}
	return out
}

// stepsIn counts statements, and says whether a match is among them.
func stepsIn(b []*core.Stmt) (n int, match bool) {
	for _, s := range b {
		n++
		match = match || s.Kind == core.Match
		bodies := [][]*core.Stmt{s.Then, s.Else}
		for _, a := range s.Arms {
			bodies = append(bodies, a.Body)
		}
		for _, in := range bodies {
			more, has := stepsIn(in)
			n, match = n+more, match || has
		}
	}
	return n, match
}

// steps writes the plan as statements like s. A case that has a name in leads stands elsewhere.
func (w *road) steps(s *core.Stmt, leads map[*core.Arm]string) []*core.Stmt {
	switch {
	case w.row != nil && leads[w.row.arm] != "":
		return []*core.Stmt{{Kind: core.Lead, Pos: w.row.arm.Pos, Name: leads[w.row.arm]}}
	case w.row != nil:
		var out []*core.Stmt
		for _, n := range w.row.names {
			if n.as == n.value {
				continue
			}
			let := &core.Stmt{Kind: core.Let, Ghost: s.Ghost, Pos: w.row.arm.Pos, Name: n.as, Alias: true, Move: n.moves}
			let.Expr = w.again(n.value, let.Pos)
			if g := w.row.arm.Guard; g != nil && let.Expr.Kind == core.Make && mention(g, n.as) != nil {
				core.Fail(g.Pos, "moved", "the parts of %s have moved here, so this condition cannot look at it; match without move", n.as)
			}
			out = append(out, let)
		}
		body := repeated(w.row.arm.Body)
		if w.no == nil {
			return append(out, body...)
		}
		g := w.row.arm.Guard
		if len(out) > 0 { // the names are for this case only
			g = renamedAll(duplicate(g), w.row.names)
		}
		return []*core.Stmt{{Kind: core.If, Ghost: s.Ghost, Pos: g.Pos, Expr: duplicate(g), Then: append(out, body...), Else: w.no.steps(s, leads)}}
	case w.is != nil:
		return []*core.Stmt{{Kind: core.If, Ghost: s.Ghost, Pos: w.is.Pos, Expr: w.same(), Then: w.yes.steps(s, leads), Else: w.no.steps(s, leads)}}
	}
	m := &core.Stmt{Kind: core.Match, Ghost: s.Ghost, Move: w.moves, Pos: s.Pos, Expr: variableAt(s.Expr.Pos, w.on)}
	for _, ch := range w.of {
		m.Arms = append(m.Arms, &core.Arm{Drawn: true, Pos: ch.pos, Name: ch.name, Binds: slices.Clone(ch.binds), Body: ch.then.steps(s, leads)})
	}
	return []*core.Stmt{m}
}

// same compares the value at hand.
func (w *road) same() *core.Expr {
	v := variableAt(w.is.Pos, w.on)
	switch {
	case w.is.Kind != core.Truth:
		return node(core.Eq, w.is.Pos, v, duplicate(w.is))
	case w.is.Name == "True":
		return v
	}
	return node(core.Not, w.is.Pos, v)
}

// again gives the value of a name, which has to be made of its parts if they
// moved.
func (w *road) again(name string, pos core.Pos) *core.Expr {
	of := w.built[name]
	if of == nil {
		return variableAt(pos, name)
	}
	e := duplicate(of)
	for i, a := range e.Args {
		e.Args[i] = w.again(a.Name, pos)
	}
	return e
}

func renamedAll(e *core.Expr, names []called) *core.Expr {
	for _, n := range names {
		renamed(e, n.as, n.value)
	}
	return e
}

// value writes the plan as an expression.
func (w *road) value(pos core.Pos) *core.Expr {
	switch {
	case w.row != nil:
		out := renamedAll(duplicate(w.row.arm.Result), w.row.names)
		if w.no == nil {
			return out
		}
		g := renamedAll(duplicate(w.row.arm.Guard), w.row.names)
		return node(core.Cond, g.Pos, g, out, w.no.value(pos))
	case w.is != nil:
		return node(core.Cond, w.is.Pos, w.same(), w.yes.value(pos), w.no.value(pos))
	}
	e := node(core.Case, pos, variableAt(pos, w.on))
	for _, ch := range w.of {
		e.Arms = append(e.Arms, &core.Arm{Drawn: true, Pos: ch.pos, Name: ch.name, Binds: slices.Clone(ch.binds), Result: ch.then.value(pos)})
	}
	return e
}

// unfold replaces a match with patterns in patterns by plain ones. One on several
// values, as match (a, b), looks at each by itself, as match a does.
func (c *checker) unfold(s *core.Stmt) {
	values := []*core.Expr{s.Expr}
	if c.standsApart(s) {
		values = s.Expr.Args
	}
	var on []column
	var out []*core.Stmt
	for _, e := range values {
		col, name := c.subject(s, e)
		if on = append(on, col); name != nil {
			out = append(out, name)
		}
	}
	ways := c.waysOf(s.Pos, on, s.Arms, !c.proof)
	out = append(out, c.once(ways, s)...)
	*s = core.Stmt{Kind: core.Block, Ghost: s.Ghost, Pos: s.Pos, Then: c.block(out)}
}

// standsApart says that a match in code is on several values that nothing has to put
// together, because no case has a name for all of them.
func (c *checker) standsApart(s *core.Stmt) bool {
	if c.proof || s.Expr.Type != nil || s.Expr.Kind != core.Call || !strings.HasPrefix(s.Expr.Name, core.Several) {
		return false
	}
	named := func(p *core.Pattern) bool { return p.Kind == core.Anything && p.Name != "" }
	return !slices.ContainsFunc(s.Arms, func(a *core.Arm) bool {
		return a.Pattern != nil && (named(a.Pattern) || a.Pattern.Kind == core.Either && slices.ContainsFunc(a.Pattern.Of, named))
	})
}

// needsVariable refuses match move of something else than a variable.
func (c *checker) needsVariable(s *core.Stmt, e *core.Expr) {
	if c.proof {
		core.Fail(s.Pos, "moved", "match move moves a value, and nothing moves in a promise or a proof: write match")
	}
	of := cmp.Or(c.at.mod.textAt(e.Pos), asText(e))
	broken("value = "+of, s.Pos, "moved", "match move needs a variable that holds the value; write match move value: here, with this line ahead of it, or match %s: to look at the parts where they are", of)
}

// subject gives a value of a match, with the statement that names it if it has no
// name yet.
func (c *checker) subject(s *core.Stmt, e *core.Expr) (column, *core.Stmt) {
	t, bad := c.attempt(duplicate(e), !c.proof)
	if bad != nil {
		panic(bad)
	}
	t = seenAs(t)
	if e.Kind == core.Var && c.scope[e.Name] != nil {
		return column{name: e.Name, typ: t, moves: s.Move}, nil
	}
	if k := e.Kind; s.Move && (c.proof || k == core.Var || k == core.Field || k == core.Index) {
		c.needsVariable(s, e) // what a call makes belongs to nobody else, so it moves anyway
	}
	c.taken[".match"]++
	col := column{name: fmt.Sprintf(".match%d", c.taken[".match"]), typ: t}
	name := &core.Stmt{Kind: core.Let, Ghost: s.Ghost, Pos: s.Pos, Name: col.name, Expr: e, Within: s.Within}
	if !c.proof {
		name.Shows = e.Kind == core.Field || e.Kind == core.Index
		col.moves = !name.Shows && t.Kind == core.Named
	}
	return col, name
}

// unfolded does the same for one that gives a value in a promise or a proof.
func (c *checker) unfolded(e *core.Expr) *core.Expr {
	if e.Move {
		core.Fail(e.Pos, "moved", "match move moves a value, and nothing moves in a promise or a proof")
	}
	t, bad := c.attempt(duplicate(e.Args[0]), false)
	if bad != nil {
		panic(bad)
	}
	of := e.Args[0]
	if of.Kind == core.Var && c.scope[of.Name] != nil {
		return c.waysOf(e.Pos, []column{{name: of.Name, typ: t}}, e.Arms, false).value(e.Pos)
	}
	c.taken[".match"]++
	on := fmt.Sprintf(".match%d", c.taken[".match"])
	out := node(core.LetIn, e.Pos, of, c.waysOf(e.Pos, []column{{name: on, typ: t}}, e.Arms, false).value(e.Pos))
	out.Name = on
	return out
}

// aliased gives a value the name that a case has for it.
func (c *checker) aliased(s *core.Stmt) {
	name, of := s.Name, c.scope[s.Expr.Name]
	switch t := (*core.Type)(nil); {
	case s.Expr.Kind == core.Make:
		s.Expr = c.filled(s.Expr)
		t = s.Expr.Type
		c.declare(s.Pos, name, &binding{typ: t})
		s.Name, s.Type = c.scope[name].id, t
	case strings.HasPrefix(s.Expr.Name, "."):
		// Nothing else speaks of the value, so it gets the name.
		if c.scope[name] != nil {
			core.Fail(s.Pos, "duplicate", "%s is already in scope", name)
		}
		c.scope[name] = of
		*s = core.Stmt{Kind: core.Block, Ghost: s.Ghost, Pos: s.Pos}
	default:
		s.Alias = false
		s.Shows = !s.Move && !c.proof && (of.typ.Kind == core.Named || of.typ.IsSeq() || of.typ.Kind == core.Lent)
		c.stmt(s)
	}
}

// filled checks the parts of a value that is made again.
func (c *checker) filled(e *core.Expr) *core.Expr {
	for i, f := range c.prog.Type(e.Type.Name).Machine[e.Variant].Fields {
		switch a := e.Args[i]; {
		case a.Kind == core.Make:
			e.Args[i] = c.filled(a)
		case f.Ghost:
			e.Args[i] = c.ghost(a, f.Type)
		case f.Mode == core.Ref:
			e.Args[i] = c.lend(a, f.Type)
		default:
			e.Args[i] = c.value(a, f.Type)
		}
	}
	return e
}

// unsettled names a value that each case of the match after it gives. The first of
// them tells its type, if the program text does not.
func (c *checker) unsettled(s *core.Stmt) {
	b := &binding{mut: s.Mut, later: s, id: c.unique(s.Name)}
	if c.scope[s.Name] != nil {
		core.Fail(s.Pos, "duplicate", "%s is already in scope", s.Name)
	}
	if s.Type != nil {
		b.typ = c.resolve(s.Pos, s.Type, true)
	}
	c.scope[s.Name] = b
	c.declared = append(c.declared, b.id)
	s.Name = b.id
}

// first gives such a value.
func (c *checker) first(s *core.Stmt, b *binding) {
	s.Expr = c.outermost(s.Expr, b.typ)
	if b.typ = s.Expr.Type; b.typ.Kind == core.Unit {
		core.Fail(s.Pos, "type", "this call gives no value")
	}
	severally(s.Expr, b.later.Parts)
	s.Place.Name, s.Place.Type, b.later.Type = b.id, b.typ, b.typ
	c.fnc.Locals[b.id] = core.Param{Name: b.id, Type: b.typ}
	if c.owns(b.typ) {
		c.live[b.id] = true
	}
}
