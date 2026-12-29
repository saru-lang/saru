package frontend

import (
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// Names that stand between the claims of a law, a lemma or a fn hold for all that follows them. A
// claim has their values in it, so that whoever goes by it needs no names. What a lemma or a fn
// does begins with them.
func knowing(named []*core.Stmt, claim *core.Expr) *core.Expr {
	at := claim.Pos // which messages name, and not where the names are
	for _, s := range slices.Backward(named) {
		claim = letting(s, duplicate(s.Expr), claim)
		claim.Pos = at
	}
	return claim
}

func onlyNames(b []*core.Stmt) []*core.Stmt {
	for _, s := range b {
		if s.Kind != core.Let || s.Mut {
			core.Fail(s.Pos, "syntax", "only claims, and names for values, stand ahead of the last claim")
		}
	}
	return b
}

// namesAhead says that a name comes next, and a claim after it in the same block.
func (p *parser) namesAhead() bool {
	if t := p.peek(); !t.names() || p.ahead(1).kind != 's' || !slices.Contains([]string{"=", ":", ","}, p.ahead(1).text) {
		return false
	}
	for _, t := range p.toks[p.at:] {
		if t.newline && t.col < p.col || t.kind == 'e' {
			return false
		}
		if t.newline && t.col == p.col && t.kind == 'n' && slices.Contains([]string{"require", "ensure", "decreases"}, t.text) {
			return true
		}
	}
	return false
}

// between reads the names that stand between the claims of f.
type between struct {
	p      *parser
	f      *fnDecl
	answer map[string]*core.Expr // the names that what f gives has
	among  map[string]*local     // the names that its body knows
	named  []*core.Stmt
	// late has those that speak of what is there when f has ended, by what they speak of. Its
	// ensure lines alone can know them.
	late  map[string]string
	ended bool
	// types has those that are written, as code has them.
	types map[string]*core.Type
}

func (b *between) names() {
	p := b.p
	// The value belongs to promises. If the code reads the name too, it has to run as well.
	if p.ahead(1).text == ":" {
		alone := *p
		alone.out, alone.at = nil, p.at+2
		if b.types == nil {
			b.types = map[string]*core.Type{}
		}
		b.types[p.peek().text] = alone.typ()
	}
	outer := p.ghost
	p.ghost = outer || !p.spec
	named := onlyNames(p.statement())
	p.ghost = outer
	for _, s := range named {
		if s.Name == "result" && b.f.Result.Kind != core.Unit {
			core.Fail(s.Pos, "syntax", "result is what %s gives, so nothing else that its ensure lines speak of can have this name", b.f.Name)
		}
		if l := p.bound(s.Name); l != nil && p.shown {
			l.read = true // the steps that may read it are passed by
		}
		if of := b.atTheEnd(s.Expr); of != "" {
			if b.late == nil {
				b.late = map[string]string{}
			}
			b.late[s.Name] = of
		}
		s.Expr = naming(s.Expr, b.answer)
	}
	b.named = append(b.named, named...)
}

// atTheEnd gives what in e has its value only when f has ended, or "": what f gives, what it
// changes, and names for these.
func (b *between) atTheEnd(e *core.Expr) string {
	if b.f.lemma {
		return ""
	}
	if b.f.Result.Kind != core.Unit && mention(e, "result") != nil {
		return "result"
	}
	for _, n := range slices.Sorted(maps.Keys(b.answer)) {
		if mention(e, n) != nil {
			return n
		}
	}
	for _, q := range b.f.Params {
		if q.Mode == core.MutRef && mention(e, q.Name) != nil {
			return q.Name
		}
	}
	for _, s := range b.named {
		if of := b.late[s.Name]; of != "" && mention(e, s.Name) != nil {
			return of
		}
	}
	return ""
}

// asBegun gives a claim about the beginning, where what the names call old is what is there.
func (b *between) asBegun(claim *core.Expr) *core.Expr {
	b.ahead()
	begun := make([]*core.Stmt, len(b.named))
	for i, s := range b.named {
		at := *s
		at.Expr = duplicate(s.Expr)
		visit(at.Expr, func(x *core.Expr) {
			if x.Kind == core.Old {
				x.Kind = core.Var
			}
		})
		begun[i] = &at
	}
	return knowing(begun, claim)
}

func (b *between) known(claim *core.Expr) *core.Expr {
	return naming(knowing(b.named, claim), b.answer)
}

// ahead refuses a claim about the beginning behind a name for something at the end.
func (b *between) ahead() {
	for _, s := range b.named {
		if of := b.late[s.Name]; of != "" {
			b.fail(s.Pos, s.Name, of, "only ensure lines can stand behind it")
		}
	}
}

func (b *between) fail(at core.Pos, name, of, so string) {
	if b.changes(of) {
		core.Fail(at, "syntax", "%s speaks of %s as it is when %s has ended, so %s; write old(%s) for what it was before", name, of, b.f.Name, so, of)
	}
	core.Fail(at, "syntax", "%s speaks of %s, which is there only when %s has ended, so %s", name, of, b.f.Name, so)
}

func (b *between) changes(of string) bool {
	return slices.ContainsFunc(b.f.Params, func(q core.Param) bool { return q.Name == of && q.Mode == core.MutRef })
}

// end comes behind the last claim. The body can give a name for something at the end to
// something else.
func (b *between) end() {
	if !b.ended {
		b.ended = true
		for n := range b.late {
			if l := b.among[n]; l != nil && l.read {
				delete(b.among, n)
			}
		}
	}
}

// lead lets the body begin with the names that it reads. In code one is there for the proof alone
// unless the code reads it.
func (b *between) lead() {
	f := b.f
	b.p.src.keepNames(f.Name, b.named)
	if b.p.shown && f.Proof {
		return
	}
	if f.lemma {
		f.Body = append(slices.Clip(b.named), f.Body...)
		return
	}
	for _, s := range slices.Backward(b.named) {
		code, any := readIn(f.Body, s.Name)
		if any == nil {
			continue
		}
		if of := b.late[s.Name]; of != "" {
			b.fail(any.Pos, s.Name, of, "only the ensure lines know it")
		}
		if s.Ghost = code == nil && !b.p.spec; !s.Ghost {
			s.Type = b.types[s.Name]
		}
		f.Body = append([]*core.Stmt{s}, f.Body...)
	}
}

// readIn finds where statements read a name that they do not give: in code, and anywhere.
func readIn(b []*core.Stmt, name string) (code, any *core.Expr) {
	see := func(ghost bool, es ...*core.Expr) {
		for _, e := range es {
			if at := mention(e, name); at != nil {
				if any == nil {
					any = at
				}
				if !ghost && code == nil {
					code = at
				}
			}
		}
	}
	for _, s := range b {
		see(s.Ghost || s.Kind == core.Assert, s.Expr, s.Place)
		if s.Kind == core.Let && s.Name == name {
			return
		}
		see(true, s.Invariants...)
		see(true, s.Decreases...)
		within := [][]*core.Stmt{s.Then, s.Else}
		for _, a := range s.Arms {
			if !slices.Contains(a.Binds, name) {
				see(s.Ghost, a.Guard)
				within = append(within, a.Body)
			}
		}
		for _, w := range within {
			c, x := readIn(w, name)
			if code == nil && !s.Ghost {
				code = c
			}
			if any == nil {
				any = x
			}
		}
	}
	return
}

// keepNames notes those among the claims of a function or a law.
func (m *module) keepNames(of string, named []*core.Stmt) {
	for _, s := range named {
		if m.named == nil {
			m.named = map[string][]string{}
		}
		m.named[of] = append(m.named[of], s.Name)
	}
}

// amongClaims says that the claims of the function at hand give a name to something, where its
// impl or its proof speaks of it.
func (c *checker) amongClaims(name string) string {
	if c.fnc == nil {
		return ""
	}
	of, _, _ := strings.Cut(strings.Replace(c.fnc.Name, stored, "", 1), "[")
	for n, names := range c.at.mod.named {
		if c.at.mod.full(n) == of && slices.Contains(names, name) {
			return "; it is a name between the claims of " + n + ", which stand elsewhere, so give the value a name here as well"
		}
	}
	return ""
}
