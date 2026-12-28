package frontend

import (
	"fmt"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// These types belong to the language: Option, Result, Void for a Result that
// tells no more than that all went well, and Shared. With the first ones comes the
// word try, which gives the value of one of them or hands its failure to the
// caller.
const (
	outcomes = `type Option[T] = Some(value: T) | None
type Result[T, E] = Ok(value: T) | Err(why: E)
type Void = Void
type Shared[T](value: T)
`
	optionType = "Option"
	resultType = "Result"
)

// owned are the names that mean the same in every module.
var owned = map[string]bool{optionType: true, resultType: true, core.Void: true, "Some": true, "None": true, "Ok": true, "Err": true, sharedType: true, atomicType: true, channelType: true}

// language is the module that declares them.
func language() *module {
	m := &module{path: "std/language", prefix: "language", language: true}
	m.read(map[string]string{"std/language/" + specFile: outcomes})
	m.several()
	m.join()
	return m
}

// fresh reads a name that the program text declares.
func (p *parser) fresh() token {
	t := p.name()
	p.out.declares(p.at - 1)
	if t.text == "self" || t.text == selfType {
		core.Fail(t.pos, "syntax", "%s is the value or the type that a method belongs to, so nothing else can have this name", t.text)
	}
	if owned[t.text] && !p.src.language || !p.src.mayDeclare(t.text) {
		core.Fail(t.pos, "reserved", "%s belongs to the language and means the same everywhere, so nothing else can have this name", t.text)
	}
	return t
}

// valued refuses the only value of Void, which nobody needs to write.
func (p *parser) valued(t token) {
	if t.text == core.Void && !p.src.language {
		core.Fail(t.pos, "syntax", "Void is a type and no value: a Result[Void, E] that went well is Ok alone")
	}
}

// isVoid says that t is the type Void.
func isVoid(t *core.Type) bool { return t != nil && t.Kind == core.Named && t.Name == core.Void }

// bare gives an Ok without a value the one that is not written, where there is
// nothing to tell.
func (c *checker) bare(e *core.Expr, want *core.Type) {
	if e.Name != "Ok" || len(e.Args) > 0 {
		return
	}
	if kind, _ := c.outcome(want); kind == resultType && !isVoid(c.made[want.Name].args[0]) {
		core.Fail(e.Pos, "type", "this is a %s, so write Ok(...) with the %s", want, c.made[want.Name].args[0])
	}
	e.Args = []*core.Expr{node(core.Call, e.Pos)}
	e.Args[0].Name = core.Void
}

// bareCase does the same for case Ok, whose field has no name to give.
func (c *checker) bareCase(t *core.Type, a *core.Arm) {
	if kind, _ := c.outcome(t); a.Name != "Ok" || kind != resultType || !isVoid(c.made[t.Name].args[0]) {
		return
	}
	switch {
	case len(a.Binds) == 0:
		a.Binds = []string{"_"}
	case !strings.HasPrefix(a.Binds[0], triedValue) && !(a.Drawn && a.Binds[0] == unwanted) && !c.generalized():
		core.Fail(a.Pos, "type", "this Ok has nothing to tell, so write case Ok")
	}
}

// generalized says that the code at hand was written for any type, and is now
// checked for Void.
func (c *checker) generalized() bool {
	for _, t := range c.at.args {
		if strings.Contains(t.String(), core.Void) {
			return true
		}
	}
	return false
}

// The cases of a match that stands for a try, until the type is known.
const (
	passes = "try"
	fails  = "else"
	// replaces is for a failure that the function hands on as another one.
	replaces = "else:"

	triedValue = ".try" // begins the name of what a try gives
)

// tried turns each try in the statements of a function into the match that it
// stands for. In "x = try f(y)", that is
//
//	match f(y):
//	    case Ok(value):
//	        x = value
//	        what follows
//	    case Err(why):
//	        return Err(why)
//
// All that a statement tries comes before the rest of it, from left to right.
func (p *parser) tried(b []*core.Stmt) []*core.Stmt {
	if p.ghost {
		return b // no steps of a proof return
	}
	for i, s := range b {
		if s.Ghost {
			continue
		}
		if chooses(s) && tries(s.Expr) {
			steps := split(s)
			for _, a := range steps[len(steps)-1].Arms {
				a.Body = p.tried(a.Body)
			}
			return append(b[:i:i], p.tried(append(steps, b[i+1:]...))...)
		}
		if s.Kind == core.Return && s.Expr != nil && s.Expr.Kind == core.Cond && tries(s.Expr) {
			apart(s)
			s.Then, s.Else = p.tried(s.Then), p.tried(s.Else)
		}
		switch s.Kind {
		case core.Let, core.Assign, core.Do, core.If, core.Match, core.Return, core.For:
		default:
			continue
		}
		if s.Expr == nil {
			continue
		}
		whole := s.Expr.Kind == core.Try && s.Kind != core.If && s.Kind != core.For && s.Kind != core.Return
		var found []*core.Stmt
		s.Expr = p.lift(s.Expr, whole, &found)
		if len(found) == 0 {
			continue
		}
		rest := append([]*core.Stmt{s}, p.tried(b[i+1:])...)
		if s.Kind == core.Match && whole {
			s.Move = true
		}
		for k := len(found) - 1; k >= 0; k-- {
			found[k].Arms[0].Body = rest
			rest = found[k : k+1]
		}
		return append(b[:i:i], rest...)
	}
	return b
}

// try reads "try f(x)", and "try f(x) else y", which gives y back to the caller
// where f(x) fails, or "try f(x) else why: y", where y can speak of the reason.
func (p *parser) try(at token) *core.Expr {
	from := p.at - 1
	e := node(core.Try, at.pos, p.unary())
	t := p.peek()
	if p.choosing || !p.is("else") || t.newline && t.col <= p.col {
		return e
	}
	other := p.at
	p.next()
	a := &core.Arm{Pos: t.pos, Name: fails}
	p.enter()
	if n := p.peek(); n.kind == 'n' && p.ahead(1).text == ":" && p.ahead(1).kind == 's' {
		p.know(p.fresh(), false)
		p.next()
		a.Binds = []string{n.text}
	}
	a.Result = p.expr()
	p.leave()
	e.Arms = []*core.Arm{a}
	p.out.joined(from, p.at, []int{other})
	return e
}

// asked reads the condition of a chosen value, whose else is not for a try.
func (p *parser) asked() *core.Expr {
	defer func(was bool) { p.choosing = was }(p.choosing)
	p.choosing = true
	return p.or()
}

// within reads what stands in brackets, where an else is for the try before it.
func (p *parser) within(read func() *core.Expr) *core.Expr {
	defer func(was bool) { p.choosing = was }(p.choosing)
	p.choosing = false
	return read()
}

// lift takes the tries out of an expression, which then speaks of what they
// gave. It leaves those that may not run, or run more than once.
func (p *parser) lift(e *core.Expr, whole bool, found *[]*core.Stmt) *core.Expr {
	if !tries(e) {
		return e
	}
	switch e.Kind {
	case core.Try:
		of := p.lift(e.Args[0], whole, found)
		p.tries++
		value, why := fmt.Sprintf("%s%d", triedValue, p.tries), fmt.Sprintf(".why%d", p.tries)
		named := func(name string) *core.Expr {
			v := node(core.Var, e.Pos)
			v.Name = name
			return v
		}
		no := &core.Arm{Pos: e.Pos, Name: fails, Binds: []string{why}, Body: []*core.Stmt{{Kind: core.Return, Pos: e.Pos, Expr: named(why)}}}
		if len(e.Arms) > 0 {
			other := e.Arms[0]
			no = &core.Arm{Pos: other.Pos, Name: replaces, Binds: other.Binds, Body: p.tried([]*core.Stmt{{Kind: core.Return, Pos: other.Result.Pos, Expr: other.Result}})}
		}
		*found = append(*found, &core.Stmt{Kind: core.Match, Pos: e.Pos, Try: true, Within: !whole, Expr: of, Arms: []*core.Arm{
			{Pos: e.Pos, Name: passes, Binds: []string{value}}, no,
		}})
		return named(value)
	case core.And, core.Or, core.Cond:
		e.Args[0] = p.lift(e.Args[0], false, found)
	case core.All, core.Any, core.Total, core.Each, core.Lambda:
	default:
		for i, a := range e.Args {
			e.Args[i] = p.lift(a, false, found)
		}
		for _, a := range e.Arms {
			a.Result = p.lift(a.Result, false, found)
		}
	}
	return e
}

func tries(e *core.Expr) bool {
	return e != nil && (e.Kind == core.Try || slices.ContainsFunc(e.Args, tries) || slices.ContainsFunc(e.Arms, func(a *core.Arm) bool { return tries(a.Result) }))
}

// misplacedTry refuses a try that stands for no steps.
func misplacedTry(pos core.Pos) {
	core.Fail(pos, "try", "try returns from the function at hand, so it stands in the steps of one, where it runs once. It has no meaning in require, ensure, invariant, assert, a proof or a nameless function, and not where it may be skipped or repeated: on the right of and or or, in one side of an if within a statement, or in the condition of a loop. Give the value a name on a line of its own")
}

// outcome says whether a type is a Result or an Option, and gives what it can
// fail with, which is nil for an Option.
func (c *checker) outcome(t *core.Type) (name string, why *core.Type) {
	if t == nil || t.Kind != core.Named {
		return "", nil
	}
	m := c.made[t.Name]
	switch {
	case m.of == nil || m.of != c.types[m.of.name]:
	case m.of.name == optionType:
		return optionType, nil
	case m.of.name == resultType:
		return resultType, m.args[1]
	}
	return "", nil
}

// settleTry gives the cases of a try their names, now that the type t of what
// is tried is known. The function at hand has to fail in the same way.
func (c *checker) settleTry(pos core.Pos, t *core.Type, arms []*core.Arm) {
	kind, why := c.outcome(t)
	back, wants := c.outcome(c.returns)
	switch {
	case kind == "":
		core.Fail(pos, "try", "try takes a Result or an Option, found %s", t)
	case c.returns == nil:
		misplacedTry(pos)
	case arms[1].Name == replaces:
		c.settleElse(kind, arms)
		return
	case back == "":
		gives := "returns " + c.returns.Shown()
		if c.returns.Kind == core.Unit {
			gives = "returns nothing"
		}
		core.Fail(pos, "try", "try hands a failure to the caller, so this function has to return %s, but it %s; use match to deal with the failure here", map[string]string{optionType: "an Option", resultType: "a Result"}[kind], gives)
	case kind == optionType && back == resultType:
		core.Fail(pos, "try", "this gives an Option, and the function returns a Result, which says why it fails; write match, with return Err(...) in the case None")
	case kind == resultType && back == optionType:
		core.Fail(pos, "try", "this gives a Result, and the function returns an Option, which does not say why; write match, with return None in the case Err(why)")
	case why != nil && !core.Same(why, wants):
		core.Fail(pos, "try", "this fails with %s, and the function with %s; write match, with return Err(...) in the case Err(why), where ... is the %s for that why", why, wants, wants)
	}
	yes, no := arms[0], arms[1]
	fail := func(e *core.Expr) {
		if e.Name = "None"; kind == resultType {
			why := *e
			why.Name = no.Binds[0]
			e.Kind, e.Name, e.Args = core.Call, "Err", []*core.Expr{&why}
		}
	}
	if no.Result != nil {
		fail(no.Result)
	} else {
		fail(no.Body[0].Expr)
	}
	if yes.Name, no.Name = "Ok", "Err"; kind == optionType {
		yes.Name, no.Name, no.Binds = "Some", "None", nil
	}
}

// settleElse does it for a try that says itself what the function gives back.
func (c *checker) settleElse(kind string, arms []*core.Arm) {
	yes, no := arms[0], arms[1]
	if yes.Name, no.Name = "Ok", "Err"; kind == optionType {
		if yes.Name, no.Name = "Some", "None"; len(no.Binds) > 0 {
			core.Fail(no.Pos, "try", "this gives an Option, which does not say why it fails; write else without %s", no.Binds[0])
		}
	} else if len(no.Binds) == 0 {
		no.Binds = []string{unwanted}
	}
}

// undecided says that the type of an expression may have to come from around it.
func undecided(e *core.Expr) bool {
	return (e.Kind == core.Var || e.Kind == core.Call) && owned[e.Name] && len(e.Targs) == 0
}

// usage says of the types of the language what their declarations leave out.
var usage = map[string]string{
	optionType: `# x is Some and x is None ask which case it is, and match x tells them apart. x.value is the
# value where x is Some. try x gives it, or returns None from the function at hand.
`,
	resultType: `# x is Ok and x is Err ask which case it is, and match x tells them apart. x.value is what
# came out where x is Ok, and x.why the reason where x is Err. try x gives the value, or returns
# the Err from the function at hand, and try x else why: Err(NAME(why)) says another reason.
`,
}

// OfLanguage gives the declaration of a type that every module knows, or nil.
func OfLanguage(word string) *Export {
	for line := range strings.Lines(outcomes) {
		if name, _, _ := strings.Cut(strings.TrimPrefix(line, "type "), "["); name == word {
			return &Export{Name: word, Kind: "type", Text: usage[word] + strings.TrimSpace(line)}
		}
	}
	return nil
}
