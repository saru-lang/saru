package frontend

import (
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// A service has a state and answers requests. The spec names the module that
// takes the requests in, and three functions:
//
//	service shop = http.Server(open, look, act, loaded)
//
// open() gives the first state, look(state, request) an answer that leaves the
// state alone, and act(state, request) a record of the next state and the
// answer. loaded(saved) says which state a text that the service has saved
// stands for, and is None for others. It may be left out, and then all is kept
// as the requests that led to it. A struct whose model is the state implements
// the service.
//
// A program is alike, but it asks and the system answers:
//
//	program copy = app.Program(start, step)
//
// step(state, event) gives a record of the next state and what to do next.
type service struct {
	pos   core.Pos
	word  string // service or program
	name  string
	of    token // the interface that the struct has to implement
	start string
	look  string
	act   string
	load  string // or ""
	by    *typeDecl
}

func (p *parser) service(pos core.Pos, word string) {
	s := &service{pos: pos, word: word, name: p.fresh().text}
	p.expect("=")
	s.of = p.path()
	p.expect("(")
	p.out.open(p.at - 1)
	s.start = p.name().text
	p.expect(",")
	p.out.mayBreak(p.at)
	if word == "service" {
		s.look = p.name().text
		p.expect(",")
		p.out.mayBreak(p.at)
	}
	s.act = p.name().text
	if word == "service" && p.accept(",") {
		p.out.mayBreak(p.at)
		s.load = p.name().text
	}
	p.expect(")")
	p.out.close(p.at - 1)
	for _, t := range p.src.services {
		if t.name == s.name {
			core.Fail(pos, "duplicate", "%s is declared twice", s.name)
		}
	}
	p.src.services = append(p.src.services, s)
}

// serve writes what a service means: the state after a list of requests, which
// laws may speak of as NAMEAfter, and what the interface asks of the struct.
func (m *module) serve(s *service) {
	from, _, ok := strings.Cut(s.of.text, ".")
	if !ok {
		core.Fail(s.of.pos, "syntax", "write the module of %s before its name", s.of.text)
	}
	var state *core.Type
	for _, d := range m.specs {
		if d.Name == s.start {
			state = d.Result.Type
		}
	}
	if state == nil {
		core.Fail(s.pos, "unknown-name", "there is no fn named %s", s.start)
	}
	in, out, answer, what := from+".Request", from+".Response", "answer", "r"
	if s.word == "program" {
		in, out, answer, what = from+".Event", from+".Ask", "ask", "e"
	}
	names := strings.NewReplacer("NAME", s.name, "START", s.start, "ACT", s.act, "IN", in)
	write := func(text string) *parser {
		p := &parser{toks: lex(s.pos.File, names.Replace(text)), src: m}
		for i := range p.toks {
			p.toks[i].pos = s.pos
		}
		return p
	}
	p := write(`fn NAMEAfter(log: List[IN]) -> bool:
    decreases len(log)
    if len(log) == 0:
        return START()
    return ACT(NAMEAfter(log[:len(log) - 1]), log[len(log) - 1]).state`)
	after := p.function().def()
	after.Result = state
	m.defs = append(m.defs, after)
	m.open[after.Name] = true

	if s.load != "" {
		p := write(`fn NAMEFrom(first: bool, log: List[IN]) -> bool:
    decreases len(log)
    if len(log) == 0:
        return first
    return ACT(NAMEFrom(first, log[:len(log) - 1]), log[len(log) - 1]).state`)
		from := p.function().def()
		from.Result, from.Params[0].Type = state, state
		m.defs = append(m.defs, from)
		m.open[from.Name] = true
	}

	for _, d := range m.machine {
		for i, n := range d.implements {
			if n.text != s.name {
				continue
			}
			if s.by != nil {
				core.Fail(d.pos, "duplicate", "two types implement the %s %s", s.word, s.name)
			}
			s.by, d.implements[i] = d, s.of
		}
	}
	if s.by == nil {
		return
	}
	if len(s.by.params) > 0 {
		core.Fail(s.by.pos, "type", "%s runs as a program, so it has no type parameters", s.by.Name)
	}
	name := s.by.Name
	names = strings.NewReplacer("NAME", s.name, "LOOK", s.look, "ACT", s.act, "LOAD", s.load, "SELF", name, "IN", in, "OUT", out, "ANSWER", answer, "WHAT", what)
	after0, more := `
fn after(self, log: List[IN]) -> bool:
    return self == NAMEAfter(log)
proof goesOn(self, was: Self, log: List[IN], WHAT: IN):
    pass`, ""
	if s.look != "" {
		more = `
fn shown(self, WHAT: IN) -> OUT:
    return LOOK(self, WHAT)
proof goesOn(self, was: Self, saved: Bytes, log: List[IN], WHAT: IN):
    pass`
		after0 = `
fn after(self, saved: Bytes, log: List[IN]) -> bool:
    return saved == "" and self == NAMEAfter(log)
fn save(self) -> Option[Bytes]:
    return None
fn load(saved: Bytes) -> Option[Self]:
    return None`
	}
	if s.load != "" {
		after0 = `
fn after(self, saved: Bytes, log: List[IN]) -> bool:
    return self == NAMEAfter(log) if saved == "" else LOAD(saved) is Some and self == NAMEFrom(LOAD(saved).value, log)`
	}
	p = write(after0 + `
fn answers(self, WHAT: IN) -> OUT:
    return ACT(self, WHAT).ANSWER
fn follows(self, was: Self, WHAT: IN) -> bool:
    return self == ACT(was, WHAT).state` + more)
	p.inside(name, nil, func() {
		for p.peek().kind != 'e' {
			f := p.function()
			f.Self, f.Name = name, name+"."+f.Name
			if f.Proof || f.Name == name+".save" || f.Name == name+".load" {
				m.fns = append(m.fns, f)
				continue
			}
			d := f.def()
			d.Ghost = true
			m.defs = append(m.defs, d)
		}
	})
}

// services finds the code that runs each service of a module.
func (c *checker) services(m *module) {
	for _, s := range m.services {
		if s.by == nil {
			c.prog.Services = append(c.prog.Services, core.Service{Pos: s.pos, Word: s.word, Name: s.name})
			continue
		}
		c.in(context{mod: m}, func() {
			of := c.interfaceOf(&s.of)
			run := "runService"
			if s.word == "program" {
				run = "run"
			}
			by := c.fns[of.mod.full(run)]
			if by == nil {
				core.Fail(s.of.pos, "unknown-name", "%s has no fn %s", s.of.text, run)
			}
			self := &core.Type{Kind: core.Named, Name: m.full(s.by.Name)}
			c.prog.Services = append(c.prog.Services, core.Service{Pos: s.pos, Word: s.word, Name: s.name, Run: c.fn(by, []*core.Type{self})})
		})
	}
}
