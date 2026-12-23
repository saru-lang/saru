package frontend

import (
	"strings"

	"github.com/saltbo/attest/pkg/core"
)

// A service has a state and answers requests. The spec names the module that
// takes the requests in, and three functions:
//
//	service shop = http.Server(open, look, act)
//
// open() gives the first state, look(state, request) an answer that leaves the
// state alone, and act(state, request) a record of the next state and the
// answer. A struct whose model is the state implements the service.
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
	by    *typeDecl
}

func (p *parser) service(pos core.Pos, word string) {
	s := &service{pos: pos, word: word, name: p.name().text}
	p.expect("=")
	s.of = p.path()
	p.expect("(")
	s.start = p.name().text
	p.expect(",")
	if word == "service" {
		s.look = p.name().text
		p.expect(",")
	}
	s.act = p.name().text
	p.expect(")")
	for _, t := range p.src.services {
		if t.name == s.name {
			core.Fail(pos, "duplicate", "%s is declared twice", s.name)
		}
	}
	p.src.services = append(p.src.services, s)
}

// serve writes what a service means: the state after a list of requests, which
// laws may speak of as NAME_after, and what the interface asks of the struct.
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
	for _, d := range m.defs {
		if d.Name == s.start && !d.Ghost {
			state = d.Result
		}
	}
	if state == nil {
		core.Fail(s.pos, "unknown-name", "there is no def or spec named %s", s.start)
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
	p := write(`NAME_after(log: list[IN]) -> bool:
		decreases len(log)
		if len(log) == 0: return START()
		return ACT(NAME_after(log[:len(log) - 1]), log[len(log) - 1]).state`)
	after := p.def(s.pos, false)
	p.defBody(after)
	after.Result = state
	m.defs = append(m.defs, after)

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
	names = strings.NewReplacer("NAME", s.name, "LOOK", s.look, "ACT", s.act, "SELF", name, "IN", in, "OUT", out, "ANSWER", answer, "WHAT", what)
	shown := ""
	if s.look != "" {
		shown = "shown(self, WHAT: IN) -> OUT: return LOOK(model(self), WHAT)"
	}
	p = write(`
		after(self, log: list[IN]) -> bool: return model(self) == NAME_after(log)
		` + shown + `
		answers(self, WHAT: IN) -> OUT: return ACT(model(self), WHAT).ANSWER
		follows(self, was: SELF, WHAT: IN) -> bool: return model(self) == ACT(model(was), WHAT).state
		proof fn goes_on(self, was: SELF, log: list[IN], WHAT: IN) { }`)
	p.inside(name, nil, func() {
		for !p.is("proof") {
			d := p.def(s.pos, true)
			p.defBody(d)
			d.Name = name + "." + d.Name
			m.defs = append(m.defs, d)
		}
		f := p.fn()
		f.Self, f.Name = name, name+"."+f.Name
		m.fns = append(m.fns, f)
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
			run := "serve"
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
