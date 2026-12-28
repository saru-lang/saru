package frontend

import (
	"maps"
	"slices"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// An extern fn is done by the system. It says what is taken for granted of it,
// and for each target the number of the call, or the name of a function of the
// system's library:
//
//	extern slow fn sysFtruncate(file: int, length: int) -> int:
//	    ensure -4096 < result <= 0
//	    macos-arm64 = 201
//	    linux-arm64 = 46
//
// The system gets the parameters in order: a number as it is, and a list as the
// address of its elements, or 0 if it has none. After a mut bytes comes the
// number of bytes that may be added to it. The system gets where its bytes end
// and that number, or how many more it has room for if that is less. Then it has
// as many more as the result says. A result below 0 is minus the number of an
// error.
//
// Any other dynamic library of the system is named by its path:
//
//	extern fn setSize(to: int, name: int, width: f64, height: f64):
//	    macos-arm64 = "objc_msgSend" in "/usr/lib/libobjc.A.dylib"
//
// Such a function follows the rules of C and also takes floats and bools, and
// gives a number, a float or a bool just as it is. A struct of up to four floats
// goes as those floats, and a larger one as the address of a list that is laid
// out like it. Such a struct as the result is a record of floats. An address that a library gives is an int, which a struct of the
// module keeps to itself and gives back in its method drop.

// home is what use lines call a module, also when it is the one at hand.
func (m *module) home() string {
	if m.path == "" && m.pkg != nil {
		return m.pkg.Path
	}
	return m.path
}

// dropping names the method of a struct that runs when a value of it is given
// up: when its owner goes out of scope, and when another value takes its place.
// With mut self it can take out what goes on elsewhere, and the rest is freed.
const dropping = "drop"

// parting reads what an interface promises with drop.
func (p *parser) parting(f *fnDecl) {
	if f.Proof || len(f.Params) != 1 || f.Params[0].Name != "self" || f.Params[0].Mode != unsettled || f.Result.Kind != core.Unit || len(f.Requires) > 0 || len(f.Ensures) == 0 {
		core.Fail(f.Pos, "signature", "drop of an interface takes self and nothing else, requires nothing, and says with ensure what is done when a value is given up")
	}
	f.Name, f.Params[0].Mode = core.GivenUp, core.Own
}

// givenUp makes the function of a type that gives up a value and does nothing else, which has
// to show what an interface promises of that.
func (c *checker) givenUp(d *typeDecl) {
	name := d.Name + "." + core.GivenUp
	if c.fns[d.mod.full(name)] != nil {
		return
	}
	if m := c.methodOf(c.types[d.mod.full(d.Name)], dropping); m != nil && !m.stores {
		core.Fail(m.Pos, "syntax", "a drop that %s has itself never runs; what an interface promises with drop is shown of the values in it, so leave this one out", d.Name)
	}
	self := named(d.Name)
	for _, p := range d.params {
		self.Args = append(self.Args, named(p.name))
	}
	f := &fnDecl{decl: d.decl, stores: true, Fn: &core.Fn{Pos: d.Pos, Name: name, Self: d.Name, Result: nothing, Params: []core.Param{{Name: "self", Type: self, Mode: core.Own}}}}
	c.fns[d.mod.full(name)] = f
	c.fn(f, c.anyTypes(d.params, c.at))
}

// drops requires that such a method can run anywhere.
func (p *parser) drops(f *fnDecl) {
	p.system(f.Pos)
	if len(f.Params) != 1 || f.Params[0].Name != "self" || f.Params[0].Mode != unsettled && f.Params[0].Mode != core.MutRef || f.Result.Kind != core.Unit || len(f.Requires) > 0 {
		core.Fail(f.Pos, "signature", "drop takes self or mut self and nothing else, gives nothing and requires nothing")
	}
}

// slow marks calls that may take long, during which other coroutines go on.
const slow = "slow"

// system requires that a declaration belongs to the standard library.
func (p *parser) system(pos core.Pos) {
	if !p.src.std() {
		core.Fail(pos, "extern", "only the standard library reaches the operating system")
	}
}

// condition reads "extern const linux" or "extern const x86", which are true on that
// system and on that processor alone, or "extern const channels", "extern const guards"
// or "extern const libraries", which are true in a program that has a channel, has a
// coroutine that may fail alone, or calls another library than the system's. What tests
// them is proved for both answers.
func (p *parser) condition() {
	p.system(p.next().pos)
	p.next()
	n := p.name()
	if !slices.Contains(core.Settled, n.text) || p.src.consts[n.text] != nil {
		core.Fail(n.pos, "extern", "%s are the only constants that the toolchain sets, and each is declared once", strings.Join(core.Settled, ", "))
	}
	p.src.consts[n.text] = node(core.Truth, n.pos)
	p.src.consts[n.text].Name = n.text
}

// entry reads a line such as "linux-arm64 = 46".
func (p *parser) entry(f *fnDecl) {
	at := p.peek()
	var target strings.Builder
	for !p.is("=") && (p.peek() == at || !p.peek().newline) && p.peek().kind != 'e' {
		if target.Len() > 0 {
			p.out.tight(p.at)
		}
		target.WriteString(p.next().text)
	}
	p.expect("=")
	on := target.String()
	if !slices.Contains(core.Targets, on) {
		core.Fail(at.pos, "extern", "there is no target %s; there are %s", on, strings.Join(core.Targets, ", "))
	}
	if _, twice := f.On[on]; twice {
		core.Fail(at.pos, "extern", "%s says twice how it is reached on %s", f.Name, on)
	}
	how, e := p.unary(), core.Entry{}
	number := how
	if how.Kind == core.Neg {
		number = how.Args[0]
	}
	switch {
	case how.Kind == core.Text && how.Name != "" && strings.Trim(how.Name, symbolic) == "":
		e.Symbol = how.Name
		if at := p.peek(); p.accept("in") {
			path := p.next()
			if e.Library = path.text; path.kind != 't' || !strings.HasPrefix(path.text, "/") || strings.Contains(path.text, "\x00") {
				core.Fail(path.pos, "extern", "after in stands the path of a dynamic library as a text")
			}
			if on != core.MacOS {
				core.Fail(at.pos, "extern", "a program for %s uses no dynamic library", on)
			}
		}
	case number.Kind == core.Num && number.Num.IsInt64() && number.Num.Int64() < 1<<16:
		if e.Number = int(number.Num.Int64()); how.Kind == core.Neg {
			e.Number = -e.Number
		}
	default:
		core.Fail(how.Pos, "extern", "the number of a system call stands here, or the name of a function of the system's library as a text")
	}
	if f.On == nil {
		f.On = map[string]core.Entry{}
	}
	f.On[on] = e
}

const symbolic = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_"

// reached requires an extern function to say how it is reached. The compiler
// makes the code of those that do not, and only the scheduler has them.
func (p *parser) reached(f *fnDecl) {
	if f.Extern && !f.Proof && f.On == nil && p.out == nil && p.src.home() != machinePath {
		core.Fail(f.Pos, "extern", "%s does not say how it is reached, as %s = 46 does", f.Name, core.Linux)
	}
	if f.Extern && len(f.params) > 0 {
		core.Fail(f.Pos, "extern", "%s is done by the system, which knows no types", f.Name)
	}
}

// passable requires that the system can take the parameters of f.
func (c *checker) passable(f *core.Fn) {
	if f.On == nil {
		return
	}
	if fromLibrary(f) {
		c.later(func() { c.passableTo(f) })
		return
	}
	adds := false
	for i, p := range f.Params {
		switch t := p.Type; {
		case p.Mode == core.Own && t.IsInt():
		case t.Kind == core.Slice && t.Elem.IsInt():
		case t.Kind == core.Vec && p.Mode == core.MutRef && t.Elem.Kind == core.U8 && !adds:
			adds = true
			if i+1 == len(f.Params) || !f.Params[i+1].Type.IsInt() {
				core.Fail(f.Pos, "extern", "after %s stands an int, the number of bytes that may be added to it", p.Name)
			}
		default:
			core.Fail(f.Pos, "extern", "the system cannot take %s: it takes numbers, lists of numbers, mut views of them and one mut bytes that it adds to", p.Name)
		}
	}
	if f.Result.Kind != core.I64 && (f.Result.Kind != core.Unit || adds) {
		core.Fail(f.Pos, "extern", "the result of %s has to be an int, which is what the system gives", f.Name)
	}
	if words := len(f.Params); words > registers {
		core.Fail(f.Pos, "extern", "%s passes %d values, and a system takes at most %d", f.Name, words, registers)
	}
}

// registers is how many values every system takes.
const registers = 6

// fromLibrary says whether some target has f in a library that is named.
func fromLibrary(f *core.Fn) bool {
	return slices.ContainsFunc(slices.Collect(maps.Values(f.On)), func(e core.Entry) bool { return e.Library != "" })
}

// passableTo requires that such a library can take the parameters of f.
func (c *checker) passableTo(f *core.Fn) {
	single := func(t *core.Type) bool { return t.IsInt() || t.Kind == core.Bool || t.Kind == core.Float }
	floats := 0
	for _, p := range f.Params {
		switch t := p.Type; {
		case p.Mode == core.Own && single(t):
			if t.Kind == core.Float {
				floats++
			}
		case t.Kind == core.Slice && single(t.Elem):
		default:
			core.Fail(f.Pos, "extern", "a library cannot take %s: it takes numbers, f64, bools, lists of those and mut views of them", p.Name)
		}
	}
	if f.Result.Kind != core.Unit && !single(f.Result) && !c.floats(f.Result) {
		core.Fail(f.Pos, "extern", "%s gives a number, an f64, a bool, a record of up to four f64 or nothing, as a function of a library does", f.Name)
	}
	if words := len(f.Params) - floats; words > inC || floats > inC {
		core.Fail(f.Pos, "extern", "%s passes %d f64 and %d other values, and a library takes at most %d of each", f.Name, floats, words, inC)
	}
}

// floats says that t is a record of up to four floats, each of which C gives in a
// register of its own.
func (c *checker) floats(t *core.Type) bool {
	if t.Kind != core.Named {
		return false
	}
	d := c.prog.Type(t.Name)
	if d.Drop != "" || len(d.Machine) != 1 || len(d.Machine[0].Fields) == 0 || len(d.Machine[0].Fields) > 4 {
		return false
	}
	return !slices.ContainsFunc(d.Machine[0].Fields, func(p core.Param) bool { return p.Ghost || p.Type.Kind != core.Float })
}

// inC is how many floats, and how many other values, C passes in registers.
const inC = 8
