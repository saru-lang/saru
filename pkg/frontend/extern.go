package frontend

import (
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
// address of its elements, or 0 if it has none. After a mut Bytes comes the
// number of bytes that may be added to it. The system gets where its bytes end
// and that number, or how many more it has room for if that is less. Then it has
// as many more as the result says. A result below 0 is minus the number of an
// error.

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

// drops requires that such a method can run anywhere.
func (p *parser) drops(f *fnDecl) {
	p.system(f.Pos)
	if len(f.Params) != 1 || f.Params[0].Name != "self" || f.Params[0].Mode != unsettled && f.Params[0].Mode != core.MutRef || f.Result.Kind != core.Unit || len(f.Requires) > 0 {
		core.Fail(f.Pos, "signature", "drop takes self or mut self and nothing else, gives nothing and requires nothing")
	}
}

// slow marks calls that may take long, during which other tasks go on.
const slow = "slow"

// system requires that a declaration belongs to the standard library.
func (p *parser) system(pos core.Pos) {
	if !p.src.std() {
		core.Fail(pos, "extern", "only the standard library reaches the operating system")
	}
}

// condition reads "extern const linux" or "extern const x86", which are true on
// that system and on that processor alone, or "extern const channels", which is
// true in a program that has one. What tests them is proved for both answers.
func (p *parser) condition() {
	p.system(p.next().pos)
	p.next()
	n := p.name()
	if !slices.Contains([]string{core.OnLinux, core.OnX86, core.WithChannels}, n.text) || p.src.consts[n.text] != nil {
		core.Fail(n.pos, "extern", "%s, %s and %s are the only constants that the toolchain sets, and each is declared once", core.OnLinux, core.OnX86, core.WithChannels)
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
	if f.Extern && f.On == nil && p.out == nil && p.src.home() != machinePath {
		core.Fail(f.Pos, "extern", "%s does not say how it is reached, as %s = 46 does", f.Name, core.Linux)
	}
	if f.Extern && len(f.params) > 0 {
		core.Fail(f.Pos, "extern", "%s is done by the system, which knows no types", f.Name)
	}
}

// passable requires that the system can take the parameters of f.
func passable(f *core.Fn) {
	if f.On == nil {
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
			core.Fail(f.Pos, "extern", "the system cannot take %s: it takes numbers, lists of numbers, mut views of them and one mut Bytes that it adds to", p.Name)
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
