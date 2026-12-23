package arm64

import (
	"fmt"

	"github.com/saltbo/attest/pkg/core"
)

const (
	sysExit  = 1
	sysWrite = 4

	ExitBadArguments = 2
	ExitPrecondition = 3
)

func runnable(e *core.Expr) bool {
	switch e.Kind {
	case core.Num:
		return e.Num.IsInt64()
	case core.Truth, core.Var:
		return true
	case core.Neg:
		return e.Args[0].Kind == core.Num && e.Args[0].Num.IsInt64()
	case core.Len:
		return e.Args[0].Kind == core.Var
	case core.Not, core.And, core.Or, core.Lt, core.Le, core.Eq, core.Ne:
		for _, a := range e.Args {
			if !runnable(a) {
				return false
			}
		}
		return true
	}
	return false
}

// start lays out: x19 argument count, x20 argument vector, fp the argument
// slots, x21 the list built from the trailing arguments, x22 its length.
func start(a *asm, f *core.Fn) error {
	if f.Implements == nil {
		return fmt.Errorf("%s implements no spec, so it cannot be a program", f.Name)
	}
	c := &function{a, map[string]int{}, ""}
	n, scalars, list := 0, 0, false
	for i, p := range f.Params {
		switch {
		case p.Type == core.Bool:
			return fmt.Errorf("%s: a bool parameter cannot be read from the command line yet", f.Name)
		case p.Type == core.List && i != len(f.Params)-1:
			return fmt.Errorf("%s: only the last parameter of a program can be a list", f.Name)
		case p.Type == core.List:
			list = true
		default:
			scalars++
		}
		c.slots[f.Implements.Params[i].Name] = n
		n += width(p.Type)
	}
	for _, e := range f.Implements.Requires {
		if !runnable(e) {
			return fmt.Errorf("%s: the precondition at %s is too rich to check when the program starts", f.Name, e.Pos)
		}
	}

	a.subi(19, 0, 1)
	a.mov(20, 1)
	a.subi(sp, sp, 80)
	a.addi(fp, sp, 0)
	a.cmpi(19, scalars)
	if list {
		a.bcond(lt, "bad arguments")
	} else {
		a.bcond(ne, "bad arguments")
	}
	for i := 0; i < scalars; i++ {
		a.ldr(0, 20, i+1)
		a.bl("parse")
		a.str(0, fp, i)
	}
	if list {
		a.subi(22, 19, scalars)
		a.addi(9, 22, 1)
		a.load(10, 2)
		a.udiv(9, 9, 10)
		a.load(10, 16)
		a.mul(9, 9, 10)
		a.subSP(sp, sp, 9)
		a.addi(21, sp, 0)
		a.load(23, 0)
		a.label("read")
		a.cmp(23, 22)
		a.bcond(ge, "read done")
		a.addi(9, 23, scalars+1)
		a.ldrIndex(0, 20, 9)
		a.bl("parse")
		a.strIndex(0, 21, 23)
		a.addi(23, 23, 1)
		a.b("read")
		a.label("read done")
		a.str(21, fp, scalars)
		a.str(22, fp, scalars+1)
	}
	for _, e := range f.Implements.Requires {
		c.expr(e)
		a.cbz(0, "bad precondition")
	}
	for i := 0; i < n; i++ {
		a.ldr(reg(i), fp, i)
	}
	a.bl("fn " + f.Name)

	switch f.Result {
	case core.Int:
		a.bl("print")
	case core.Bool:
		no := a.unique("false")
		a.cbz(0, no)
		text(a, "True")
		a.b("end")
		a.label(no)
		text(a, "False")
	case core.None:
		a.load(23, 0)
		a.label("write")
		a.cmp(23, 22)
		a.bcond(ge, "end")
		first := a.unique("first")
		a.cbz(23, first)
		text(a, " ")
		a.label(first)
		a.ldrIndex(0, 21, 23)
		a.bl("print")
		a.addi(23, 23, 1)
		a.b("write")
	}
	a.label("end")
	text(a, "\n")
	a.load(0, 0)
	a.syscall(sysExit)

	a.label("bad arguments")
	a.load(0, ExitBadArguments)
	a.syscall(sysExit)
	a.label("bad precondition")
	a.load(0, ExitPrecondition)
	a.syscall(sysExit)
	parse(a)
	printInt(a)
	return nil
}

func text(a *asm, s string) {
	var word uint64
	for i := len(s) - 1; i >= 0; i-- {
		word = word<<8 | uint64(s[i])
	}
	a.load(9, word)
	a.push(9)
	a.load(0, 1)
	a.addi(1, sp, 0)
	a.load(2, uint64(len(s)))
	a.syscall(sysWrite)
	a.addi(sp, sp, 16)
}

// parse reads the decimal text at x0 into x0, or leaves for "bad arguments".
func parse(a *asm) {
	a.label("parse")
	a.load(1, 0)
	a.load(2, 0)
	a.load(3, 0)
	a.load(5, 10)
	a.ldrb(4, 0, 0)
	a.cmpi(4, '-')
	a.bcond(ne, "digit")
	a.load(3, 1)
	a.addi(0, 0, 1)
	a.label("digit")
	a.ldrb(4, 0, 0)
	a.cbz(4, "digits end")
	a.subi(4, 4, '0')
	a.cmpi(4, 10)
	a.bcond(hs, "bad arguments")
	a.addi(2, 2, 1)
	a.cmpi(2, 19)
	a.bcond(hi, "bad arguments")
	a.mul(1, 1, 5)
	a.add(1, 1, 4)
	a.addi(0, 0, 1)
	a.b("digit")
	a.label("digits end")
	a.cbz(2, "bad arguments")
	a.load(6, 1<<63-1)
	a.add(6, 6, 3)
	a.cmp(1, 6)
	a.bcond(hi, "bad arguments")
	a.mov(0, 1)
	a.cbz(3, "parsed")
	a.sub(0, zr, 1)
	a.label("parsed")
	a.ret()
}

// printInt writes x0 in decimal.
func printInt(a *asm) {
	a.label("print")
	a.subi(sp, sp, 32)
	a.addi(1, sp, 32)
	a.load(5, 10)
	a.load(3, 0)
	a.cmpi(0, 0)
	a.bcond(ge, "print digit")
	a.load(3, 1)
	a.sub(0, zr, 0)
	a.label("print digit")
	a.udiv(4, 0, 5)
	a.msub(6, 4, 5, 0)
	a.addi(6, 6, '0')
	a.subi(1, 1, 1)
	a.strb(6, 1, 0)
	a.mov(0, 4)
	a.cbnz(0, "print digit")
	a.cbz(3, "print out")
	a.load(6, '-')
	a.subi(1, 1, 1)
	a.strb(6, 1, 0)
	a.label("print out")
	a.addi(2, sp, 32)
	a.sub(2, 2, 1)
	a.load(0, 1)
	a.syscall(sysWrite)
	a.addi(sp, sp, 32)
	a.ret()
}
