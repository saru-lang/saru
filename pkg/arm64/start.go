package arm64

import "github.com/saltbo/attest/pkg/core"

func runnable(e *core.Expr) bool {
	switch e.Kind {
	case core.Num:
		return e.Num.IsInt64()
	case core.Truth:
		return true
	case core.Var:
		return scalar(e.Type)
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

func seqOf(t *core.Type, elem core.TypeKind) bool { return t.IsSeq() && t.Elem.Kind == elem }

// start is the code outside every proof. An integer parameter is read from
// its argument, a byte sequence from the file its argument names ("-" is
// standard input), and a final sequence of integers from all that remain.
// x19 counts the arguments and x20 points at them.
func (c *compiler) start(f *core.Fn) {
	if f.Implements == nil {
		unsupported("%s implements no spec, so it cannot be a program", f.Name)
	}
	fixed, rest := 0, false
	for i, p := range f.Params {
		switch {
		case p.Type.Kind == core.I64 && p.Mode == core.Own, seqOf(p.Type, core.U8):
			fixed++
		case seqOf(p.Type, core.I64) && i == len(f.Params)-1:
			rest = true
		default:
			unsupported("%s: a program cannot read parameter %s from its arguments", f.Name, p.Name)
		}
	}
	for _, e := range f.Implements.Requires {
		if !runnable(e) {
			unsupported("%s: the precondition at %s is too rich to check when the program starts", f.Name, e.Pos)
		}
	}

	const frame = 128
	c.subi(19, 0, 1)
	c.mov(20, 1)
	c.subi(sp, sp, 8*heapWords)
	c.addi(28, sp, 0)
	for i := 0; i < heapWords; i++ {
		c.str(zr, 28, i)
	}
	c.load(9, stackSize)
	c.subSP(9, sp, 9)
	c.str(9, 28, heapStack)
	c.subi(sp, sp, 8*frame)
	c.addi(fp, sp, 0)
	for i := 0; i < frame; i++ {
		c.str(zr, fp, i)
	}
	c.locals, c.slots, c.used = map[string]core.Param{}, map[string]int{}, 0
	c.cmpi(19, fixed)
	if rest {
		c.bcond(lt, "bad arguments")
	} else {
		c.bcond(ne, "bad arguments")
	}
	for i, p := range f.Params {
		at := c.reserve(3)
		name := f.Implements.Params[i].Name
		held := p.Type
		if p.Type.Kind == core.Slice {
			held = &core.Type{Kind: core.Vec, Elem: p.Type.Elem}
		}
		c.locals[name], c.slots[name] = core.Param{Name: name, Type: held}, at
		switch {
		case p.Type.Kind == core.I64:
			c.ldr(0, 20, i+1)
			c.bl("parse")
			c.str(0, fp, at)
		case seqOf(p.Type, core.U8):
			c.ldr(0, 20, i+1)
			c.frame(1, at)
			c.bl("read file")
		default:
			c.load(23, uint64(i+1))
			c.label("read")
			c.cmp(23, 19)
			c.bcond(hi, "read done")
			c.ldrIndex(0, 20, 23)
			c.bl("parse")
			c.mov(24, 0)
			c.frame(0, at)
			c.load(1, 8)
			c.bl("slot")
			c.str(24, 0, 0)
			c.addi(23, 23, 1)
			c.b("read")
			c.label("read done")
		}
	}
	for _, e := range f.Implements.Requires {
		c.expr(e)
		c.cbz(0, "bad precondition")
	}
	r := 0
	for i, p := range f.Params {
		at := c.slots[f.Implements.Params[i].Name]
		switch {
		case p.Type.Kind == core.Slice:
			c.ldr(reg(r), fp, at)
			c.ldr(reg(r+1), fp, at+1)
		case scalar(p.Type):
			c.ldr(reg(r), fp, at)
		default:
			c.frame(reg(r), at)
		}
		r += width(p)
	}
	out := c.reserve(c.words(f.Result))
	if c.used > frame {
		unsupported("%s: the result is too large for a program", f.Name)
	}
	c.frame(8, out)
	c.bl("fn " + f.Name)

	switch {
	case f.Result.Kind == core.I64:
		c.bl("print")
		c.text("\n")
	case f.Result.Kind == core.Bool:
		no, end := c.unique("false"), c.unique("shown")
		c.cbz(0, no)
		c.text("True\n")
		c.b(end)
		c.label(no)
		c.text("False\n")
		c.label(end)
	case f.Result.Kind == core.Unit:
		c.show(f.Params[len(f.Params)-1].Type, c.slots[f.Implements.Params[len(f.Params)-1].Name])
	default:
		c.show(f.Result, out)
	}
	if c.prog.Owns(f.Result) {
		c.frame(0, out)
		c.bl(c.helper("drop", f.Result))
	}
	for i, p := range f.Params {
		n := f.Implements.Params[i].Name
		if t := c.locals[n].Type; p.Mode != core.Own && c.prog.Owns(t) {
			c.frame(0, c.slots[n])
			c.bl(c.helper("drop", t))
		}
	}
	c.load(0, 0)
	if c.check {
		ok := c.unique("clean")
		c.ldr(1, 28, heapLive)
		c.cbz(1, ok)
		c.load(0, ExitLeak)
		c.label(ok)
	}
	c.syscall(sysExit)

	c.label("bad arguments")
	c.load(0, ExitBadArguments)
	c.syscall(sysExit)
	c.label("bad precondition")
	c.load(0, ExitPrecondition)
	c.syscall(sysExit)
	c.parse()
	c.printInt()
	c.readFile()
}

// show prints a sequence: bytes as they are, integers on one line.
func (c *compiler) show(t *core.Type, at int) {
	switch {
	case seqOf(t, core.U8):
		loop, end := c.unique("write"), c.unique("written")
		c.ldr(23, fp, at)
		c.ldr(24, fp, at+1)
		c.label(loop)
		c.cbz(24, end)
		c.load(0, 1)
		c.mov(1, 23)
		c.mov(2, 24)
		c.syscall(sysWrite)
		c.bcond(hs, "bad arguments")
		c.add(23, 23, 0)
		c.sub(24, 24, 0)
		c.b(loop)
		c.label(end)
	case seqOf(t, core.I64):
		c.load(23, 0)
		loop, end, first := c.unique("item"), c.unique("items"), c.unique("first")
		c.label(loop)
		c.ldr(1, fp, at+1)
		c.cmp(23, 1)
		c.bcond(hs, end)
		c.cbz(23, first)
		c.text(" ")
		c.label(first)
		c.ldr(1, fp, at)
		c.ldrIndex(0, 1, 23)
		c.bl("print")
		c.addi(23, 23, 1)
		c.b(loop)
		c.label(end)
		c.text("\n")
	default:
		unsupported("a program cannot print a %s", t)
	}
}

func (c *compiler) text(s string) {
	c.load(0, 1)
	c.adr(1, c.data(s))
	c.load(2, uint64(len(s)))
	c.syscall(sysWrite)
}

// readFile appends the file named at x0 to the byte Vec at x1.
func (c *compiler) readFile() {
	c.label("read file")
	c.enter(21, 22, 23, 24)
	c.mov(21, 1)
	c.mov(22, 0)
	c.ldrb(1, 22, 0)
	c.cmpi(1, '-')
	c.bcond(ne, "open")
	c.ldrb(1, 22, 1)
	c.cbnz(1, "open")
	c.load(22, 0)
	c.b("opened")
	c.label("open")
	c.load(1, 0)
	c.load(2, 0)
	c.syscall(sysOpen)
	c.bcond(hs, "bad arguments")
	c.mov(22, 0)
	c.label("opened")
	c.subi(sp, sp, 4080)
	c.label("fill")
	c.mov(0, 22)
	c.addi(1, sp, 0)
	c.load(2, 4080)
	c.syscall(sysRead)
	c.bcond(hs, "bad arguments")
	c.cbz(0, "filled")
	c.mov(23, 0)
	c.load(24, 0)
	c.label("each byte")
	c.mov(0, 21)
	c.load(1, 1)
	c.bl("slot")
	c.addi(1, sp, 0)
	c.ldrbIndex(1, 1, 24)
	c.strb(1, 0, 0)
	c.addi(24, 24, 1)
	c.cmp(24, 23)
	c.bcond(ne, "each byte")
	c.b("fill")
	c.label("filled")
	c.addi(sp, sp, 4080)
	c.leave(21, 22, 23, 24)
}

// parse reads the decimal text at x0 into x0, or leaves for "bad arguments".
func (c *compiler) parse() {
	c.label("parse")
	c.load(1, 0)
	c.load(2, 0)
	c.load(3, 0)
	c.load(5, 10)
	c.ldrb(4, 0, 0)
	c.cmpi(4, '-')
	c.bcond(ne, "digit")
	c.load(3, 1)
	c.addi(0, 0, 1)
	c.label("digit")
	c.ldrb(4, 0, 0)
	c.cbz(4, "digits end")
	c.subi(4, 4, '0')
	c.cmpi(4, 10)
	c.bcond(hs, "bad arguments")
	c.addi(2, 2, 1)
	c.cmpi(2, 19)
	c.bcond(hi, "bad arguments")
	c.mul(1, 1, 5)
	c.add(1, 1, 4)
	c.addi(0, 0, 1)
	c.b("digit")
	c.label("digits end")
	c.cbz(2, "bad arguments")
	c.load(6, 1<<63-1)
	c.add(6, 6, 3)
	c.cmp(1, 6)
	c.bcond(hi, "bad arguments")
	c.mov(0, 1)
	c.cbz(3, "parsed")
	c.sub(0, zr, 1)
	c.label("parsed")
	c.ret()
}

// printInt writes x0 in decimal.
func (c *compiler) printInt() {
	c.label("print")
	c.subi(sp, sp, 32)
	c.addi(1, sp, 32)
	c.load(5, 10)
	c.load(3, 0)
	c.cmpi(0, 0)
	c.bcond(ge, "print digit")
	c.load(3, 1)
	c.sub(0, zr, 0)
	c.label("print digit")
	c.udiv(4, 0, 5)
	c.msub(6, 4, 5, 0)
	c.addi(6, 6, '0')
	c.subi(1, 1, 1)
	c.strb(6, 1, 0)
	c.mov(0, 4)
	c.cbnz(0, "print digit")
	c.cbz(3, "print out")
	c.load(6, '-')
	c.subi(1, 1, 1)
	c.strb(6, 1, 0)
	c.label("print out")
	c.addi(2, sp, 32)
	c.sub(2, 2, 1)
	c.load(0, 1)
	c.syscall(sysWrite)
	c.addi(sp, sp, 32)
	c.ret()
}
