package arm64

import (
	"fmt"
	"sort"

	"github.com/saltbo/attest/pkg/core"
)

type compiler struct {
	*asm
	prog   *core.Program
	sizes  map[string]int
	texts  map[string]string
	queued map[string]bool
	queue  []func()
	check  bool

	fn     *core.Fn
	locals map[string]core.Param
	slots  map[string]int
	used   int
	most   int
	exit   string
	result int
}

// Program compiles the code that runs a fn as a command: it reads the
// arguments, checks the precondition, calls the fn and prints the result.
// With checkMemory it also overwrites freed memory and fails on a leak.
func Program(prog *core.Program, entry *core.Fn, checkMemory bool) (code []byte, err error) {
	defer func() {
		if r := recover(); r != nil {
			limit, ok := r.(limitation)
			if !ok {
				panic(r)
			}
			err = limit
		}
	}()
	c := &compiler{
		asm: &asm{labels: map[string]int{}}, prog: prog, sizes: map[string]int{},
		texts: map[string]string{}, queued: map[string]bool{}, check: checkMemory,
	}
	c.start(entry)
	c.runtime()
	for _, f := range prog.Fns {
		if !f.Proof {
			c.function(f)
		}
	}
	for i := 0; i < len(c.queue); i++ {
		c.queue[i]()
	}
	return c.finish()
}

type limitation string

func (l limitation) Error() string { return string(l) }

func unsupported(format string, args ...any) { panic(limitation(fmt.Sprintf(format, args...))) }

// width is how many registers a parameter takes.
func width(p core.Param) int {
	if p.Mode != core.Own && p.Type.Kind == core.Slice {
		return 2
	}
	return 1
}

func (c *compiler) room(p core.Param) int {
	if p.Mode != core.Own {
		return width(p)
	}
	return c.words(p.Type)
}

func (c *compiler) reserve(n int) int {
	at := c.used
	c.used += n
	c.most = max(c.most, c.used)
	return at
}

func (c *compiler) frame(d reg, slot int) {
	if 8*slot <= 4095 {
		c.addi(d, fp, 8*slot)
		return
	}
	c.load(9, uint64(8*slot))
	c.add(d, fp, 9)
}

func (c *compiler) function(f *core.Fn) {
	c.fn, c.locals, c.slots, c.used, c.most, c.exit = f, f.Locals, map[string]int{}, 0, 0, c.unique("exit")
	c.label("fn " + f.Name)
	c.emit(0xA9BF7BFD)
	open := len(c.code)
	c.emit(0)
	c.emit(0)
	c.addi(fp, sp, 0)
	c.stackLeft()
	c.result = c.reserve(1)
	c.str(8, fp, c.result)
	var names []string
	for n := range f.Locals {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		c.slots[n] = c.reserve(c.room(f.Locals[n]))
	}
	r := 0
	incoming := c.reserve(8)
	for _, p := range f.Params {
		for i := 0; i < width(p); i++ {
			if r == 8 {
				unsupported("%s takes more than eight argument registers", f.Name)
			}
			c.str(reg(r), fp, incoming+r)
			r++
		}
	}
	r = 0
	for _, p := range f.Params {
		if p.Mode == core.Own && !scalar(p.Type) {
			c.ldr(1, fp, incoming+r)
			c.frame(0, c.slots[p.Name])
			c.move(c.words(p.Type))
		} else {
			for i := 0; i < width(p); i++ {
				c.ldr(0, fp, incoming+r+i)
				c.str(0, fp, c.slots[p.Name]+i)
			}
		}
		r += width(p)
	}
	c.block(f.Body)
	c.label(c.exit)
	size := (8*c.most + 15) &^ 15
	if size >= 1<<24 {
		unsupported("%s needs too large a frame", f.Name)
	}
	c.code[open] = 0xD1400000 | uint32(size>>12)<<10 | 31<<5 | 31
	c.code[open+1] = 0xD1000000 | uint32(size&4095)<<10 | 31<<5 | 31
	c.addi(sp, fp, 0)
	c.emit(0x91400000 | uint32(size>>12)<<10 | 31<<5 | 31)
	c.emit(0x91000000 | uint32(size&4095)<<10 | 31<<5 | 31)
	c.emit(0xA8C17BFD)
	c.ret()
}

// stackSize is what a program may use of the 8 MB that macOS gives it.
const stackSize = 7 << 20

// stackLeft stops the program before its calls outgrow the stack.
func (c *compiler) stackLeft() {
	c.ldr(9, 28, heapStack)
	c.addi(10, sp, 0)
	c.cmp(10, 9)
	c.bcond(lo, "no stack")
}

// move copies n words from x1 to x0.
func (c *compiler) move(n int) {
	if n > 16 {
		c.load(2, uint64(8*n))
		c.bl("copy")
		return
	}
	for i := 0; i < n; i++ {
		c.ldr(2, 1, i)
		c.str(2, 0, i)
	}
}

func (c *compiler) block(b []*core.Stmt) {
	for _, s := range b {
		if !s.Ghost {
			before := c.used
			c.stmt(s)
			c.used = before
		}
	}
}

func (c *compiler) stmt(s *core.Stmt) {
	switch s.Kind {
	case core.Let:
		c.into(s.Expr, c.slots[s.Name])
	case core.Assign:
		if scalar(s.Place.Type) {
			c.expr(s.Expr)
			c.push(0)
			c.address(s.Place)
			c.pop(1)
			if narrow(s.Place) {
				c.strb(1, 0, 0)
			} else {
				c.str(1, 0, 0)
			}
			return
		}
		n := c.words(s.Place.Type)
		at := c.reserve(n)
		c.into(s.Expr, at)
		c.address(s.Place)
		if s.DropOld {
			c.push(0)
			c.bl(c.helper("drop", s.Place.Type))
			c.pop(0)
		}
		c.frame(1, at)
		c.move(n)
	case core.Do:
		c.effect(s.Expr)
	case core.Block:
		c.block(s.Then)
	case core.If:
		no, end := c.unique("else"), c.unique("end")
		c.expr(s.Expr)
		c.cbz(0, no)
		c.block(s.Then)
		c.b(end)
		c.label(no)
		c.block(s.Else)
		c.label(end)
	case core.While:
		top, end := c.unique("loop"), c.unique("end")
		c.label(top)
		before := c.used
		c.expr(s.Expr)
		c.used = before
		c.cbz(0, end)
		c.block(s.Then)
		c.b(top)
		c.label(end)
	case core.Match:
		c.match(s)
	case core.Free:
		c.drops(s.Drops)
	case core.Return:
		c.leaveWith(s)
	}
}

func (c *compiler) drops(names []string) {
	for _, n := range names {
		c.frame(0, c.slots[n])
		c.bl(c.helper("drop", c.locals[n].Type))
	}
}

func (c *compiler) leaveWith(s *core.Stmt) {
	switch {
	case s.Expr == nil:
		c.drops(s.Drops)
	case scalar(s.Expr.Type):
		c.expr(s.Expr)
		c.push(0)
		c.drops(s.Drops)
		c.pop(0)
	default:
		n := c.words(s.Expr.Type)
		at := c.reserve(n)
		c.into(s.Expr, at)
		c.drops(s.Drops)
		c.ldr(0, fp, c.result)
		c.frame(1, at)
		c.move(n)
	}
	c.b(c.exit)
}

func (c *compiler) match(s *core.Stmt) {
	at := c.reserve(1)
	c.address(s.Expr)
	c.str(0, fp, at)
	d := c.prog.Type(s.Expr.Type.Name)
	end := c.unique("matched")
	for _, a := range s.Arms {
		next := c.unique("arm")
		if !d.Struct {
			c.ldr(1, fp, at)
			c.ldr(1, 1, 0)
			c.cmpi(1, a.Variant)
			c.bcond(ne, next)
		}
		for i, n := range a.Binds {
			if n == "_" {
				continue
			}
			c.ldr(0, fp, at)
			from := c.offset(s.Expr.Type, a.Variant, i)
			if t := c.locals[n].Type; c.locals[n].Mode == core.Own && !scalar(t) {
				c.advance(0, 8*from)
				c.mov(1, 0)
				c.frame(0, c.slots[n])
				c.move(c.words(t))
				continue
			} else if scalar(t) {
				c.ldr(0, 0, from)
			} else {
				c.advance(0, 8*from)
			}
			c.str(0, fp, c.slots[n])
		}
		c.block(a.Body)
		c.b(end)
		c.label(next)
	}
	c.label(end)
}

// narrow says whether a place holds one byte instead of a word.
func narrow(e *core.Expr) bool { return e.Kind == core.Index && e.Type.Kind == core.U8 }

// address leaves the address of a place in x0.
func (c *compiler) address(e *core.Expr) {
	switch e.Kind {
	case core.Var:
		if c.locals[e.Name].Mode == core.Own {
			c.frame(0, c.slots[e.Name])
		} else {
			c.ldr(0, fp, c.slots[e.Name])
		}
	case core.Field:
		c.address(e.Args[0])
		c.advance(0, 8*c.offset(e.Args[0].Type, 0, e.Index))
	case core.Index:
		c.expr(e.Args[1])
		c.push(0)
		c.elements(e.Args[0])
		c.pop(1)
		if n := c.stride(e.Type); n != 1 {
			c.load(9, uint64(n))
			c.mul(1, 1, 9)
		}
		c.add(0, 0, 1)
	}
}

// slice says whether a place is a pointer and length passed as an argument.
func (c *compiler) slice(e *core.Expr) bool {
	return e.Kind == core.Var && c.locals[e.Name].Type.Kind == core.Slice
}

// elements leaves the address of a sequence's first element in x0.
func (c *compiler) elements(e *core.Expr) {
	c.address(e)
	if !c.slice(e) {
		c.ldr(0, 0, 0)
	}
}

func (c *compiler) length(e *core.Expr) {
	if c.slice(e) {
		c.ldr(0, fp, c.slots[e.Name]+1)
		return
	}
	c.address(e)
	c.ldr(0, 0, 1)
}

// into stores the value of e in the frame.
func (c *compiler) into(e *core.Expr, at int) {
	if scalar(e.Type) {
		c.expr(e)
		c.str(0, fp, at)
		return
	}
	switch e.Kind {
	case core.Var, core.Field, core.Index:
		c.address(e)
		c.mov(1, 0)
		c.frame(0, at)
		c.move(c.words(e.Type))
	case core.Make:
		for i, a := range e.Args {
			c.into(a, at+c.offset(e.Type, e.Variant, i))
		}
		if !c.prog.Type(e.Type.Name).Struct {
			c.load(0, uint64(e.Variant))
			c.str(0, fp, at)
		}
	case core.Text:
		c.vec(at, len(e.Name), 1)
		c.adr(1, c.data(e.Name))
		c.load(2, uint64(len(e.Name)))
		c.bl("copy")
	case core.ListOf:
		c.list(e, at)
	case core.Call:
		c.call(e, at)
	case core.Builtin:
		c.builtin(e, at)
	default:
		panic("value has no machine code at " + e.Pos.String())
	}
}

// vec makes a full Vec of n elements at a frame slot and leaves its memory in x0.
func (c *compiler) vec(at, n, stride int) {
	c.load(0, uint64(n*stride))
	c.bl("alloc")
	c.str(0, fp, at)
	c.load(1, uint64(n))
	c.str(1, fp, at+1)
	c.str(1, fp, at+2)
}

func (c *compiler) list(e *core.Expr, at int) {
	n, stride := c.words(e.Type.Elem), c.stride(e.Type.Elem)
	parts := c.reserve(n * len(e.Args))
	for i, a := range e.Args {
		c.into(a, parts+i*n)
	}
	c.vec(at, len(e.Args), stride)
	for i := range e.Args {
		c.ldr(0, fp, at)
		c.advance(0, i*stride)
		c.frame(1, parts+i*n)
		c.store(e.Type.Elem)
	}
}

// store copies one element from x1 to x0.
func (c *compiler) store(t *core.Type) {
	if t.Kind == core.U8 {
		c.ldr(2, 1, 0)
		c.strb(2, 0, 0)
		return
	}
	c.move(c.words(t))
}

// call leaves a scalar result in x0 and any other in the frame at into.
func (c *compiler) call(e *core.Expr, into int) {
	f := c.prog.Fn(e.Name)
	n := 0
	for i, p := range f.Params {
		a := e.Args[i]
		n += width(p)
		switch {
		case a.Kind == core.Text && p.Mode == core.Ref:
			c.adr(0, c.data(a.Name))
			c.push(0)
			c.load(0, uint64(len(a.Name)))
		case a.Kind == core.Borrow && p.Type.Kind == core.Slice:
			c.elements(a.Args[0])
			c.push(0)
			c.length(a.Args[0])
		case a.Kind == core.Borrow:
			c.address(a.Args[0])
		case scalar(p.Type):
			c.expr(a)
		default:
			at := c.reserve(c.words(p.Type))
			c.into(a, at)
			c.frame(0, at)
		}
		c.push(0)
	}
	for i := n - 1; i >= 0; i-- {
		c.pop(reg(i))
	}
	if into >= 0 {
		c.frame(8, into)
	}
	c.bl("fn " + e.Name)
}

func (c *compiler) effect(e *core.Expr) {
	if e.Kind == core.Call {
		c.call(e, -1)
		return
	}
	c.builtin(e, -1)
}

// builtin leaves a scalar result in x0 and any other in the frame at into.
func (c *compiler) builtin(e *core.Expr, into int) {
	place := e.Args[0].Args[0]
	t := place.Type
	switch e.Name {
	case "push":
		at := c.reserve(c.words(t.Elem))
		c.into(e.Args[1], at)
		c.address(place)
		c.load(1, uint64(c.stride(t.Elem)))
		c.bl("slot")
		c.frame(1, at)
		c.store(t.Elem)
	case "pop":
		c.address(place)
		c.ldr(1, 0, 1)
		c.subi(1, 1, 1)
		c.str(1, 0, 1)
		c.ldr(0, 0, 0)
		if t.Elem.Kind == core.U8 {
			c.ldrbIndex(0, 0, 1)
			return
		}
		c.load(9, uint64(c.stride(t.Elem)))
		c.mul(1, 1, 9)
		c.add(1, 0, 1)
		c.take(t.Elem, into)
	case "replace":
		n := c.words(t)
		at := c.reserve(n)
		c.into(e.Args[1], at)
		if narrow(place) {
			c.address(place)
			c.ldr(1, fp, at)
			c.ldrb(2, 0, 0)
			c.strb(1, 0, 0)
			c.mov(0, 2)
			return
		}
		old := into
		if scalar(t) {
			old = c.reserve(1)
		}
		c.address(place)
		c.push(0)
		c.mov(1, 0)
		c.frame(0, old)
		c.move(n)
		c.pop(0)
		c.frame(1, at)
		c.move(n)
		if scalar(t) {
			c.ldr(0, fp, old)
		}
	case "clone":
		switch {
		case c.slice(place):
			at := c.reserve(3)
			c.elements(place)
			c.str(0, fp, at)
			c.length(place)
			c.str(0, fp, at+1)
			c.frame(0, at)
			c.frame(1, into)
			c.bl(c.helper("clone", e.Type))
		case scalar(t):
			c.expr(place)
		default:
			c.address(place)
			c.frame(1, into)
			c.bl(c.helper("clone", t))
		}
	}
}

// take moves a value from x1 to where a builtin leaves its result.
func (c *compiler) take(t *core.Type, into int) {
	if scalar(t) {
		c.ldr(0, 1, 0)
		return
	}
	c.frame(0, into)
	c.move(c.words(t))
}

// expr leaves a scalar in x0.
func (c *compiler) expr(e *core.Expr) {
	pair := func() {
		c.expr(e.Args[0])
		c.push(0)
		c.expr(e.Args[1])
		c.pop(1)
	}
	compare := func(k cond) {
		pair()
		c.cmp(1, 0)
		c.cset(0, k)
	}
	switch e.Kind {
	case core.Num:
		c.load(0, e.Num.Uint64())
	case core.Truth:
		n := uint64(0)
		if e.Name == "True" {
			n = 1
		}
		c.load(0, n)
	case core.Var, core.Field, core.Index:
		c.address(e)
		if narrow(e) {
			c.ldrb(0, 0, 0)
		} else {
			c.ldr(0, 0, 0)
		}
	case core.Fit:
		c.expr(e.Args[0])
	case core.Neg:
		c.expr(e.Args[0])
		c.sub(0, zr, 0)
	case core.Not:
		c.expr(e.Args[0])
		c.cmpi(0, 0)
		c.cset(0, eq)
	case core.Add:
		pair()
		c.add(0, 1, 0)
	case core.Sub:
		pair()
		c.sub(0, 1, 0)
	case core.Mul:
		pair()
		c.mul(0, 1, 0)
	case core.Div:
		pair()
		c.sdiv(0, 1, 0)
	case core.Mod:
		pair()
		c.sdiv(2, 1, 0)
		c.msub(0, 2, 0, 1)
	case core.Eq:
		compare(eq)
	case core.Ne:
		compare(ne)
	case core.Lt:
		compare(lt)
	case core.Le:
		compare(le)
	case core.And, core.Or:
		end := c.unique("bool")
		c.expr(e.Args[0])
		if e.Kind == core.And {
			c.cbz(0, end)
		} else {
			c.cbnz(0, end)
		}
		c.expr(e.Args[1])
		c.label(end)
	case core.Len:
		c.length(e.Args[0])
	case core.Is:
		if c.prog.Type(e.Args[0].Type.Name).Struct {
			c.load(0, 1)
			return
		}
		c.address(e.Args[0])
		c.ldr(0, 0, 0)
		c.cmpi(0, e.Variant)
		c.cset(0, eq)
	case core.Call:
		c.call(e, -1)
	case core.Builtin:
		c.builtin(e, -1)
	default:
		panic("expression has no machine code at " + e.Pos.String())
	}
}
