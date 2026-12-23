package arm64

import (
	"fmt"

	"github.com/saltbo/attest/pkg/core"
)

const maxSlots = 500

type function struct {
	*asm
	slots map[string]int
	exit  string
}

// Program compiles the code that runs a fn as a command: it reads the
// arguments, checks the precondition, calls the fn and prints the result.
func Program(prog *core.Program, entry *core.Fn) ([]byte, error) {
	a := &asm{labels: map[string]int{}}
	if err := start(a, entry); err != nil {
		return nil, err
	}
	for _, f := range prog.Fns {
		if f.Proof {
			continue
		}
		if err := compile(a, f); err != nil {
			return nil, err
		}
	}
	return a.finish()
}

func width(t core.Type) int {
	if t == core.List {
		return 2
	}
	return 1
}

func compile(a *asm, f *core.Fn) error {
	c := &function{a, map[string]int{}, a.unique("exit")}
	n := 0
	place := func(name string, t core.Type) {
		c.slots[name] = n
		n += width(t)
	}
	for _, p := range f.Params {
		place(p.Name, p.Type)
	}
	if n > 8 {
		return fmt.Errorf("%s: more than eight argument registers are not supported yet", f.Name)
	}
	params := n
	var visit func(b []*core.Stmt)
	visit = func(b []*core.Stmt) {
		for _, s := range b {
			if s.Declares && !s.Ghost {
				place(s.Name, s.Type)
			}
			visit(s.Then)
			visit(s.Else)
		}
	}
	visit(f.Body)
	if n > maxSlots {
		return fmt.Errorf("%s: more than %d variables are not supported yet", f.Name, maxSlots)
	}
	frame := (n*8 + 15) &^ 15
	a.label("fn " + f.Name)
	a.emit(0xA9BF7BFD)
	a.subi(sp, sp, frame)
	a.addi(fp, sp, 0)
	for i := 0; i < params; i++ {
		a.str(reg(i), fp, i)
	}
	c.block(f.Body)
	a.label(c.exit)
	a.addi(sp, fp, frame)
	a.emit(0xA8C17BFD)
	a.ret()
	return nil
}

func (c *function) block(b []*core.Stmt) {
	for _, s := range b {
		if s.Ghost {
			continue
		}
		switch s.Kind {
		case core.Let, core.Assign:
			c.expr(s.Expr)
			c.str(0, fp, c.slots[s.Name])
		case core.Store:
			c.expr(s.Index)
			c.push(0)
			c.expr(s.Expr)
			c.pop(1)
			c.ldr(2, fp, c.slots[s.Name])
			c.strIndex(0, 2, 1)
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
			c.expr(s.Expr)
			c.cbz(0, end)
			c.block(s.Then)
			c.b(top)
			c.label(end)
		case core.CallStmt:
			c.call(s)
		case core.Return:
			if s.Expr != nil {
				c.expr(s.Expr)
			}
			c.b(c.exit)
		}
	}
}

func (c *function) call(s *core.Stmt) {
	n := 0
	for _, a := range s.Args {
		if a.Type == core.List {
			c.ldr(0, fp, c.slots[a.Name])
			c.push(0)
			c.ldr(0, fp, c.slots[a.Name]+1)
		} else {
			c.expr(a)
		}
		c.push(0)
		n += width(a.Type)
	}
	for i := n - 1; i >= 0; i-- {
		c.pop(reg(i))
	}
	c.bl("fn " + s.Callee)
	if s.Name != "" {
		c.str(0, fp, c.slots[s.Name])
	}
}

func (c *function) pair(e *core.Expr) {
	c.expr(e.Args[0])
	c.push(0)
	c.expr(e.Args[1])
	c.pop(1)
}

func (c *function) expr(e *core.Expr) {
	compare := func(k cond) {
		c.pair(e)
		c.cmp(1, 0)
		c.cset(0, k)
	}
	switch e.Kind {
	case core.Num:
		c.load(0, e.Num.Uint64())
	case core.Truth:
		if e.Name == "True" {
			c.load(0, 1)
		} else {
			c.load(0, 0)
		}
	case core.Var:
		c.ldr(0, fp, c.slots[e.Name])
	case core.Neg:
		c.expr(e.Args[0])
		c.sub(0, zr, 0)
	case core.Not:
		c.expr(e.Args[0])
		c.cmpi(0, 0)
		c.cset(0, eq)
	case core.Add:
		c.pair(e)
		c.add(0, 1, 0)
	case core.Sub:
		c.pair(e)
		c.sub(0, 1, 0)
	case core.Mul:
		c.pair(e)
		c.mul(0, 1, 0)
	case core.Div:
		c.pair(e)
		c.sdiv(0, 1, 0)
	case core.Mod:
		c.pair(e)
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
	case core.Index:
		c.expr(e.Args[1])
		c.ldr(1, fp, c.slots[e.Args[0].Name])
		c.ldrIndex(0, 1, 0)
	case core.Len:
		c.ldr(0, fp, c.slots[e.Args[0].Name]+1)
	default:
		panic("expression has no machine code at " + e.Pos.String())
	}
}
