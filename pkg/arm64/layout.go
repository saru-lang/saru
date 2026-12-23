package arm64

import (
	"fmt"

	"github.com/saltbo/attest/pkg/core"
)

// words is the size of a value in a frame or a structure.
func (c *compiler) words(t *core.Type) int {
	switch t.Kind {
	case core.Vec:
		return 3
	case core.Slice:
		return 2
	case core.Unit:
		return 0
	case core.Named:
		if n, ok := c.sizes[t.Name]; ok {
			return n
		}
		d := c.prog.Type(t.Name)
		n := 0
		for _, v := range d.Machine {
			sum := 0
			for _, f := range v.Fields {
				sum += c.words(f.Type)
			}
			n = max(n, sum)
		}
		if !d.Struct {
			n++
		}
		c.sizes[t.Name] = n
		return n
	}
	return 1
}

// stride is the size in bytes of an element of a Vec.
func (c *compiler) stride(t *core.Type) int {
	if t.Kind == core.U8 {
		return 1
	}
	return 8 * c.words(t)
}

func scalar(t *core.Type) bool { return t.IsInt() || t.Kind == core.Bool }

// offset is where a field starts within its value, in words.
func (c *compiler) offset(t *core.Type, variant, index int) int {
	d := c.prog.Type(t.Name)
	n := 0
	if !d.Struct {
		n = 1
	}
	for _, f := range d.Machine[variant].Fields[:index] {
		n += c.words(f.Type)
	}
	return n
}

// helper names a routine that works on one type and queues its generation.
func (c *compiler) helper(kind string, t *core.Type) string {
	name := kind + " " + t.String()
	if !c.queued[name] {
		c.queued[name] = true
		c.queue = append(c.queue, func() {
			c.label(name)
			if kind == "drop" {
				c.dropper(t)
			} else {
				c.cloner(t)
			}
		})
	}
	return name
}

func (c *compiler) enter(saved ...reg) {
	c.emit(0xA9BF7BFD)
	for _, r := range saved {
		c.push(r)
	}
}

func (c *compiler) leave(saved ...reg) {
	for i := len(saved) - 1; i >= 0; i-- {
		c.pop(saved[i])
	}
	c.emit(0xA8C17BFD)
	c.ret()
}

// dropper frees what the value at x0 owns.
func (c *compiler) dropper(t *core.Type) {
	c.enter(19, 20, 21)
	c.stackLeft()
	c.mov(19, 0)
	if t.Kind == core.Vec {
		if c.prog.Owns(t.Elem) {
			loop, end := c.unique("drop"), c.unique("dropped")
			c.ldr(20, 19, 0)
			c.ldr(21, 19, 1)
			c.label(loop)
			c.cbz(21, end)
			c.mov(0, 20)
			c.bl(c.helper("drop", t.Elem))
			c.advance(20, c.stride(t.Elem))
			c.subi(21, 21, 1)
			c.b(loop)
			c.label(end)
		}
		c.ldr(0, 19, 0)
		c.ldr(1, 19, 2)
		c.load(2, uint64(c.stride(t.Elem)))
		c.mul(1, 1, 2)
		c.bl("free")
	} else {
		c.eachVariant(t, func(v int, f core.Param, at int) {
			if c.prog.Owns(f.Type) {
				c.mov(0, 19)
				c.advance(0, 8*at)
				c.bl(c.helper("drop", f.Type))
			}
		})
	}
	c.leave(19, 20, 21)
}

// eachVariant runs visit for the fields of the variant that the value at x19
// has, choosing it by its tag at run time.
func (c *compiler) eachVariant(t *core.Type, visit func(variant int, f core.Param, at int)) {
	d := c.prog.Type(t.Name)
	end := c.unique("variants")
	for v := range d.Machine {
		next := c.unique("variant")
		if !d.Struct {
			c.ldr(9, 19, 0)
			c.cmpi(9, v)
			c.bcond(ne, next)
		}
		for i, f := range d.Machine[v].Fields {
			visit(v, f, c.offset(t, v, i))
		}
		c.b(end)
		c.label(next)
	}
	c.label(end)
}

// cloner copies the value at x0 to x1 with memory of its own.
func (c *compiler) cloner(t *core.Type) {
	c.enter(19, 20, 21, 22)
	c.stackLeft()
	c.mov(19, 0)
	c.mov(20, 1)
	if t.Kind == core.Vec {
		size := c.stride(t.Elem)
		c.ldr(21, 19, 1)
		c.str(21, 20, 1)
		c.str(21, 20, 2)
		c.load(9, uint64(size))
		c.mul(0, 21, 9)
		c.bl("alloc")
		c.str(0, 20, 0)
		if c.prog.Owns(t.Elem) {
			loop, end := c.unique("clone"), c.unique("cloned")
			c.mov(20, 0)
			c.ldr(22, 19, 0)
			c.label(loop)
			c.cbz(21, end)
			c.mov(0, 22)
			c.mov(1, 20)
			c.bl(c.helper("clone", t.Elem))
			c.advance(20, size)
			c.advance(22, size)
			c.subi(21, 21, 1)
			c.b(loop)
			c.label(end)
		} else {
			c.ldr(1, 19, 0)
			c.load(9, uint64(size))
			c.mul(2, 21, 9)
			c.bl("copy")
		}
	} else {
		c.mov(0, 20)
		c.mov(1, 19)
		c.load(2, uint64(8*c.words(t)))
		c.bl("copy")
		c.eachVariant(t, func(v int, f core.Param, at int) {
			if c.prog.Owns(f.Type) {
				c.mov(0, 19)
				c.advance(0, 8*at)
				c.mov(1, 20)
				c.advance(1, 8*at)
				c.bl(c.helper("clone", f.Type))
			}
		})
	}
	c.leave(19, 20, 21, 22)
}

// advance adds a constant to a register.
func (c *compiler) advance(r reg, n int) {
	if n <= 4095 {
		if n != 0 {
			c.addi(r, r, n)
		}
		return
	}
	c.load(9, uint64(n))
	c.add(r, r, 9)
}

func (c *compiler) data(s string) string {
	name, ok := c.texts[s]
	if !ok {
		name = fmt.Sprintf("text %d", len(c.texts))
		c.texts[s] = name
		c.queue = append(c.queue, func() {
			c.label(name)
			c.bytes(s)
		})
	}
	return name
}
