package arm64

import (
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/ir"
)

// parts holds the code of the functions of std/internal/machine that are more
// than an instruction.
var parts = map[string]func(c *compiler){}

// asked writes what the program needs to call the system, and those functions.
func (c *compiler) asked() {
	used := map[string]bool{}
	for _, f := range c.funcs {
		for _, b := range f.Blocks {
			for _, v := range b.Values {
				if v.Op == ir.Call && (strings.HasPrefix(v.Sym, ir.SystemCall) || strings.HasPrefix(v.Sym, ir.LibraryCall) || parts[v.Sym[1:]] != nil) {
					used[v.Sym] = true
				}
			}
		}
	}
	for _, name := range slices.Sorted(maps.Keys(used)) {
		c.label(name[1:])
		if symbol, ok := strings.CutPrefix(name, ir.LibraryCall); ok {
			c.ask(symbol)
		} else if number, ok := strings.CutPrefix(name, ir.SystemCall); ok {
			n, _ := strconv.Atoi(number)
			c.invoke(n)
		} else {
			parts[name[1:]](c)
		}
		c.ret()
	}
}

// ask calls a function of the system's library, whose arguments are in place.
// Its result is an int of C, and -1 stands for the error that it left behind.
func (c *compiler) ask(symbol string) {
	end := c.unique("end")
	c.subi(sp, sp, 16)
	c.str(lr, sp, 0)
	c.library("_" + symbol)
	c.emit(0x93407C00) // sxtw x0, w0
	c.cmni(0, 1)
	c.bcond(ne, end)
	c.library("___error")
	c.emit(0xB9800000) // ldrsw x0, [x0]
	c.sub(0, zr, 0)
	c.label(end)
	c.pin(func(reg) bool { return true })
	c.ldr(lr, sp, 0)
	c.addi(sp, sp, 16)
}
