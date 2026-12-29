// Package arm64 writes the machine code for ARM64: its instructions, how each
// operation of a program becomes some of them, and its vectors.
package arm64

import (
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/elf"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/macho"
	"github.com/saru-lang/saru/pkg/native"
)

type compiler struct {
	*native.Compiler
	*asm
	// pinned lists the constants that vector registers hold all the time.
	pinned []string
	// last is the most recent sum or difference, whose instruction ends at ends.
	last *ir.Value
	// flags is the sum or difference whose carry the flags still tell.
	flags *ir.Value
	ends  int
	// tested is the condition of a choice whose comparison the flags still
	// hold, as asked by told.
	tested *ir.Value
	told   cond
}

// Label begins code that other places may jump to, with flags of their own.
func (c *compiler) Label(name string) {
	c.tested = nil
	c.asm.Label(name)
}

// Bl and Blr run code that compares for itself.
func (c *compiler) Bl(name string) {
	c.tested = nil
	c.asm.Bl(name)
}

func (c *compiler) Blr(r reg) {
	c.tested = nil
	c.asm.Blr(r)
}

// v13 to v15 hold floats that have no register while they are used, and those
// from firstPin on may be taken by constants.
const firstPin = 16

// Traits describe the processor.
var Traits = native.Traits{
	Limits:  ir.Limits{Reach: 16, Bytes: 11, Words: 16, General: 14},
	Quick:   []reg{8, 9, 10, 11, 12, 13, 14, 7, 6, 5, 4, 3, 2, 1, 0},
	Free:    16,
	Kept:    []reg{19, 20, 21, 22, 23, 24, 25, 26, 27, 29},
	Zero:    true,
	Negates: true,
	Past:    6,
	Origin:  elf.Address(elf.ARM64),
}

// Program compiles a program for an ARM64 processor.
func Program(prog *core.Program, entry *core.Fn, o native.Options) (*native.Image, error) {
	return native.Program(prog, entry, o, &Traits, func(n *native.Compiler, funcs []*ir.Func) native.Processor {
		c := &compiler{Compiler: n, asm: &asm{labels: map[string]int{}, linux: n.Linux}}
		c.before = c.settleInside
		c.pins(funcs)
		return c
	})
}

func (c *compiler) Finish() ([]byte, func(int) int, error) {
	c.island(true)
	if len(c.Needs) > 0 {
		c.labels["imports"] = macho.Data(4*len(c.code)) / 4
	}
	if !c.linux {
		c.StaticsFrom(macho.Data(4*len(c.code))+macho.Addresses(c.Needs), func(label string, at int) { c.labels[label] = at / 4 })
	}
	return c.finish()
}

// Floats lists the registers for floats that no constant has.
func (c *compiler) Floats() (out []reg) {
	for r := range reg(32) {
		if r < 13 || int(r) >= firstPin+len(c.pinned) {
			out = append(out, vector+r)
		}
	}
	return out
}

func (c *compiler) Constant(v *ir.Value, at int) bool {
	if v.Args[at].Op != ir.Const {
		return false
	}
	n := v.Args[at].Imm
	small := n > -4096 && n < 4096
	switch v.Op {
	case ir.AddWith, ir.SubWith:
		return at == 1 && n == 0
	case ir.Add, ir.Eq, ir.Ne, ir.Lt, ir.Le, ir.Ult, ir.Ule:
		return at == 1 && (small || v.Op == ir.Add && n > 0 && n&4095 == 0 && n>>12 < 4096) ||
			at == 0 && n == 0
	case ir.Shl, ir.Shr, ir.Asr:
		return at == 1
	case ir.And, ir.Or, ir.Xor:
		_, ok := bitmask(uint64(n))
		return at == 1 && ok
	case ir.Store:
		return at == 0 && n == 0
	case ir.Select:
		return at > 0 && n == 0
	case ir.Sub, ir.Neg:
		return n == 0
	}
	return false
}

func (c *compiler) Harm(v *ir.Value) native.Regs {
	switch v.Op {
	case ir.Alloc, ir.Free:
		return native.First(4)
	case ir.Copy:
		if native.Small(v) {
			return 0
		}
		return native.First(4) | native.AllVectors
	case ir.Same, ir.Grow:
		if v.Op == ir.Same && native.Small(v) {
			return native.Set(vector + 12)
		}
		return native.First(5) | native.AllVectors
	case ir.Digest:
		return native.First(6) | native.AllVectors
	case ir.Scan, ir.Map, ir.Fill, ir.Fold, ir.Weave, ir.Decimal, ir.Mask:
		return native.First(len(v.Args)+2) | native.AllVectors
	case ir.Machine:
		if atomic(v) {
			return native.First(6)
		}
	}
	return 0
}

// Room is none: vectors need no stack.
func (c *compiler) Room(*ir.Value) int { return 0 }

// Beside is nothing, as an instruction names its result and operands apart.
func (c *compiler) Beside(*ir.Value) []*ir.Value { return nil }
