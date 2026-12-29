// Package x86 writes the machine code for x86-64: its instructions, how each
// operation of a program becomes some of them, and its vectors. The processor
// needs AVX2, FMA and BMI, which is what x86-64-v3 stands for.
package x86

import (
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/elf"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

type compiler struct {
	*native.Compiler
	*asm
	// last is the most recent value whose instruction, which ends at ends, left its
	// carry or its borrow.
	last *ir.Value
	ends int
	// flags is the sum or difference whose carry the flags still tell.
	flags *ir.Value
}

// Traits describe the processor.
var Traits = native.Traits{
	Limits: ir.Limits{Reach: 32, Bytes: 11, Words: 13, General: 7, Loose: true},
	Quick:  []reg{5, 4, 3, 6, 1, 2, 0},
	Free:   7,
	Kept:   []reg{19, 20, 21, 22, 23},
	Pushes: 8,
	Extra:  spares,
	Past:   23,
	Origin: elf.Address(elf.X86),

	Restores: true,
}

// Program compiles a program for an x86-64 processor.
func Program(prog *core.Program, entry *core.Fn, o native.Options) (*native.Image, error) {
	return native.Program(prog, entry, o, &Traits, func(n *native.Compiler, _ []*ir.Func) native.Processor {
		return &compiler{Compiler: n, asm: &asm{words: n.ExtraAt, labels: map[string]place{}}}
	})
}

// Floats lists the registers for floats. The last three hold floats that have
// no register while they are used.
func (c *compiler) Floats() (out []reg) {
	for r := range reg(13) {
		out = append(out, vector+r)
	}
	return out
}

func (c *compiler) Constant(v *ir.Value, at int) bool {
	if v.Args[at].Op != ir.Const {
		return false
	}
	n := v.Args[at].Imm
	fits := n == int64(int32(n))
	switch v.Op {
	case ir.Add, ir.Sub, ir.Mul, ir.Or, ir.Xor, ir.AddWith, ir.SubWith:
		return at == 1 && fits
	case ir.Eq, ir.Ne, ir.Lt, ir.Le, ir.Ult, ir.Ule:
		return fits && (at == 1 || v.Args[1].Op != ir.Const)
	case ir.And:
		return at == 1 && (fits || n == int64(uint32(n)))
	case ir.Shl, ir.Shr, ir.Asr:
		return at == 1
	case ir.Store:
		return at == 0 && fits
	case ir.FAdd, ir.FSub, ir.FMul, ir.FDiv, ir.FLt, ir.FLe, ir.FMA:
		return true // which are read from the program
	}
	return false
}

func (c *compiler) Harm(v *ir.Value) native.Regs {
	switch v.Op {
	case ir.Div, ir.Mod, ir.Udiv, ir.Umod:
		return native.Set(2, 6)
	case ir.High:
		return native.Set(2)
	case ir.Alloc, ir.Free:
		return native.First(4)
	case ir.Copy, ir.Same:
		if native.Small(v) {
			return 0
		}
		return native.First(5) | native.AllVectors
	case ir.Grow:
		return native.First(5) | native.AllVectors
	case ir.Digest:
		return native.First(6) | native.AllVectors
	case ir.Scan, ir.Map, ir.Fill, ir.Fold, ir.Weave, ir.Decimal, ir.Mask:
		return native.First(7) | native.AllVectors
	case ir.Machine:
		if atomic(v) {
			return native.First(3) | native.Set(6)
		}
	}
	return 0
}

// Room counts what a call puts on the stack, also one that the runtime makes of
// itself, and what the code for vectors writes below the stack.
func (c *compiler) Room(v *ir.Value) int {
	switch v.Op {
	case ir.Call, ir.Alloc, ir.Free, ir.Digest:
		return 16
	case ir.Copy, ir.Same:
		if !native.Small(v) {
			return 16
		}
	case ir.Grow:
		return 32
	case ir.Scan, ir.Map, ir.Fold, ir.Weave, ir.Mask:
		return below
	}
	return 0
}

// Beside gives the operand that an instruction puts its result in the place of,
// and the other one if they can be exchanged.
func (c *compiler) Beside(v *ir.Value) []*ir.Value {
	switch v.Op {
	case ir.Add, ir.Mul, ir.And, ir.Or, ir.Xor, ir.MulAdd, ir.AddWith:
		return v.Args[:2]
	case ir.Sub, ir.Shl, ir.Shr, ir.Asr, ir.Neg, ir.Rev, ir.Flip, ir.Plain, ir.AddUlt, ir.SubWith:
		return v.Args[:1]
	case ir.Select:
		return v.Args[1:]
	case ir.FMA:
		return []*ir.Value{v.Args[2], v.Args[0], v.Args[1]}
	}
	return nil
}
