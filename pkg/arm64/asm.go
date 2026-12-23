// Package arm64 turns core functions into machine code. It favours speed of
// compilation over speed of the result: every variable lives in the frame.
package arm64

import (
	"encoding/binary"
	"fmt"
)

type reg uint32

const (
	fp reg = 29
	lr reg = 30
	sp reg = 31
	zr reg = 31
)

type cond uint32

const (
	eq cond = 0
	ne cond = 1
	hs cond = 2
	hi cond = 8
	ge cond = 10
	lo cond = 3
	ls cond = 9
	lt cond = 11
	le cond = 13
)

type fixup struct {
	at    int
	label string
	form  byte
}

type asm struct {
	code   []uint32
	labels map[string]int
	fixups []fixup
	count  int
}

func (a *asm) emit(w uint32)     { a.code = append(a.code, w) }
func (a *asm) label(name string) { a.labels[name] = len(a.code) }
func (a *asm) unique(s string) string {
	a.count++
	return fmt.Sprintf(".%s%d", s, a.count)
}

func (a *asm) jump(form byte, word uint32, label string) {
	a.fixups = append(a.fixups, fixup{len(a.code), label, form})
	a.emit(word)
}

func (a *asm) b(l string)             { a.jump('b', 0x14000000, l) }
func (a *asm) bl(l string)            { a.jump('b', 0x94000000, l) }
func (a *asm) bcond(c cond, l string) { a.jump('c', 0x54000000|uint32(c), l) }
func (a *asm) cbz(r reg, l string)    { a.jump('c', 0xB4000000|uint32(r), l) }
func (a *asm) cbnz(r reg, l string)   { a.jump('c', 0xB5000000|uint32(r), l) }

func (a *asm) rrr(op uint32, d, n, m reg) { a.emit(op | uint32(m)<<16 | uint32(n)<<5 | uint32(d)) }
func (a *asm) add(d, n, m reg)            { a.rrr(0x8B000000, d, n, m) }
func (a *asm) sub(d, n, m reg)            { a.rrr(0xCB000000, d, n, m) }
func (a *asm) mul(d, n, m reg)            { a.rrr(0x9B007C00, d, n, m) }
func (a *asm) sdiv(d, n, m reg)           { a.rrr(0x9AC00C00, d, n, m) }
func (a *asm) udiv(d, n, m reg)           { a.rrr(0x9AC00800, d, n, m) }
func (a *asm) msub(d, n, m, s reg)        { a.rrr(0x9B008000|uint32(s)<<10, d, n, m) }
func (a *asm) mov(d, m reg)               { a.rrr(0xAA0003E0, d, 0, m) }
func (a *asm) cmp(n, m reg)               { a.rrr(0xEB000000, zr, n, m) }
func (a *asm) cset(d reg, c cond)         { a.emit(0x9A9F07E0 | (uint32(c)^1)<<12 | uint32(d)) }
func (a *asm) addSP(d, n, m reg)          { a.rrr(0x8B206000, d, n, m) }
func (a *asm) subSP(d, n, m reg)          { a.rrr(0xCB206000, d, n, m) }

func (a *asm) imm12(op uint32, d, n reg, imm int) {
	if imm < 0 || imm > 4095 {
		panic("immediate out of range")
	}
	a.emit(op | uint32(imm)<<10 | uint32(n)<<5 | uint32(d))
}
func (a *asm) addi(d, n reg, imm int) { a.imm12(0x91000000, d, n, imm) }
func (a *asm) subi(d, n reg, imm int) { a.imm12(0xD1000000, d, n, imm) }
func (a *asm) cmpi(n reg, imm int)    { a.imm12(0xF1000000, zr, n, imm) }

func (a *asm) ldr(t, n reg, slot int) { a.imm12(0xF9400000, t, n, slot) }
func (a *asm) str(t, n reg, slot int) { a.imm12(0xF9000000, t, n, slot) }
func (a *asm) ldrb(t, n reg, off int) { a.imm12(0x39400000, t, n, off) }
func (a *asm) strb(t, n reg, off int) { a.imm12(0x39000000, t, n, off) }
func (a *asm) ldrIndex(t, n, m reg)   { a.rrr(0xF8607800, t, n, m) }
func (a *asm) strIndex(t, n, m reg)   { a.rrr(0xF8207800, t, n, m) }
func (a *asm) push(r reg)             { a.emit(0xF81F0FE0 | uint32(r)) }
func (a *asm) pop(r reg)              { a.emit(0xF84107E0 | uint32(r)) }
func (a *asm) ret()                   { a.emit(0xD65F03C0) }
func (a *asm) syscall(n int) {
	a.load(16, uint64(n))
	a.emit(0xD4001001)
}

func (a *asm) load(d reg, v uint64) {
	a.emit(0xD2800000 | uint32(v&0xFFFF)<<5 | uint32(d))
	for i := uint32(1); i < 4; i++ {
		if part := uint32(v >> (16 * i) & 0xFFFF); part != 0 {
			a.emit(0xF2800000 | i<<21 | part<<5 | uint32(d))
		}
	}
}

// bytes places data between functions, aligned to an instruction.
func (a *asm) bytes(s string) {
	for len(s)%4 != 0 {
		s += "\x00"
	}
	for i := 0; i < len(s); i += 4 {
		a.emit(uint32(s[i]) | uint32(s[i+1])<<8 | uint32(s[i+2])<<16 | uint32(s[i+3])<<24)
	}
}

// adr loads the address of a label, which must be within a megabyte.
func (a *asm) adr(d reg, l string) { a.jump('a', 0x10000000|uint32(d), l) }

func (a *asm) ldrbIndex(t, n, m reg) { a.rrr(0x38606800, t, n, m) }
func (a *asm) strbIndex(t, n, m reg) { a.rrr(0x38206800, t, n, m) }

func (a *asm) finish() ([]byte, error) {
	for _, f := range a.fixups {
		to, ok := a.labels[f.label]
		if !ok {
			return nil, fmt.Errorf("undefined label %s", f.label)
		}
		off := to - f.at
		limit, shift := 1<<25, 0
		if f.form == 'c' {
			limit, shift = 1<<18, 5
		}
		if f.form == 'a' {
			if off < -1<<18 || off >= 1<<18 {
				return nil, fmt.Errorf("data %s is too far", f.label)
			}
			a.code[f.at] |= uint32(off) & (1<<19 - 1) << 5
			continue
		}
		if off < -limit || off >= limit {
			return nil, fmt.Errorf("jump to %s is too far", f.label)
		}
		a.code[f.at] |= uint32(off) & uint32(2*limit-1) << shift
	}
	out := make([]byte, 0, 4*len(a.code))
	for _, w := range a.code {
		out = binary.LittleEndian.AppendUint32(out, w)
	}
	return out, nil
}
