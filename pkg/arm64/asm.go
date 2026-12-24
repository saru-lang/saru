// Package arm64 turns optimised programs into machine code.
package arm64

import (
	"encoding/binary"
	"fmt"
	"math/bits"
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
	gt cond = 12
	lo cond = 3
	ls cond = 9
	lt cond = 11
	le cond = 13
	mi cond = 4
	vs cond = 6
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
	linux  bool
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
func (a *asm) subs(d, n, m reg)           { a.rrr(0xEB000000, d, n, m) }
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

// syscall calls the system. A failure sets the carry flag and leaves its
// number in x0.
func (a *asm) syscall(n int) {
	if !a.linux {
		a.load(16, uint64(numbers[n][0]))
		a.emit(0xD4001001)
		return
	}
	a.mov(17, 8)
	a.load(8, uint64(numbers[n][1]))
	a.emit(0xD4000001)
	a.mov(8, 17)
	a.cmni(0, 4095)
	a.rrr(0xDA800400|uint32(lo)<<12, 0, 0, 0) // csneg x0, x0, x0, lo
}

// What the system is asked for.
const (
	sysExit = iota
	sysRead
	sysWrite
	sysOpen
	sysClose
	sysMmap
	sysMunmap
	sysFstat
	sysEntropy
	sysTruncate
	sysSync
	sysTime
	sysSocket
	sysBind
	sysListen
	sysAccept
	sysSetOpt
	sysFcntl
	sysQueue
	sysWatch
	sysWait
	sysSignal
	sysFlush
	sysAffinity
	sysClone
	sysLeave
	sysFutex
	sysTimer
	sysReadAt
	sysEntries
	sysPermit
	sysRename
	sysRemove
	sysRemoveDirectory
	sysMakeDirectory
	sysConnect
	sysSleep
	sysSleepOn
	sysWakeUp
	sysYield
	sysAltStack
	sysPoll
	sysGetOpt
	sysBell
)

// numbers gives the number of each call on macOS and on Linux.
var numbers = [][2]int{
	sysExit: {1, 94}, sysRead: {3, 63}, sysWrite: {4, 64}, sysOpen: {5, 56}, sysClose: {6, 57}, sysMmap: {197, 222}, sysMunmap: {73, 215},
	sysFstat: {339, 80}, sysEntropy: {500, 278}, sysTruncate: {201, 46}, sysSync: {92, 82}, sysTime: {116, 113}, sysSocket: {97, 198},
	sysBind: {104, 200}, sysListen: {106, 201}, sysAccept: {30, 242}, sysSetOpt: {105, 208}, sysFcntl: {92, 25},
	sysQueue: {362, 20}, sysWatch: {363, 21}, sysWait: {363, 22}, sysSignal: {0, 134}, sysFlush: {0, 81},
	sysAffinity: {0, 123}, sysClone: {0, 220}, sysLeave: {0, 93}, sysFutex: {0, 98}, sysTimer: {83, 103},
	sysReadAt: {153, 67}, sysEntries: {344, 61}, sysPermit: {124, 52}, sysRename: {128, 38}, sysRemove: {10, 35}, sysRemoveDirectory: {137, 35},
	sysMakeDirectory: {136, 34}, sysConnect: {98, 203}, sysSleep: {93, 101},
	sysSleepOn: {515, 0}, sysWakeUp: {516, 0}, sysYield: {-59, 124}, sysAltStack: {53, 132}, sysPoll: {230, 73},
	sysGetOpt: {118, 209}, sysBell: {0, 19},
}

// load puts a constant in a register, in as few instructions as it can.
func (a *asm) load(d reg, v uint64) {
	if n, ok := bitmask(v); ok && v>>16 != 0 {
		a.emit(0xB2000000 | n<<10 | 31<<5 | uint32(d))
		return
	}
	zeros, ones := 0, 0
	for i := 0; i < 64; i += 16 {
		switch v >> i & 0xFFFF {
		case 0:
			zeros++
		case 0xFFFF:
			ones++
		}
	}
	skip, first := uint64(0), uint32(0xD2800000)
	if ones > zeros {
		skip, first = 0xFFFF, 0x92800000
	}
	done := false
	for i := uint32(0); i < 4; i++ {
		part := v >> (16 * i) & 0xFFFF
		switch {
		case part == skip:
		case !done:
			a.emit(first | i<<21 | uint32(part^skip)<<5 | uint32(d))
			done = true
		default:
			a.emit(0xF2800000 | i<<21 | uint32(part)<<5 | uint32(d))
		}
	}
	if !done {
		a.emit(first | uint32(d))
	}
}

// bitmask encodes a constant for the logical instructions, which take a run of
// ones that is rotated and repeated.
func bitmask(v uint64) (uint32, bool) {
	if v == 0 || v == ^uint64(0) {
		return 0, false
	}
	size := 64
	for size > 2 {
		half := size / 2
		mask := uint64(1)<<half - 1
		if v&mask != v>>half&mask {
			break
		}
		size = half
	}
	mask := ^uint64(0) >> (64 - size)
	v &= mask
	turn := func(x uint64, n int) uint64 { return (x>>n | x<<(size-n)) & mask }
	for r := 0; r < size; r++ {
		x := turn(v, r)
		n := bits.OnesCount64(x)
		if x != uint64(1)<<n-1 {
			continue
		}
		imms := uint32(^(2*size-1)&0x3F | n - 1)
		if size == 64 {
			return 1<<12 | uint32((size-r)%size)<<6 | uint32(n-1), true
		}
		return uint32((size-r)%size)<<6 | imms, true
	}
	return 0, false
}

func (a *asm) andi(d, n reg, mask uint32) { a.emit(0x92000000 | mask<<10 | uint32(n)<<5 | uint32(d)) }
func (a *asm) and(d, n, m reg)            { a.rrr(0x8A000000, d, n, m) }
func (a *asm) orr(d, n, m reg)            { a.rrr(0xAA000000, d, n, m) }
func (a *asm) eor(d, n, m reg)            { a.rrr(0xCA000000, d, n, m) }
func (a *asm) lsl(d, n, m reg)            { a.rrr(0x9AC02000, d, n, m) }
func (a *asm) lsr(d, n, m reg)            { a.rrr(0x9AC02400, d, n, m) }
func (a *asm) lsli(d, n reg, by int) {
	a.emit(0xD3400000 | uint32((64-by)%64)<<16 | uint32(63-by)<<10 | uint32(n)<<5 | uint32(d))
}
func (a *asm) lsri(d, n reg, by int) {
	a.emit(0xD340FC00 | uint32(by)<<16 | uint32(n)<<5 | uint32(d))
}
func (a *asm) umulh(d, n, m reg)            { a.rrr(0x9BC07C00, d, n, m) }
func (a *asm) madd(d, n, m, s reg)          { a.rrr(0x9B000000|uint32(s)<<10, d, n, m) }
func (a *asm) addShift(d, n, m reg, by int) { a.rrr(0x8B000000|uint32(by)<<10, d, n, m) }
func (a *asm) addShiftRight(d, n, m reg, by int) {
	a.rrr(0x8B400000|uint32(by)<<10, d, n, m)
}
func (a *asm) csel(d, n, m reg, c cond) { a.rrr(0x9A800000|uint32(c)<<12, d, n, m) }
func (a *asm) clz(d, n reg)             { a.emit(0xDAC01000 | uint32(n)<<5 | uint32(d)) }
func (a *asm) cmni(n reg, imm int)      { a.imm12(0xB1000000, zr, n, imm) }

// near loads and stores size bytes at a small distance from n.
func (a *asm) near(op uint32, t, n reg, off int) {
	a.emit(op | uint32(off&0x1FF)<<12 | uint32(n)<<5 | uint32(t))
}

const (
	loadX  = 0xF8400000
	storeX = 0xF8000000
	loadW  = 0xB8400000
	storeW = 0xB8000000
	loadB  = 0x38400000
	storeB = 0x38000000
	loadQ  = 0x3CC00000
	storeQ = 0x3C800000
)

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
