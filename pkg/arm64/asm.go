package arm64

import (
	"encoding/binary"
	"fmt"
	"math/bits"

	"github.com/saru-lang/saru/pkg/elf"
	"github.com/saru-lang/saru/pkg/native"
)

type (
	reg  = native.Reg
	cond = native.Cond
)

const (
	lr     = native.Link
	sp     = native.SP
	zr     = native.Zero
	vector = native.Vector

	eq = native.Eq
	ne = native.Ne
	hs = native.Hs
	lo = native.Lo
	mi = native.Mi
	vs = native.Vs
	hi = native.Hi
	ls = native.Ls
	ge = native.Ge
	lt = native.Lt
	gt = native.Gt
	le = native.Le
)

// field is the number of a register within an instruction, where the stack and
// 0 share one, and floats begin at 0 again.
func field(r reg) uint32 { return uint32(r) & 31 }

type fixup struct {
	at    int
	label string
	form  byte
}

type asm struct {
	code   []uint32
	labels map[string]int
	fixups []fixup
	linux  bool

	labeled int // where the last label stands
	settled int // how many of the fixups need no island
	islands int
	before  func() // called before an instruction, to put islands in the way
	quiet   int    // stops that while data or an island is written
}

func (a *asm) emit(w uint32) {
	if a.before != nil && a.quiet == 0 {
		a.before()
	}
	a.code = append(a.code, w)
}
func (a *asm) Label(name string) {
	a.labels[name] = len(a.code)
	a.labeled = len(a.code)
}

func (a *asm) jump(form byte, word uint32, label string) {
	a.emit(word)
	a.fixups = append(a.fixups, fixup{len(a.code) - 1, label, form})
}

func (a *asm) B(l string)             { a.jump('b', 0x14000000, l) }
func (a *asm) Bl(l string)            { a.jump('b', 0x94000000, l) }
func (a *asm) Bcond(c cond, l string) { a.jump('c', 0x54000000|uint32(c), l) }
func (a *asm) Cbz(r reg, l string)    { a.jump('c', 0xB4000000|field(r), l) }
func (a *asm) Cbnz(r reg, l string)   { a.jump('c', 0xB5000000|field(r), l) }

func (a *asm) rrr(op uint32, d, n, m reg) { a.emit(op | field(m)<<16 | field(n)<<5 | field(d)) }
func (a *asm) Add(d, n, m reg)            { a.rrr(0x8B000000, d, n, m) }
func (a *asm) Sub(d, n, m reg)            { a.rrr(0xCB000000, d, n, m) }
func (a *asm) Mul(d, n, m reg)            { a.rrr(0x9B007C00, d, n, m) }
func (a *asm) sdiv(d, n, m reg)           { a.rrr(0x9AC00C00, d, n, m) }
func (a *asm) Udiv(d, n, m reg)           { a.rrr(0x9AC00800, d, n, m) }
func (a *asm) Msub(d, n, m, s reg)        { a.rrr(0x9B008000|field(s)<<10, d, n, m) }
func (a *asm) Mov(d, m reg) {
	switch {
	case !d.Float() && !m.Float():
		a.rrr(0xAA0003E0, d, 0, m)
	case !d.Float():
		a.fmovX(d, m)
	case !m.Float():
		a.one(0x9E670000, d, m) // fmov d, x
	default:
		a.one(0x1E604000, d, m) // fmov d, d
	}
}
func (a *asm) Cmp(n, m reg)       { a.rrr(0xEB000000, zr, n, m) }
func (a *asm) subs(d, n, m reg)   { a.rrr(0xEB000000, d, n, m) }
func (a *asm) cset(d reg, c cond) { a.emit(0x9A9F07E0 | (uint32(c)^1)<<12 | field(d)) }
func (a *asm) addSP(d, n, m reg)  { a.rrr(0x8B206000, d, n, m) }
func (a *asm) SubSP(d, n, m reg)  { a.rrr(0xCB206000, d, n, m) }

func (a *asm) imm12(op uint32, d, n reg, imm int) {
	if imm < 0 || imm > 4095 {
		panic("immediate out of range")
	}
	w := op | uint32(imm)<<10 | field(n)<<5 | field(d)
	if !a.paired(w) {
		a.emit(w)
	}
}

// pairs gives for an instruction that loads or stores a register at a distance from
// another one the instruction that does so with two registers.
var pairs = map[uint32]uint32{
	0xF9400000: 0xA9400000, 0xF9000000: 0xA9000000, 0xB9400000: 0x29400000, 0xB9000000: 0x29000000,
	0xFD400000: 0x6D400000, 0xFD000000: 0x6D000000, 0x3DC00000: 0xAD400000, 0x3D800000: 0xAD000000,
}

// paired makes one instruction of w and the one just written, if they load or store two
// neighbors and nothing jumps between them.
func (a *asm) paired(w uint32) bool {
	const kind, distance = 0xFFC00000, 0xFFF
	last := len(a.code) - 1
	pair := pairs[w&kind]
	if pair == 0 || last < 0 || a.labeled > last {
		return false
	}
	low, high := a.code[last], w
	base, first, isLoad := w>>5&31, low&31, w>>22&1 == 1
	if low&kind != w&kind || low>>5&31 != base {
		return false
	}
	if low>>10&distance > high>>10&distance {
		low, high = high, low
	}
	at := low >> 10 & distance
	if high>>10&distance != at+1 || at > 63 {
		return false
	}
	// The second load would find another address, or one would lose what it loaded.
	if isFloat := w>>26&1 == 1; isLoad && (low&31 == high&31 || !isFloat && first == base) {
		return false
	}
	a.code[last] = pair | at<<15 | high&31<<10 | base<<5 | low&31
	return true
}
func (a *asm) Addi(d, n reg, imm int) { a.imm12(0x91000000, d, a.near4K(d, n, &imm), imm) }
func (a *asm) Subi(d, n reg, imm int) { a.imm12(0xD1000000, d, n, imm) }
func (a *asm) Cmpi(n reg, imm int)    { a.imm12(0xF1000000, zr, n, imm) }

// Ldr and Str take registers of either kind. A slot of a very large frame takes one more
// instruction, for which Ldr has the register itself, and otherwise x15 is free wherever
// a value goes to a slot or comes from one.
func (a *asm) Ldr(t, n reg, slot int) {
	by := t
	if t.Float() {
		by = 15
	}
	a.slot(0xF9400000, t, n, by, slot)
}
func (a *asm) Str(t, n reg, slot int) { a.slot(0xF9000000, t, n, 15, slot) }

func (a *asm) slot(op uint32, t, n, by reg, slot int) {
	if bytes := 8 * slot; slot > 4095 {
		if t == by && op == 0xF9000000 {
			panic("a register is overwritten before it is stored")
		}
		n = a.near4K(by, n, &bytes)
		slot = bytes / 8
	}
	a.imm12(either(op, t), t, n, slot)
}

// near4K gives a register that is less than 4096 bytes ahead of n + bytes, which is n if that
// is so near, and leaves in bytes how many are left.
func (a *asm) near4K(by, n reg, bytes *int) reg {
	if *bytes < 4096 {
		return n
	}
	if *bytes >= 1<<24 {
		panic("a place is too far away")
	}
	a.emit(0x91400000 | uint32(*bytes>>12)<<10 | field(n)<<5 | field(by))
	*bytes &= 4095
	return by
}

func either(op uint32, r reg) uint32 {
	if r.Float() {
		op |= 1 << 26
	}
	return op
}

func (a *asm) Ldrb(t, n reg, off int) { a.imm12(0x39400000, t, n, off) }
func (a *asm) Strb(t, n reg, off int) { a.imm12(0x39000000, t, n, off) }
func (a *asm) LdrIndex(t, n, m reg)   { a.rrr(0xF8607800, t, n, m) }
func (a *asm) StrIndex(t, n, m reg)   { a.rrr(0xF8207800, t, n, m) }
func (a *asm) Ret()                   { a.emit(0xD65F03C0) }

func (a *asm) Invoke(number int) {
	if a.linux {
		a.Load(8, uint64(number))
		a.emit(0xD4000001)
		return
	}
	a.Load(16, uint64(number))
	a.emit(0xD4001001)
	a.rrr(0xDA800400|uint32(lo)<<12, 0, 0, 0) // csneg x0, x0, x0, lo
}

func (a *asm) Syscall(n int) {
	if !a.linux {
		a.Load(16, uint64(numbers[n][0]))
		a.emit(0xD4001001)
		return
	}
	a.Mov(17, 8)
	a.Load(8, uint64(numbers[n][1]))
	a.emit(0xD4000001)
	a.Mov(8, 17)
	a.Cmni(0, 4095)
	a.rrr(0xDA800400|uint32(lo)<<12, 0, 0, 0) // csneg x0, x0, x0, lo
}

// numbers gives the number of each call on macOS and on Linux.
var numbers = [][2]int{
	native.SysExit: {1, 94}, native.SysRead: {3, 63}, native.SysWrite: {4, 64}, native.SysOpen: {5, 56}, native.SysMmap: {197, 222}, native.SysMunmap: {73, 215},
	native.SysFstat: {339, 80}, native.SysEntropy: {500, 278}, native.SysSignal: {0, 134}, native.SysAffinity: {0, 123},
	native.SysClone: {0, 220}, native.SysLeave: {0, 93}, native.SysTimer: {83, 103}, native.SysAltStack: {53, 132},
	native.SysDup: {0, 24}, native.SysDirectory: {0, 49}, native.SysClosing: {0, 436}, native.SysProgram: {0, 221},
	native.SysThread: {-27, 178}, native.SysTell: {328, 130},
}

// Load puts a constant in a register, in as few instructions as it can.
func (a *asm) Load(d reg, v uint64) {
	if n, ok := bitmask(v); ok && v>>16 != 0 {
		a.emit(0xB2000000 | n<<10 | 31<<5 | field(d))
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
			a.emit(first | i<<21 | uint32(part^skip)<<5 | field(d))
			done = true
		default:
			a.emit(0xF2800000 | i<<21 | uint32(part)<<5 | field(d))
		}
	}
	if !done {
		a.emit(first | field(d))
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

func (a *asm) Andi(d, n reg, imm uint64) {
	a.emit(0x92000000 | must(bitmask(imm))<<10 | field(n)<<5 | field(d))
}
func (a *asm) And(d, n, m reg) { a.rrr(0x8A000000, d, n, m) }
func (a *asm) Orr(d, n, m reg) { a.rrr(0xAA000000, d, n, m) }
func (a *asm) Eor(d, n, m reg) { a.rrr(0xCA000000, d, n, m) }
func (a *asm) Lsl(d, n, m reg) { a.rrr(0x9AC02000, d, n, m) }
func (a *asm) Lsr(d, n, m reg) { a.rrr(0x9AC02400, d, n, m) }
func (a *asm) Lsli(d, n reg, by int) {
	a.emit(0xD3400000 | uint32((64-by)%64)<<16 | uint32(63-by)<<10 | field(n)<<5 | field(d))
}
func (a *asm) Lsri(d, n reg, by int) {
	a.emit(0xD340FC00 | uint32(by)<<16 | field(n)<<5 | field(d))
}
func (a *asm) asr(d, n, m reg) { a.rrr(0x9AC02800, d, n, m) }
func (a *asm) asri(d, n reg, by int) {
	a.emit(0x9340FC00 | uint32(by)<<16 | field(n)<<5 | field(d))
}
func (a *asm) umulh(d, n, m reg)            { a.rrr(0x9BC07C00, d, n, m) }
func (a *asm) Madd(d, n, m, s reg)          { a.rrr(0x9B000000|field(s)<<10, d, n, m) }
func (a *asm) AddShift(d, n, m reg, by int) { a.rrr(0x8B000000|uint32(by)<<10, d, n, m) }
func (a *asm) addShiftRight(d, n, m reg, by int) {
	a.rrr(0x8B400000|uint32(by)<<10, d, n, m)
}
func (a *asm) Csel(d, n, m reg, c cond) { a.rrr(0x9A800000|uint32(c)<<12, d, n, m) }
func (a *asm) Clz(d, n reg)             { a.emit(0xDAC01000 | field(n)<<5 | field(d)) }
func (a *asm) Cmni(n reg, imm int)      { a.imm12(0xB1000000, zr, n, imm) }

// near loads and stores size bytes at a small distance from n.
func (a *asm) near(op uint32, t, n reg, off int) {
	a.emit(op | uint32(off&0x1FF)<<12 | field(n)<<5 | field(t))
}

func (a *asm) LdrNear(t, n reg, off int) { a.near(loadX, t, n, off) }
func (a *asm) StrNear(t, n reg, off int) { a.near(storeX, t, n, off) }

const (
	loadX  = 0xF8400000
	storeX = 0xF8000000
	loadW  = 0xB8400000
	storeW = 0xB8000000
	loadB  = 0x38400000
	storeB = 0x38000000
	storeH = 0x78000000
	loadQ  = 0x3CC00000
	storeQ = 0x3C800000
)

// Word places data ahead of a function.
func (a *asm) Word(n uint64) {
	a.quiet++
	a.emit(uint32(n))
	a.emit(uint32(n >> 32))
	a.quiet--
}

// Here is the number of the next instruction.
func (a *asm) Here() int { return len(a.code) }

// Align has nothing to do: all instructions have the same size.
func (a *asm) Align() {}

// Loop goes on at a multiple of 64 bytes, which is a line of the cache, unless n instructions
// take no more lines from here. again says that the loop is in another one. It may begin often
// and take few rounds, and then a jump over the filling costs more than it saves.
func (a *asm) Loop(n int, again bool) {
	const line = 16
	at := (a.begins() + len(a.code)) % line
	if (at+n+line-1)/line == (n+line-1)/line {
		return
	}
	left := line - at
	if again && left > 4 {
		return
	}
	a.quiet++ // no island comes between them
	defer func() { a.quiet-- }()
	if left > 4 {
		a.emit(0x14000000 | uint32(left)) // a jump over the others
	}
	for (a.begins()+len(a.code))%line != 0 {
		a.emit(0xD503201F) // nop
	}
}

// Bytes places data between functions, aligned to an instruction.
func (a *asm) Bytes(label, s string) {
	a.Label(label)
	for len(s)%4 != 0 {
		s += "\x00"
	}
	a.quiet++
	for i := 0; i < len(s); i += 4 {
		a.emit(uint32(s[i]) | uint32(s[i+1])<<8 | uint32(s[i+2])<<16 | uint32(s[i+3])<<24)
	}
	a.quiet--
}

// Far loads the address of a constant. On macOS these are in a segment of their own,
// which two instructions can reach from everywhere.
func (a *asm) Far(d reg, l string) {
	if a.linux {
		a.Adr(d, l)
		return
	}
	a.jump('p', 0x90000000|field(d), l)
	a.quiet++ // no island comes between the two
	a.Addi(d, d, 0)
	a.quiet--
}

// Adr loads the address of a label.
func (a *asm) Adr(d reg, l string) { a.jump('a', 0x10000000|field(d), l) }

func (a *asm) LdrbIndex(t, n, m reg) { a.rrr(0x38606800, t, n, m) }
func (a *asm) StrbIndex(t, n, m reg) { a.rrr(0x38206800, t, n, m) }

// begins says how many instructions fit into the page of 4096 bytes ahead of the code. On
// macOS the code begins with a page.
func (a *asm) begins() int {
	if a.linux {
		return int(elf.Address(elf.ARM64)&4095) / 4
	}
	return 0
}

func (a *asm) finish() ([]byte, func(int) int, error) {
	for _, f := range a.fixups {
		to, ok := a.labels[f.label]
		if !ok {
			return nil, nil, fmt.Errorf("undefined label %s", f.label)
		}
		off := to - f.at
		if f.form == 'p' {
			// The first instruction counts pages of 4096 bytes, and the second goes on
			// within one. The places are those in memory.
			from, to := f.at+a.begins(), to+a.begins()
			pages := uint32(to>>10 - from>>10)
			a.code[f.at] |= pages&3<<29 | pages>>2&(1<<19-1)<<5
			a.code[f.at+1] |= uint32(4*to&4095) << 10
			continue
		}
		limit, shift, bits := 1<<25, 0, 26
		if f.form != 'b' {
			limit, shift, bits = Reach, 5, 19
		}
		if off < -limit || off >= limit {
			if f.form == 'b' {
				return nil, nil, fmt.Errorf("a program of more than 128 megabytes")
			}
			return nil, nil, fmt.Errorf("%s is too far", f.label)
		}
		a.code[f.at] |= uint32(off) & uint32(1<<bits-1) << shift
	}
	out := make([]byte, 0, 4*len(a.code))
	for _, w := range a.code {
		out = binary.LittleEndian.AppendUint32(out, w)
	}
	return out, func(at int) int { return 4 * at }, nil
}
