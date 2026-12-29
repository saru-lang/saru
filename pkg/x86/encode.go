package x86

import (
	"encoding/binary"
	"fmt"
	"math"
)

// hw is a register by the number that instructions have for it, of either kind.
type hw uint8

const (
	rax hw = iota
	rcx
	rdx
	rbx
	rsp
	rbp
	rsi
	rdi
	r8
	r9
	r10
	r11
	r12
	r13
	r14
	r15
	nothing hw = 255
)

// arg is the operand of an instruction that may lie in memory.
type arg struct {
	reg         hw // nothing if it is in memory
	base, index hw // of which each may be nothing
	scale       int
	disp        int
	label       string // in the program, at disp from there
}

func in(r hw) arg { return arg{reg: r} }

func at(base hw, disp int) arg { return arg{reg: nothing, base: base, index: nothing, disp: disp} }

func indexed(base, index hw, scale, disp int) arg {
	return arg{reg: nothing, base: base, index: index, scale: scale, disp: disp}
}

func text(label string, disp int) arg {
	return arg{reg: nothing, base: nothing, index: nothing, label: label, disp: disp}
}

func (m arg) is(r hw) bool { return m.reg == r }

// Jumps take two bytes if they do not go far, and room between functions takes
// what it needs. Both are known only at the end, so they are kept apart from the
// code, each with the number of bytes ahead of it that are sure.
type gap struct {
	at    int
	form  byte // 'j' for a jump, 'c' for one with a condition, 'a' for room, 'n' for room to run through
	cc    byte
	label string
	size  int
	to    int // what the room is a multiple of
	long  int // how many bytes lie behind room to run through
}

// place is somewhere in the code: behind so many sure bytes and so many gaps.
type place struct{ at, gaps int }

// ref is a distance of 32 bits to a label, counted from the end of its
// instruction, which has tail bytes more.
type ref struct {
	place
	label string
	disp  int
	tail  int
}

type asm struct {
	words  func() int // where the words for numbers without a register are, from the state of the heap
	code   []byte
	gaps   []gap
	refs   []ref
	labels map[string]place
	places []place
}

func (a *asm) bytes(b ...byte) { a.code = append(a.code, b...) }

func (a *asm) here() place { return place{len(a.code), len(a.gaps)} }

func (a *asm) Label(name string) { a.labels[name] = a.here() }

// Here gives a number for the place, which Finish can turn into a distance.
func (a *asm) Here() int {
	a.places = append(a.places, a.here())
	return len(a.places) - 1
}

func (a *asm) Align() { a.align(16) }

// Settle has nothing to do: every jump can go anywhere.
func (a *asm) Settle(int) {}

func (a *asm) align(to int) {
	a.gaps = append(a.gaps, gap{at: len(a.code), form: 'a', to: to})
}

// Loop goes on at a multiple of 64 bytes, which is a line of the cache, unless n instructions
// take no more lines from here. Most have about five bytes.
func (a *asm) Loop(n int, _ bool) {
	a.gaps = append(a.gaps, gap{at: len(a.code), form: 'n', to: line, long: 5 * n})
}

const line = 64

// ahead gives the room for the loop behind gap i, which would else begin at a place: the
// least with which it takes no more lines than it has to, and none of its jumps crosses or
// ends at a multiple of 32 bytes. Processors of the Skylake family decode such a jump anew
// each time, with all that is around it, and a compare is one with the jump behind it.
func (a *asm) ahead(i, at int) int {
	const window, compare = 32, 4 // which most compares do not exceed
	g := a.gaps[i]
	lines := func(room int) int { return ((at+room)%line + g.long + line - 1) / line }
	least := (g.long + line - 1) / line
	for room := range line {
		if lines(room) > least {
			continue
		}
		fits, moved := true, room
		for _, j := range a.gaps[i+1:] {
			if j.at-g.at > g.long || !fits {
				break
			}
			if !j.isRoom() {
				from := at + j.at - g.at + moved
				to := from + j.size
				if j.form == 'c' {
					from -= compare
				}
				fits = from/window == to/window
			}
			moved += j.size
		}
		if fits {
			return room
		}
	}
	if lines(0) == least {
		return 0
	}
	return -at & (line - 1)
}

// idle has what does nothing for so many bytes and one, as the makers of the processors
// advise.
var idle = []string{
	"\x90", "\x66\x90", "\x0F\x1F\x00", "\x0F\x1F\x40\x00", "\x0F\x1F\x44\x00\x00", "\x66\x0F\x1F\x44\x00\x00",
	"\x0F\x1F\x80\x00\x00\x00\x00", "\x0F\x1F\x84\x00\x00\x00\x00\x00", "\x66\x0F\x1F\x84\x00\x00\x00\x00\x00",
}

// isRoom says that a gap is no jump.
func (g gap) isRoom() bool { return g.form == 'a' || g.form == 'n' }

func (a *asm) Word(n uint64) { a.code = binary.LittleEndian.AppendUint64(a.code, n) }

// Far is Adr, which reaches everything.
func (a *asm) Far(d reg, label string) { a.Adr(d, label) }

func (a *asm) Bytes(label, data string) {
	if len(data) >= 32 {
		a.align(32) // a register is read at once if it is in one line of the cache
	}
	a.Label(label)
	a.code = append(a.code, data...)
}

func (a *asm) Finish() ([]byte, func(int) int, error) {
	// How far all that is behind so many gaps has moved.
	moved := make([]int, len(a.gaps)+1)
	where := func(p place) int { return p.at + moved[p.gaps] }
	for _, g := range a.gaps {
		if _, ok := a.labels[g.label]; !ok && !g.isRoom() {
			return nil, nil, fmt.Errorf("undefined label %s", g.label)
		}
	}
	for i := range a.gaps {
		if !a.gaps[i].isRoom() {
			a.gaps[i].size = 2
		}
	}
	far := func(i int) int {
		g := a.gaps[i]
		return where(a.labels[g.label]) - (g.at + moved[i] + g.size)
	}
	for changed := true; changed; {
		changed = false
		for i := range a.gaps {
			g := &a.gaps[i]
			if g.isRoom() {
				at := g.at + moved[i]
				if g.size = -at & (g.to - 1); g.form == 'n' {
					g.size = a.ahead(i, at)
				}
			}
			moved[i+1] = moved[i] + g.size
		}
		for i := range a.gaps {
			if g := &a.gaps[i]; !g.isRoom() && g.size == 2 && far(i) != int(int8(far(i))) {
				g.size, changed = map[byte]int{'j': 5, 'c': 6}[g.form], true
			}
		}
	}
	out := make([]byte, 0, len(a.code)+moved[len(a.gaps)])
	done := 0
	for i, g := range a.gaps {
		out = append(out, a.code[done:g.at]...)
		done = g.at
		switch {
		case g.form == 'a':
			for range g.size {
				out = append(out, 0xCC)
			}
		case g.form == 'n':
			for left := g.size; left > 0; {
				n := min(left, len(idle))
				out = append(out, idle[n-1]...)
				left -= n
			}
		case g.size == 2 && g.form == 'j':
			out = append(out, 0xEB, byte(far(i)))
		case g.size == 2:
			out = append(out, 0x70|g.cc, byte(far(i)))
		case g.form == 'j':
			out = binary.LittleEndian.AppendUint32(append(out, 0xE9), uint32(far(i)))
		default:
			out = binary.LittleEndian.AppendUint32(append(out, 0x0F, 0x80|g.cc), uint32(far(i)))
		}
	}
	out = append(out, a.code[done:]...)
	if len(out) > math.MaxInt32 {
		return nil, nil, fmt.Errorf("the program has %d bytes, which is too much", len(out))
	}
	for _, r := range a.refs {
		to, ok := a.labels[r.label]
		if !ok {
			return nil, nil, fmt.Errorf("undefined label %s", r.label)
		}
		from := where(r.place)
		binary.LittleEndian.PutUint32(out[from:], uint32(where(to)+r.disp-(from+4+r.tail)))
	}
	return out, func(i int) int { return where(a.places[i]) }, nil
}

func (a *asm) jump(cc byte, to string) {
	a.gaps = append(a.gaps, gap{at: len(a.code), form: 'c', cc: cc, label: to})
}

func (a *asm) B(to string) {
	a.gaps = append(a.gaps, gap{at: len(a.code), form: 'j', label: to})
}

func (a *asm) Bl(to string) {
	a.bytes(0xE8)
	a.distance(to, 0, 0)
}

func (a *asm) distance(to string, disp, tail int) {
	a.refs = append(a.refs, ref{a.here(), to, disp, tail})
	a.bytes(0, 0, 0, 0)
}

// flags say what goes ahead of an instruction.
type flags uint8

const (
	wide flags = 1 << iota // on 64 bits rather than 32
	p66
	pF3
	pF2
	low // one of the registers stands for its lowest byte
	locked
)

// op writes an instruction that has a register, or more of its number, in reg,
// and another operand. tail follows them.
func (a *asm) op(f flags, code uint32, reg hw, m arg, tail ...byte) {
	for _, p := range []struct {
		f flags
		b byte
	}{{locked, 0xF0}, {p66, 0x66}, {pF3, 0xF3}, {pF2, 0xF2}} {
		if f&p.f != 0 {
			a.bytes(p.b)
		}
	}
	rex := byte(0)
	if f&wide != 0 {
		rex |= 0x48
	}
	r, x, b := high(reg, m)
	rex |= r<<2 | x<<1 | b
	if f&low != 0 && (reg >= rsp && reg < r8 || m.reg >= rsp && m.reg < r8) {
		rex |= 0x40
	}
	if rex != 0 {
		a.bytes(rex | 0x40)
	}
	if code > 0xFFFF {
		a.bytes(byte(code >> 16))
	}
	if code > 0xFF {
		a.bytes(byte(code >> 8))
	}
	a.bytes(byte(code))
	a.operands(reg, m, len(tail))
	a.bytes(tail...)
}

// high gives the highest bits of the registers, which are not with the others.
func high(reg hw, m arg) (r, x, b byte) {
	bit := func(r hw) byte {
		if r == nothing {
			return 0
		}
		return byte(r) >> 3 & 1
	}
	if m.reg != nothing {
		return bit(reg), 0, bit(m.reg)
	}
	return bit(reg), bit(m.index), bit(m.base)
}

func (a *asm) operands(reg hw, m arg, tail int) {
	r := byte(reg) & 7 << 3
	switch {
	case m.reg != nothing:
		a.bytes(0xC0 | r | byte(m.reg)&7)
		return
	case m.label != "":
		a.bytes(r | 5)
		a.distance(m.label, m.disp, tail)
		return
	case m.base == nothing:
		panic("an operand without a base")
	}
	mod := byte(0)
	switch {
	case m.disp == 0 && m.base&7 != rbp:
	case m.disp == int(int8(m.disp)):
		mod = 0x40
	default:
		mod = 0x80
	}
	if m.index != nothing {
		if m.index == rsp {
			panic("the stack cannot be an index")
		}
		a.bytes(mod|r|4, byte(m.scale)<<6|byte(m.index)&7<<3|byte(m.base)&7)
	} else if m.base&7 == rsp {
		a.bytes(mod|r|4, 0x24)
	} else {
		a.bytes(mod | r | byte(m.base)&7)
	}
	switch mod {
	case 0x40:
		a.bytes(byte(m.disp))
	case 0x80:
		if m.disp != int(int32(m.disp)) {
			panic("an operand is too far from its base")
		}
		a.bytes(small(m.disp)...)
	}
}

func small(n int) []byte { return binary.LittleEndian.AppendUint32(nil, uint32(n)) }

// vop is an instruction of the newer kind, with three operands: its number, the
// table that it is in, and what in older ones was a prefix.
type vop uint32

const (
	t0F   vop = 1 << 8
	t0F38 vop = 2 << 8
	t0F3A vop = 3 << 8
	v66   vop = 1 << 12
	vF3   vop = 2 << 12
	vF2   vop = 3 << 12
	vW    vop = 1 << 16
	v256  vop = 1 << 17 // on 32 bytes
)

func (a *asm) vex(o vop, d, n hw, m arg, tail ...byte) {
	r, x, b := high(d, m)
	if n == nothing {
		n = 0
	}
	last := ^byte(n)&15<<3 | byte(o>>17&1)<<2 | byte(o>>12&3)
	if x|b == 0 && o&vW == 0 && o>>8&15 == 1 {
		a.bytes(0xC5, (r^1)<<7|last)
	} else {
		a.bytes(0xC4, (r^1)<<7|(x^1)<<6|(b^1)<<5|byte(o>>8&15), byte(o>>16&1)<<7|last)
	}
	a.bytes(byte(o))
	a.operands(d, m, len(tail))
	a.bytes(tail...)
}

const (
	loadV  = vF3 | t0F | 0x6F // 16 or 32 bytes
	storeV = vF3 | t0F | 0x7F
	loadD  = vF2 | t0F | 0x10 // a float
	storeD = vF2 | t0F | 0x11
	moveD  = v66 | t0F | 0x28
	loadQ  = vF3 | t0F | 0x7E // 8 bytes, and zeros
	storeQ = v66 | t0F | 0xD6
	load4  = v66 | t0F | 0x6E // from either kind of register or from memory
	loadX  = load4 | vW
	storeX = v66 | t0F | 0x7E | vW

	addSD  = vF2 | t0F | 0x58
	mulSD  = vF2 | t0F | 0x59
	subSD  = vF2 | t0F | 0x5C
	divSD  = vF2 | t0F | 0x5E
	rootSD = vF2 | t0F | 0x51
	cmpSD  = vF2 | t0F | 0xC2
	packed = v66 ^ vF2 // turns those into the same on whole registers

	roundSD = v66 | t0F3A | 0x0B
	roundPD = v66 | t0F3A | 0x09
	testD   = v66 | t0F | 0x2E // vucomisd
	ofInt   = vF2 | t0F | 0x2A | vW
	toInt   = vF2 | t0F | 0x2C | vW
	fma231  = v66 | t0F38 | 0xB9 | vW // d = n*m + d
	fma213  = v66 | t0F38 | 0xA9 | vW // d = n*d + m
	fma132  = v66 | t0F38 | 0x99 | vW // d = d*m + n
	onAll   = v256 | 1                // turns those three into the same on whole registers

	andPD  = v66 | t0F | 0x54
	orPD   = v66 | t0F | 0x56
	xorPD  = v66 | t0F | 0x57
	xorPS  = t0F | 0x57
	pickPD = v66 | t0F3A | 0x4B
	pickB  = v66 | t0F3A | 0x4C
	pick4  = v66 | t0F3A | 0x02
	addB   = v66 | t0F | 0xFC
	add4   = v66 | t0F | 0xFE
	add8   = v66 | t0F | 0xD4
	sub8   = v66 | t0F | 0xFB
	subB   = v66 | t0F | 0xF8
	andV   = v66 | t0F | 0xDB
	orV    = v66 | t0F | 0xEB
	xorV   = v66 | t0F | 0xEF
	sameB  = v66 | t0F | 0x74
	same8  = v66 | t0F38 | 0x29
	same4  = v66 | t0F | 0x76
	over8  = v66 | t0F38 | 0x37 // n > m
	min4   = v66 | t0F38 | 0x3B // without a sign
	sub4   = v66 | t0F | 0xFA
	times4 = v66 | t0F38 | 0x40
	wide1  = v66 | t0F38 | 0x32 // 8 bytes for each element of so many
	wide2  = v66 | t0F38 | 0x34
	wide4  = v66 | t0F38 | 0x35
	mixPS  = t0F | 0xC6
	minB   = v66 | t0F | 0xDA
	lookup = v66 | t0F38 | 0x00
	shift2 = v66 | t0F | 0x71 // by a constant, with 2 in place of a register for the right
	shift4 = v66 | t0F | 0x72 // the same, with 6 for the left
	shift8 = v66 | t0F | 0x73
	low4   = v66 | t0F | 0x62 // the lower halves of n and m, by turns, and then the upper ones
	high4  = v66 | t0F | 0x6A
	low8   = v66 | t0F | 0x6C
	high8  = v66 | t0F | 0x6D
	signs  = v66 | t0F | 0xD7
	sumB   = v66 | t0F | 0xF6
	pairs1 = v66 | t0F38 | 0x04 // n*m of bytes, added up by two
	pairs2 = v66 | t0F | 0xF5
	mul4   = v66 | t0F | 0xF4 // the lower halves of 8 bytes each
	testV  = v66 | t0F38 | 0x17
	every1 = v66 | t0F38 | 0x78 // vpbroadcast
	every2 = v66 | t0F38 | 0x79
	every4 = v66 | t0F38 | 0x58
	every8 = v66 | t0F38 | 0x59
	upper  = v66 | t0F3A | 0x39 | v256 // 16 bytes to the operand that may be memory
	put1   = v66 | t0F3A | 0x20
	put2   = v66 | t0F | 0xC4
	put4   = v66 | t0F3A | 0x22
	put8   = put4 | vW
	take1  = v66 | t0F3A | 0x14
	take2  = v66 | t0F3A | 0x15
	take8  = v66 | t0F3A | 0x16 | vW

	andNot = t0F38 | 0xF2 | vW // d = ^n & m
	cutX   = t0F38 | 0xF5 | vW // the lowest n bits of m
	shlX   = v66 | t0F38 | 0xF7 | vW
	shrX   = vF2 | t0F38 | 0xF7 | vW
	sarX   = vF3 | t0F38 | 0xF7 | vW
	rorX   = vF2 | t0F3A | 0xF0
	mulX   = vF2 | t0F38 | 0xF6 | vW // rdx * m, with the upper half in d and the lower in n
)
