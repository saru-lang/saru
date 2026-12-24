package arm64

import (
	"fmt"
	"math/bits"
	"slices"
	"sync"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/macho"
)

type compiler struct {
	*asm
	funcs map[string]*ir.Func
	// harms says which registers a function may change, once its code exists.
	harms map[string]regs
	busy  map[string]bool
	texts map[string]string
	order []string
	tidy  bool
	// crewed says that the program may have several threads.
	crewed bool
	// tasked says that the program has tasks, and room how much of the stack
	// each function needs.
	tasked   bool
	room     map[string]int
	profiled bool
	needs    []string
	marks    []Mark

	*allocation
	frame int // bytes in the frame ahead of the saved registers
	saved []reg
	where string
	// pinned lists the constants that vector registers hold all the time.
	pinned []string
	late   []func() // code that goes behind the function
}

// Options say what a program is made for.
type Options struct {
	CheckMemory bool // overwrite freed memory and fail on a leak
	Profile     bool // write down where the program is, a thousand times a second
	Linux       bool // rather than macOS
}

// Image is a program before it becomes a file.
type Image struct {
	Code  []byte
	Needs []string // the functions of the system's library that the code calls
	Marks []Mark   // in the order of the code
}

// Mark says what the code is for from At on, up to the next mark. A part of the
// runtime has a name but no position.
type Mark struct {
	At int
	ir.Place
}

// Program compiles the code that runs a fn as a command: it reads the
// arguments, checks the precondition, calls the fn and prints the result.
func Program(prog *core.Program, entry *core.Fn, o Options) (*Image, error) {
	c, err := translate(prog, entry, o)
	if err != nil {
		return nil, err
	}
	if len(c.needs) > 0 {
		c.labels["imports"] = macho.Data(4*len(c.code)) / 4
	}
	code, err := c.finish()
	return &Image{code, c.needs, c.marks}, err
}

func translate(prog *core.Program, entry *core.Fn, o Options) (*compiler, error) {
	target := core.MacOS
	if o.Linux {
		target = core.Linux
	}
	funcs, err := ir.Compile(prog, entry, o.CheckMemory, target)
	if err != nil {
		return nil, err
	}
	c := &compiler{
		asm: &asm{labels: map[string]int{}, linux: o.Linux}, funcs: map[string]*ir.Func{}, harms: map[string]regs{},
		busy: map[string]bool{}, room: map[string]int{}, texts: map[string]string{}, tidy: o.CheckMemory, profiled: o.Profile,
	}
	var wg sync.WaitGroup
	for _, f := range funcs {
		wg.Go(func() { ir.Optimize(f) })
		c.funcs[f.Name] = f
	}
	wg.Wait()
	c.tasked = c.funcs["~tasks.begin"] != nil
	// A channel brings the scheduler, and so its threads, even if nothing is started.
	c.crewed = c.tasked || hasCrew(funcs)
	c.pins()
	c.start()
	for _, f := range funcs {
		c.function(f)
	}
	c.runtime()
	for _, s := range c.order {
		c.label(c.texts[s])
		c.bytes(s)
	}
	return c, nil
}

// Listing shows the code of a program before it becomes instructions.
func Listing(prog *core.Program, entry *core.Fn) (string, error) {
	funcs, err := ir.Compile(prog, entry, false, core.MacOS)
	out := ""
	for _, f := range funcs {
		ir.Optimize(f)
		out += f.String() + "\n"
	}
	return out, err
}

func (c *compiler) data(s string) string {
	name, ok := c.texts[s]
	if !ok {
		name = fmt.Sprintf("text %d", len(c.texts))
		c.texts[s] = name
		c.order = append(c.order, s)
	}
	return name
}

// function writes the code of f after that of the functions it calls, so that
// it knows which registers they leave alone.
func (c *compiler) function(f *ir.Func) {
	if c.busy[f.Name] {
		return
	}
	c.busy[f.Name] = true
	harms := regs(0)
	for _, b := range f.Blocks {
		for _, v := range b.Values {
			if v.Op == ir.Call && v.Sym[0] != '.' {
				c.function(c.funcs[v.Sym])
			}
		}
	}
	known := func(sym string) regs {
		if h, ok := c.harms[sym]; ok {
			return h
		}
		return anything
	}
	c.allocation = allocate(f, known, floats(len(c.pinned)))
	area := int64(0)
	for _, b := range f.Blocks {
		for _, v := range b.Values {
			harms |= harm(v, known)
			if v.Op == ir.Call {
				area = max(area, v.Imm)
				harms |= first(min(len(quick), len(c.results[v])))
			}
		}
		harms |= first(len(b.Out))
	}
	c.harms[f.Name] = (harms | c.used | first(f.Params)) & anything
	c.saved = nil
	for _, r := range kept {
		if c.used.has(r) {
			c.saved = append(c.saved, r)
		}
	}
	if !c.leaf {
		c.saved = append(c.saved, lr)
	}
	c.frame = int(area) + 8*c.slots
	c.where = "fn " + f.Name
	if c.tasked {
		need := c.need(f)
		c.room[f.Name] = need
		if f.Task {
			if c.tidy && need != unknown {
				need += 16 // for the mark that guard leaves
			}
			// The scheduler reads this ahead of the code.
			c.emit(uint32(need % unknown))
			c.emit(0)
		}
	}
	c.label(c.where)
	c.mark(ir.Place{Fn: f.Name})
	if f.Deep {
		c.ldr(16, 28, heapStack)
		c.addi(17, sp, 0)
		c.cmp(17, 16)
		c.bcond(lo, "no stack")
	}
	c.adjust(-c.size())
	c.keep(false)
	var in []move
	for _, v := range f.Blocks[0].Values {
		if l := c.lives[v]; v.Op == ir.Param && l != nil {
			in = append(in, move{to: l, from: reg(v.Imm)})
		}
	}
	c.moves(in)
	// Blocks without instructions are passed over by the jumps to them.
	order := slices.DeleteFunc(slices.Clone(f.Blocks), func(b *ir.Block) bool { return b != f.Blocks[0] && c.empty(b) })
	for i, b := range order {
		c.label(c.at(b))
		var next *ir.Block
		if i+1 < len(order) {
			next = order[i+1]
		}
		for _, v := range b.Values {
			c.value(v)
		}
		c.end(b, next)
	}
	for i := 0; i < len(c.late); i++ {
		c.late[i]() // which may add more
	}
	c.late = nil
}

// empty says that nothing happens in a block but a jump.
func (c *compiler) empty(b *ir.Block) bool {
	if len(b.Succs) != 1 || b.Succs[0] == b {
		return false
	}
	for _, v := range b.Values {
		l := c.lives[v]
		if l != nil && len(l.root().spans) > 0 && l.root().slot >= 0 || v.Acts() {
			return false
		}
	}
	at := slices.Index(b.Succs[0].Preds, b)
	for _, p := range b.Succs[0].Phis {
		x, y := c.lives[p], c.lives[p.Args[at]]
		if x != nil && (y == nil || p.Args[at].Op == ir.Const || x.root() != y.root()) {
			return false
		}
	}
	return true
}

// target follows jumps through blocks where nothing happens.
func (c *compiler) target(b *ir.Block) *ir.Block {
	for range 100 {
		if !c.empty(b) || b == c.f.Blocks[0] {
			break
		}
		b = b.Succs[0]
	}
	return b
}

func (c *compiler) at(b *ir.Block) string { return fmt.Sprintf("%s %d", c.where, b.ID) }

func (c *compiler) size() int { return (c.frame + 8*len(c.saved) + 15) &^ 15 }

func (c *compiler) adjust(n int) {
	switch {
	case n < 0 && -n > 4095:
		c.emit(0xD1400000 | uint32(-n>>12)<<10 | 31<<5 | 31)
		c.adjust(-(-n & 4095))
	case n > 4095:
		c.emit(0x91400000 | uint32(n>>12)<<10 | 31<<5 | 31)
		c.adjust(n & 4095)
	case n < 0:
		c.subi(sp, sp, -n)
	case n > 0:
		c.addi(sp, sp, n)
	}
}

// keep saves the registers that belong to the caller, or gives them back.
func (c *compiler) keep(back bool) {
	at := (c.frame + 7) / 8
	for i := 0; i < len(c.saved); i += 2 {
		one, two := c.saved[i], none
		if i+1 < len(c.saved) {
			two = c.saved[i+1]
		}
		switch {
		case two != none && at+i < 64:
			op := uint32(0xA9000000)
			if back {
				op = 0xA9400000
			}
			c.emit(op | uint32(at+i)<<15 | uint32(two)<<10 | 31<<5 | uint32(one))
		default:
			for k, r := range []reg{one, two} {
				if r == none {
					continue
				}
				if back {
					c.ldr(r, sp, at+i+k)
				} else {
					c.str(r, sp, at+i+k)
				}
			}
		}
	}
}

// move is one of several that happen at once.
type move struct {
	to    *life // nil when the value goes to the register out
	out   reg
	from  reg // none when it comes from value
	value *ir.Value
}

func (c *compiler) slotAt(l *life) int {
	return (c.frame-8*c.slots)/8 + l.slot
}

// moves carries out several moves as if all of them read before any writes.
func (c *compiler) moves(ms []move) {
	type step struct{ to, from int }
	const slot = 1000
	place := func(l *life) int {
		if l = l.root(); l.reg != none {
			return int(l.reg)
		}
		return slot + c.slotAt(l)
	}
	var steps []step
	var late []move
	for _, m := range ms {
		s := step{int(m.out), int(m.from)}
		if m.to != nil {
			if len(m.to.root().spans) == 0 {
				continue
			}
			s.to = place(m.to)
		}
		if m.from == none {
			l := c.lives[m.value]
			if m.value.Op == ir.Const || l == nil || l.root().reg == none && l.root().slot < 0 {
				late = append(late, m)
				continue
			}
			s.from = place(l)
		}
		if s.to != s.from {
			steps = append(steps, s)
		}
	}
	do := func(to, from int) {
		switch {
		case to < slot && from < slot:
			c.shift(reg(to), reg(from))
		case to < slot:
			c.fetch(reg(to), from-slot)
		case from < slot:
			c.put(reg(from), to-slot)
		default:
			c.ldr(17, sp, from-slot)
			c.str(17, sp, to-slot)
		}
	}
	for len(steps) > 0 {
		at := slices.IndexFunc(steps, func(s step) bool {
			return !slices.ContainsFunc(steps, func(t step) bool { return t.from == s.to })
		})
		if at < 0 {
			// All that is left are circles. One value steps aside.
			do(16, steps[0].from)
			from := steps[0].from
			for i := range steps {
				if steps[i].from == from {
					steps[i].from = 16
				}
			}
			continue
		}
		do(steps[at].to, steps[at].from)
		steps = slices.Delete(steps, at, at+1)
	}
	for _, m := range late {
		to := m.out
		if m.to != nil {
			to = m.to.root().reg
		}
		if to != none {
			c.make(m.value, to)
			continue
		}
		r := reg(17)
		if m.value.Op == ir.Const && m.value.Imm == 0 {
			r = zr
		} else {
			c.make(m.value, r)
		}
		c.str(r, sp, c.slotAt(m.to.root()))
	}
}

// make computes a value that needs no others.
func (c *compiler) make(v *ir.Value, r reg) {
	if r >= vector {
		if v.Op == ir.Const && c.literal(r, uint64(v.Imm)) {
			return
		}
		c.make(v, 17)
		c.shift(r, 17)
		return
	}
	switch v.Op {
	case ir.Const:
		c.load(r, uint64(v.Imm))
	case ir.Data:
		c.adr(r, c.data(v.Sym))
	case ir.Code:
		c.adr(r, "fn "+v.Sym)
	case ir.Slot:
		c.addi(r, sp, int(v.Imm))
	default:
		panic("cannot make " + v.String())
	}
}

// in gives the register that holds v, which may be the one offered.
func (c *compiler) in(v *ir.Value, offer reg) reg {
	if v.Op == ir.Const && v.Imm == 0 {
		return zr
	}
	l := c.lives[v]
	if l == nil {
		c.make(v, offer)
		return offer
	}
	if l = l.root(); l.reg != none {
		if (l.reg >= vector) != (offer >= vector) {
			c.shift(offer, l.reg)
			return offer
		}
		return l.reg
	}
	if l.slot < 0 {
		c.make(v, offer)
	} else {
		c.fetch(offer, c.slotAt(l))
	}
	return offer
}

// float gives the vector register that holds v, which may be the n-th for that
// purpose.
func (c *compiler) float(v *ir.Value, n reg) reg {
	if v.Op == ir.Const && v.Imm == 0 { // which in takes for the register zr
		if l := c.lives[v]; l != nil && l.root().reg != none && l.root().reg >= vector {
			return l.root().reg - vector
		}
		c.make(v, scratch+n)
		return scratch + n - vector
	}
	return c.in(v, scratch+n) - vector
}

// shift moves a word between registers of either kind.
func (c *compiler) shift(to, from reg) {
	switch {
	case to < vector && from < vector:
		c.mov(to, from)
	case to < vector:
		c.fmovX(to, from-vector)
	case from < vector:
		c.one(0x9E670000, to-vector, from) // fmov d, x
	default:
		c.one(0x1E604000, to-vector, from-vector) // fmov d, d
	}
}

func (c *compiler) fetch(r reg, slot int) {
	if r >= vector {
		c.imm12(0xFD400000, r-vector, sp, slot)
		return
	}
	c.ldr(r, sp, slot)
}

func (c *compiler) put(r reg, slot int) {
	if r >= vector {
		c.imm12(0xFD000000, r-vector, sp, slot)
		return
	}
	c.str(r, sp, slot)
}

// literal loads a float in one step, if there is one for its bits.
func (c *compiler) literal(r reg, bits uint64) bool {
	if bits == 0 {
		c.emit(0x2F00E400 | uint32(r-vector)) // movi d, #0
		return true
	}
	// A sign, an exponent from -3 to 4 and four more bits.
	exponent, rest := bits>>52&0x7FF, bits&(1<<52-1)
	if exponent < 1020 || exponent > 1027 || rest&(1<<48-1) != 0 {
		return false
	}
	imm := bits>>63<<7 | ((exponent-1020)^4)<<4 | rest>>48
	c.emit(0x1E601000 | uint32(imm)<<13 | uint32(r-vector))
	return true
}

// out gives the register for the result v, and puts it in its slot after run
// has computed it.
func (c *compiler) out(v *ir.Value, run func(d reg)) {
	l := c.lives[v]
	if l == nil || len(l.root().spans) == 0 {
		return
	}
	if l = l.root(); l.reg != none {
		run(l.reg)
		return
	}
	if l.slot < 0 {
		return
	}
	r := reg(16)
	if l.float {
		r = scratch
	}
	run(r)
	c.put(r, c.slotAt(l))
}

// compare sets the flags for v and returns the condition for its truth.
func (c *compiler) compare(v *ir.Value) cond {
	if v.TakesFloats() {
		n := c.float(v.Args[0], 0)
		m := n // a number is equal to itself, but NaN is not
		if v.Op != ir.FNaN {
			m = c.float(v.Args[1], 1)
		}
		c.emit(0x1E602000 | uint32(m)<<16 | uint32(n)<<5) // fcmp
		return map[ir.Op]cond{ir.FLt: mi, ir.FLe: ls, ir.FNaN: vs}[v.Op]
	}
	x, y := v.Args[0], v.Args[1]
	if v.Op == ir.In {
		// The bit goes to the top, where it makes a number negative.
		n := c.in(x, 16)
		if n == zr {
			c.load(16, 0)
			n = 16
		}
		c.lsl(15, c.in(y, 17), n)
		c.cmpi(n, 64)
		c.emit(0xFA400800 | uint32(lo)<<12 | 15<<5) // ccmp x15, #0, #0, lo
		return lt
	}
	if constant(v, 1) {
		if n := c.in(x, 16); n == zr {
			c.load(16, 0)
			c.cmpNum(16, int(y.Imm))
		} else {
			c.cmpNum(n, int(y.Imm))
		}
	} else {
		c.cmp(c.in(x, 16), c.in(y, 17))
	}
	return map[ir.Op]cond{ir.Eq: eq, ir.Ne: ne, ir.Lt: lt, ir.Le: le, ir.Ult: lo, ir.Ule: ls}[v.Op]
}

func (c *compiler) cmpNum(r reg, n int) {
	if n < 0 {
		c.cmni(r, -n)
	} else {
		c.cmpi(r, n)
	}
}

// mark says what the code that follows is for.
func (c *compiler) mark(p ir.Place) {
	if n := len(c.marks); n == 0 || c.marks[n-1].Place != p {
		c.marks = append(c.marks, Mark{4 * len(c.code), p})
	}
}

// halve makes the instruction just written use the lower halves of registers,
// if v is to be computed modulo 2^32.
func (c *compiler) halve(v *ir.Value) {
	if v.Size == 4 {
		c.code[len(c.code)-1] &^= 1 << 31
	}
}

func (c *compiler) value(v *ir.Value) {
	if v.Place.Fn != "" {
		c.mark(v.Place)
	}
	three := func(run func(d, n, m reg)) {
		c.out(v, func(d reg) {
			run(d, c.in(v.Args[0], 16), c.in(v.Args[1], 17))
			c.halve(v)
		})
	}
	switch v.Op {
	case ir.Param, ir.Result, ir.Start, ir.Phi:
	case ir.Machine:
		c.machine(v)
	case ir.Const, ir.Data, ir.Slot, ir.Code:
		c.out(v, func(d reg) { c.make(v, d) })
	case ir.Seed:
		c.out(v, func(d reg) { c.ldr(d, 28, heapSeed) })
	case ir.Add:
		if !constant(v, 1) {
			three(c.add)
			break
		}
		c.out(v, func(d reg) {
			n, imm := c.in(v.Args[0], 16), int(v.Args[1].Imm)
			switch {
			case n == zr:
				c.load(d, uint64(imm))
			case imm > 4095:
				c.emit(0x91400000 | uint32(imm>>12)<<10 | uint32(n)<<5 | uint32(d))
			case imm < 0:
				c.subi(d, n, -imm)
			default:
				c.addi(d, n, imm)
			}
			c.halve(v)
		})
	case ir.Sub:
		three(c.sub)
	case ir.Mul:
		three(c.mul)
	case ir.High:
		three(c.umulh)
	case ir.Div, ir.Udiv:
		three(c.udiv)
	case ir.Mod, ir.Umod:
		c.out(v, func(d reg) {
			n, m := c.in(v.Args[0], 16), c.in(v.Args[1], 17)
			c.udiv(15, n, m)
			c.msub(d, 15, m, n)
		})
	case ir.And, ir.Or, ir.Xor:
		if mask, ok := uint32(0), constant(v, 1); ok {
			mask, _ = bitmask(uint64(v.Args[1].Imm))
			op := map[ir.Op]uint32{ir.And: 0x92000000, ir.Or: 0xB2000000, ir.Xor: 0xD2000000}[v.Op]
			c.out(v, func(d reg) { c.emit(op | mask<<10 | uint32(c.in(v.Args[0], 16))<<5 | uint32(d)) })
			break
		}
		three(map[ir.Op]func(d, n, m reg){ir.And: c.and, ir.Or: c.orr, ir.Xor: c.eor}[v.Op])
	case ir.Shl, ir.Shr:
		if v.Args[1].Op == ir.Const {
			c.out(v, func(d reg) {
				if v.Op == ir.Shl {
					c.lsli(d, c.in(v.Args[0], 16), int(v.Args[1].Imm))
				} else {
					c.lsri(d, c.in(v.Args[0], 16), int(v.Args[1].Imm))
				}
			})
			break
		}
		three(map[ir.Op]func(d, n, m reg){ir.Shl: c.lsl, ir.Shr: c.lsr}[v.Op])
	case ir.Neg:
		c.out(v, func(d reg) { c.sub(d, zr, c.in(v.Args[0], 16)) })
	case ir.Repunit:
		c.out(v, func(d reg) {
			c.adr(17, c.data(repunits))
			c.rrr(0xF8607800, d, 17, c.in(v.Args[0], 16)) // ldr from x17 + 8n
		})
	case ir.Low:
		c.out(v, func(d reg) {
			c.one(0xDAC00000, d, c.in(v.Args[0], 16)) // rbit
			c.clz(d, d)
		})
	case ir.AddShl:
		three(func(d, n, m reg) { c.addShift(d, n, m, int(v.Imm)) })
	case ir.MulAdd, ir.MulSub:
		c.out(v, func(d reg) {
			n, m, s := c.in(v.Args[0], 16), c.in(v.Args[1], 17), c.in(v.Args[2], 15)
			if v.Op == ir.MulAdd {
				c.madd(d, n, m, s)
			} else {
				c.msub(d, n, m, s)
			}
			c.halve(v)
		})
	case ir.Ror:
		c.out(v, func(d reg) {
			n := c.in(v.Args[0], 16)
			op := uint32(0x13800000)
			if v.Size == 8 {
				op = 0x93C00000
			}
			c.rrr(op|uint32(v.Imm)<<10, d, n, n)
		})
	case ir.Rev:
		c.out(v, func(d reg) {
			c.one(map[int]uint32{2: 0x5AC00400, 4: 0x5AC00800, 8: 0xDAC00C00}[v.Size], d, c.in(v.Args[0], 16))
		})
	case ir.XorRor:
		op := uint32(0x4AC00000)
		if v.Size == 8 {
			op = 0xCAC00000
		}
		three(func(d, n, m reg) { c.rrr(op|uint32(v.Imm)<<10, d, n, m) })
	case ir.Without:
		three(func(d, n, m reg) { c.rrr(0x8A200000, d, n, m) })
	case ir.Eq, ir.Ne, ir.Lt, ir.Le, ir.Ult, ir.Ule, ir.In, ir.FLt, ir.FLe, ir.FNaN:
		if !c.fused[v] {
			c.out(v, func(d reg) { c.cset(d, c.compare(v)) })
		}
	case ir.Select:
		c.out(v, func(d reg) {
			var k cond
			if t := v.Args[0]; c.fused[t] {
				k = c.compare(t)
			} else {
				c.cmp(c.in(t, 16), zr)
				k = ne
			}
			if d >= vector {
				c.emit(0x1E600C00 | uint32(c.float(v.Args[2], 1))<<16 | uint32(k)<<12 | uint32(c.float(v.Args[1], 0))<<5 | uint32(d-vector))
				return
			}
			c.csel(d, c.in(v.Args[1], 16), c.in(v.Args[2], 17), k)
		})
	case ir.Load:
		c.out(v, func(d reg) {
			kind := uint32(0)
			if d >= vector {
				kind, d = 1<<26, d-vector
			}
			n := c.in(v.Args[0], 16)
			if len(v.Args) == 1 {
				c.imm12(kind|sized(0x39400000, v.Size), d, n, int(v.Imm)/v.Size)
			} else {
				c.rrr(kind|indexed(sized(0x38606800, v.Size), v.Shift), d, n, c.in(v.Args[1], 17))
			}
		})
	case ir.Store:
		var x reg
		kind := uint32(0)
		if v.Size == 8 && c.floats[v.Args[0]] && !constant(v, 0) {
			kind, x = 1<<26, c.float(v.Args[0], 0)
		} else {
			x = c.in(v.Args[0], 15)
		}
		n := c.in(v.Args[1], 16)
		if len(v.Args) == 2 {
			c.imm12(kind|sized(0x39000000, v.Size), x, n, int(v.Imm)/v.Size)
		} else {
			c.rrr(kind|indexed(sized(0x38206800, v.Size), v.Shift), x, n, c.in(v.Args[2], 17))
		}
	case ir.FAdd, ir.FSub, ir.FMul, ir.FDiv:
		op := map[ir.Op]uint32{ir.FAdd: 0x1E602800, ir.FSub: 0x1E603800, ir.FMul: 0x1E600800, ir.FDiv: 0x1E601800}[v.Op]
		c.out(v, func(d reg) { c.rrr(op, d-vector, c.float(v.Args[0], 0), c.float(v.Args[1], 1)) })
	case ir.FNeg, ir.FAbs, ir.FSqrt, ir.FFloor, ir.FCeil:
		op := map[ir.Op]uint32{ir.FNeg: 0x1E614000, ir.FAbs: 0x1E60C000, ir.FSqrt: 0x1E61C000, ir.FFloor: 0x1E654000, ir.FCeil: 0x1E64C000}[v.Op]
		c.out(v, func(d reg) { c.one(op, d-vector, c.float(v.Args[0], 0)) })
	case ir.FMA:
		c.out(v, func(d reg) {
			c.rrr(0x1F400000|uint32(c.float(v.Args[2], 2))<<10, d-vector, c.float(v.Args[0], 0), c.float(v.Args[1], 1))
		})
	case ir.FOf:
		c.out(v, func(d reg) { c.one(0x9E620000, d-vector, c.in(v.Args[0], 16)) }) // scvtf
	case ir.Trunc:
		c.out(v, func(d reg) { c.one(0x9E780000, d, c.float(v.Args[0], 0)) }) // fcvtzs
	case ir.Copy:
		if small(v) {
			c.copySmall(c.in(v.Args[0], 15), c.in(v.Args[1], 16), int(v.Args[2].Imm))
			break
		}
		if len(v.Args) == 3 {
			c.call(v, "copy")
			break
		}
		c.pass(v, func() {
			// One to sixteen bytes go at once, if there is room for as many.
			slow, done := c.unique("slow"), c.unique("copied")
			c.subi(17, 2, 1)
			c.cmpi(17, 16)
			c.emit(0xFA400800 | 16<<16 | uint32(lo)<<12 | 3<<5) // ccmp x3, #16, #0, lo
			c.bcond(lo, slow)
			mask, _ := bitmask(4095)
			c.andi(16, 1, mask)
			c.cmpi(16, 4080)
			c.bcond(hi, slow)
			c.near(loadQ, 0, 1, 0)
			c.near(storeQ, 0, 0, 0)
			c.after(func() {
				c.label(slow)
				c.bl("copy")
				c.b(done)
			})
			c.label(done)
		})
	case ir.Call:
		if v.Sym[0] == '.' {
			c.call(v, v.Sym[1:])
		} else {
			c.call(v, "fn "+v.Sym)
		}
	case ir.Alloc:
		c.call(v, "alloc")
	case ir.Free:
		c.call(v, "free")
	case ir.Same:
		if small(v) {
			c.sameSmall(v)
			break
		}
		c.call(v, "same")
	case ir.Digest:
		c.call(v, "digest")
	case ir.Grow:
		c.call(v, "grow")
	case ir.Scan, ir.Map, ir.Fill, ir.Fold, ir.Decimal, ir.Mask:
		c.pass(v, func() { c.wide(v) })
	default:
		panic("no instruction for " + v.String())
	}
}

// sized turns an instruction that moves a byte into one that moves 1, 2, 4 or
// 8 bytes.
func sized(op uint32, bytes int) uint32 { return op | uint32(bits.TrailingZeros(uint(bytes)))<<30 }

func indexed(op uint32, shift int) uint32 {
	if shift > 0 {
		op |= 1 << 12
	}
	return op
}

// copySmall copies a few bytes.
func (c *compiler) copySmall(to, from reg, n int) {
	at := 0
	for _, w := range []struct {
		size        int
		load, store uint32
	}{{8, loadX, storeX}, {4, loadW, storeW}, {1, loadB, storeB}} {
		for n-at >= w.size {
			c.near(w.load, 17, from, at)
			c.near(w.store, 17, to, at)
			at += w.size
		}
	}
}

// sameSmall compares up to sixteen bytes, some of them twice if that takes
// fewer steps.
func (c *compiler) sameSmall(v *ir.Value) {
	n := int(v.Args[2].Imm)
	c.out(v, func(d reg) {
		p, q := c.in(v.Args[0], 15), c.in(v.Args[1], 16)
		if n == 0 {
			c.load(d, 1)
			return
		}
		// Two overlapping pieces cover any length up to twice their own.
		size, load := 1, uint32(0x3C400000)
		for _, w := range []struct {
			size int
			load uint32
		}{{2, 0x7C400000}, {4, 0xBC400000}, {8, 0xFC400000}} {
			if n >= w.size {
				size, load = w.size, w.load
			}
		}
		for i, at := range []int{0, n - size} {
			if i > 0 && at == 0 {
				break
			}
			t := reg(12 + i)
			c.near(load, t, p, at)
			c.near(load, 14, q, at)
			c.rrr(eorV, t, t, 14)
			if i > 0 {
				c.rrr(orrV, 12, 12, 13)
			}
		}
		c.fmovX(16, 12)
		c.cmp(16, zr)
		c.cset(d, eq)
	})
}

// call passes the arguments of v in x0 and on, and takes its results from
// there.
func (c *compiler) call(v *ir.Value, label string) {
	c.pass(v, func() {
		if v.Op == ir.Grow {
			c.load(4, uint64(v.Imm))
		}
		c.bl(label)
	})
}

func (c *compiler) pass(v *ir.Value, run func()) {
	var ms []move
	for i, a := range v.Args {
		ms = append(ms, move{out: reg(i), from: none, value: a})
	}
	c.moves(ms)
	run()
	ms = nil
	for _, r := range c.results[v] {
		if l := c.lives[r]; l != nil {
			ms = append(ms, move{to: l, from: reg(r.Imm)})
		}
	}
	if l := c.lives[v]; l != nil {
		ms = append(ms, move{to: l, from: 0})
	}
	c.moves(ms)
}

func (c *compiler) end(b, next *ir.Block) {
	switch len(b.Succs) {
	case 0:
		var ms []move
		for i, v := range b.Out {
			ms = append(ms, move{out: reg(i), from: none, value: v})
		}
		c.moves(ms)
		c.keep(true)
		c.adjust(c.size())
		c.ret()
	case 1:
		s := b.Succs[0]
		at := slices.Index(s.Preds, b)
		var ms []move
		for _, p := range s.Phis {
			if l := c.lives[p]; l != nil && !p.State {
				ms = append(ms, move{to: l, from: none, value: p.Args[at]})
			}
		}
		c.moves(ms)
		if s = c.target(s); s != next {
			c.b(c.at(s))
		}
	default:
		yes, no := c.target(b.Succs[0]), c.target(b.Succs[1])
		if !c.fused[b.If] {
			r := c.in(b.If, 16)
			if yes == next {
				c.cbz(r, c.at(no))
				return
			}
			c.cbnz(r, c.at(yes))
		} else if v := b.If; (v.Op == ir.Eq || v.Op == ir.Ne) && v.Args[1].Op == ir.Const && v.Args[1].Imm == 0 {
			r := c.in(v.Args[0], 16)
			jump := map[bool]func(reg, string){true: c.cbz, false: c.cbnz}
			if yes == next {
				jump[v.Op == ir.Ne](r, c.at(no))
				return
			}
			jump[v.Op == ir.Eq](r, c.at(yes))
		} else {
			k := c.compare(v)
			if yes == next {
				c.bcond(k^1, c.at(no))
				return
			}
			c.bcond(k, c.at(yes))
		}
		if no != next {
			c.b(c.at(no))
		}
	}
}
