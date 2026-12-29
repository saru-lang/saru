package native

import (
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/ir"
)

// empty says that nothing happens in a block but a jump.
func (c *Compiler) empty(b *ir.Block) bool {
	if len(b.Succs) != 1 || b.Succs[0] == b {
		return false
	}
	for _, v := range b.Values {
		l := c.lives[v.ID]
		if l != nil && len(l.root().spans) > 0 && l.root().slot >= 0 || v.Acts() {
			return false
		}
	}
	at := slices.Index(b.Succs[0].Preds, b)
	for _, p := range b.Succs[0].Phis {
		x, y := c.lives[p.ID], c.lives[p.Args[at].ID]
		if x != nil && (y == nil || p.Args[at].Op == ir.Const || x.root() != y.root()) {
			return false
		}
	}
	return true
}

// target follows jumps through blocks where nothing happens.
func (c *Compiler) target(b *ir.Block) *ir.Block {
	for range 100 {
		if !c.empty(b) || b == c.f.Blocks[0] {
			break
		}
		b = b.Succs[0]
	}
	return b
}

func (c *Compiler) at(b *ir.Block) string { return fmt.Sprintf("%s %d", c.where, b.ID) }

func (c *Compiler) size() int { return (c.frame + 8*len(c.saved) + 15) &^ 15 }

// move is one of several that happen at once.
type move struct {
	to    *life // nil when the value goes to the register out
	out   Reg
	from  Reg // none when it comes from value
	value *ir.Value
}

func (c *Compiler) slotAt(l *life) int {
	return (c.frame-8*c.slots)/8 + l.slot
}

// moves carries out several moves as if all of them read before any writes.
func (c *Compiler) moves(ms []move) {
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
			l := c.lives[m.value.ID]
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
			c.Mov(Reg(to), Reg(from))
		case to < slot:
			c.Ldr(Reg(to), SP, from-slot)
		case from < slot:
			c.Str(Reg(from), SP, to-slot)
		default:
			c.Ldr(17, SP, from-slot)
			c.Str(17, SP, to-slot)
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
			c.Make(m.value, to)
			continue
		}
		r := Reg(17)
		if m.value.Op == ir.Const && m.value.Imm == 0 {
			r = Zero
		} else {
			c.Make(m.value, r)
		}
		c.Str(r, SP, c.slotAt(m.to.root()))
	}
}

// Make computes a value that needs no others.
func (c *Compiler) Make(v *ir.Value, r Reg) {
	if r >= Vector {
		if v.Op == ir.Const && c.Literal(r, uint64(v.Imm)) {
			return
		}
		c.Make(v, 17)
		c.Mov(r, 17)
		return
	}
	switch v.Op {
	case ir.Const:
		c.Load(r, uint64(v.Imm))
	case ir.Data:
		c.Adr(r, c.Data(v.Sym))
	case ir.Code:
		c.Adr(r, "fn "+v.Sym)
	case ir.Slot:
		c.Addi(r, SP, int(v.Imm))
	default:
		panic("cannot make " + v.String())
	}
}

// In gives the register that holds v, which may be the one offered.
func (c *Compiler) In(v *ir.Value, offer Reg) Reg {
	if v.Op == ir.Const && v.Imm == 0 && c.Zero {
		return Zero
	}
	l := c.lives[v.ID]
	if l == nil {
		c.Make(v, offer)
		return offer
	}
	if l = l.root(); l.reg != none {
		if (l.reg >= Vector) != (offer >= Vector) {
			c.Mov(offer, l.reg)
			return offer
		}
		return l.reg
	}
	if l.slot < 0 {
		c.Make(v, offer)
	} else {
		c.Ldr(offer, SP, c.slotAt(l))
	}
	return offer
}

// Out gives the register for the result v, and puts it in its slot after run
// has computed it.
func (c *Compiler) Out(v *ir.Value, run func(d Reg)) {
	l := c.lives[v.ID]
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
	r := Reg(16)
	if l.float {
		r = Scratch
	}
	run(r)
	c.Str(r, SP, c.slotAt(l))
}

// Place gives the register that a value has, if there is one.
func (c *Compiler) Place(v *ir.Value) (Reg, bool) {
	if l := c.lives[v.ID]; l != nil && l.root().reg != none {
		return l.root().reg, true
	}
	return none, false
}

// Slot gives the slot of the frame that a value has, if there is one.
func (c *Compiler) Slot(v *ir.Value) (int, bool) {
	if l := c.lives[v.ID]; l != nil && l.root().reg == none && l.root().slot >= 0 {
		return c.slotAt(l.root()), true
	}
	return 0, false
}

// Fused says that v only decides what the next instruction does, and has no
// register.
func (c *Compiler) Fused(v *ir.Value) bool { return c.fused[v.ID] }

// InFloats says that v is kept in the registers of floats.
func (c *Compiler) InFloats(v *ir.Value) bool { return c.floats[v.ID] }

func (c *Compiler) value(v *ir.Value) {
	if v.Place != nil {
		c.mark(*v.Place)
	}
	switch v.Op {
	case ir.Param, ir.Result, ir.Start, ir.Phi:
	case ir.Const, ir.Data, ir.Slot, ir.Code:
		c.Out(v, func(d Reg) { c.Make(v, d) })
	case ir.Static:
		c.Out(v, func(d Reg) { c.Far(d, c.Static(v.Sym)) })
	case ir.Seed:
		c.Out(v, func(d Reg) { c.Ldr(d, 28, heapSeed+int(v.Imm)) })
	case ir.Over, ir.Eq, ir.Ne, ir.Lt, ir.Le, ir.Ult, ir.Ule, ir.In, ir.FLt, ir.FLe, ir.FNaN:
		if !c.fused[v.ID] {
			c.Value(v)
		}
	case ir.Call:
		if v.Sym == deep {
			c.deep(v)
		} else if v.Sym[0] == '.' {
			c.call(v, v.Sym[1:])
		} else {
			c.call(v, "fn "+v.Sym)
		}
	case ir.Alloc:
		c.call(v, "alloc")
	case ir.Free:
		c.call(v, "free")
	case ir.Digest:
		c.call(v, "digest")
	case ir.Grow:
		c.call(v, "grow")
	case ir.Same:
		if Small(v) {
			c.Value(v)
			break
		}
		c.call(v, "same")
	case ir.Copy:
		if Small(v) || len(v.Args) > 3 {
			c.Value(v)
			break
		}
		c.call(v, "copy")
	default:
		c.Value(v)
	}
}

// call passes the arguments of v in x0 and on, and takes its results from
// there.
func (c *Compiler) call(v *ir.Value, label string) {
	c.Pass(v, func() {
		if v.Op == ir.Grow {
			c.Load(4, uint64(v.Imm))
		}
		c.Bl(label)
		c.site(v)
	})
}

func (c *Compiler) Pass(v *ir.Value, run func()) {
	var ms []move
	for i, a := range v.Given() {
		ms = append(ms, move{out: Reg(i), from: none, value: a})
	}
	c.moves(ms)
	run()
	ms = nil
	for _, r := range c.results[v] {
		if l := c.lives[r.ID]; l != nil {
			ms = append(ms, move{to: l, from: Reg(r.Imm)})
		}
	}
	if l := c.lives[v.ID]; l != nil {
		ms = append(ms, move{to: l, from: 0})
	}
	c.moves(ms)
}

// tail gives the call that b ends with when it can be a jump instead of a call.
func tail(f *ir.Func, b *ir.Block) *ir.Value {
	if f.Coroutine || f.Homes || f.Name == mourns {
		return nil
	}
	var out []*ir.Value
	switch len(b.Succs) {
	case 0:
		out = b.Out
	case 1:
		prev, s := b, b.Succs[0]
		for range 100 {
			if len(s.Values) > 0 || len(s.Phis) > 0 || len(s.Succs) != 1 || s.Succs[0] == s {
				break
			}
			prev, s = s, s.Succs[0]
		}
		if len(s.Succs) != 0 || len(s.Values) != 0 {
			return nil
		}
		out = s.Out
		if len(s.Phis) > 0 {
			at := slices.Index(s.Preds, prev)
			out = slices.Clone(s.Out)
			for i, v := range out {
				if v.Op == ir.Phi && v.Block == s {
					out[i] = v.Args[at]
				}
			}
		}
	default:
		return nil
	}
	var call *ir.Value
	for i := len(b.Values) - 1; i >= 0; i-- {
		if v := b.Values[i]; v.Op != ir.Result {
			call = v
			break
		}
	}
	if call == nil || call.Op != ir.Call || call.Sym[0] == '.' || call.Held != nil || call.Imm != 0 {
		return nil
	}
	for i := len(b.Values) - 1; b.Values[i] != call; i-- {
		if b.Values[i].Args[0] != call {
			return nil
		}
	}
	for i, v := range out {
		if v.Op != ir.Result || v.Args[0] != call || v.Imm != int64(i) {
			return nil
		}
	}
	return call
}

func (c *Compiler) end(b, next *ir.Block, jump *ir.Value) {
	if jump != nil {
		if jump.Place != nil {
			c.mark(*jump.Place)
		}
		var ms []move
		for i, a := range jump.Given() {
			ms = append(ms, move{out: Reg(i), from: none, value: a})
		}
		c.moves(ms)
		c.Keep(c.saved, (c.frame+7)/8, true)
		c.Adjust(c.size())
		to := "fn " + jump.Sym
		if looks(c.f) && looks(c.funcs[jump.Sym]) {
			to += looked
		}
		c.B(to)
		return
	}
	switch len(b.Succs) {
	case 0:
		var ms []move
		for i, v := range b.Out {
			ms = append(ms, move{out: Reg(i), from: none, value: v})
		}
		c.moves(ms)
		c.Keep(c.saved, (c.frame+7)/8, true)
		c.Adjust(c.size())
		c.Ret()
	case 1:
		s := b.Succs[0]
		at := slices.Index(s.Preds, b)
		var ms []move
		for _, p := range s.Phis {
			if l := c.lives[p.ID]; l != nil && !p.State {
				ms = append(ms, move{to: l, from: none, value: p.Args[at]})
			}
		}
		c.moves(ms)
		if s = c.target(s); s != next {
			c.B(c.at(s))
		}
	default:
		yes, no := c.target(b.Succs[0]), c.target(b.Succs[1])
		if !c.fused[b.If.ID] {
			r := c.In(b.If, 16)
			if yes == next {
				c.Cbz(r, c.at(no))
				return
			}
			c.Cbnz(r, c.at(yes))
		} else if v := b.If; (v.Op == ir.Eq || v.Op == ir.Ne) && v.Args[1].Op == ir.Const && v.Args[1].Imm == 0 {
			r := c.In(v.Args[0], 16)
			jump := map[bool]func(Reg, string){true: c.Cbz, false: c.Cbnz}
			if yes == next {
				jump[v.Op == ir.Ne](r, c.at(no))
				return
			}
			jump[v.Op == ir.Eq](r, c.at(yes))
		} else {
			k := c.Compare(v)
			if yes == next {
				c.Bcond(k^1, c.at(no))
				return
			}
			c.Bcond(k, c.at(yes))
		}
		if no != next {
			c.B(c.at(no))
		}
	}
}
