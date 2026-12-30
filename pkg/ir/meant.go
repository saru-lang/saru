package ir

import (
	"fmt"
	"math/bits"
)

// A meaning gives every value a number, for some words that the parameters, loads and phis of a
// function could have.
type meaning struct {
	before *meant
	try    uint64
	is     []int64 // by the numbers of the values
	seen   []bool
}

// meant is what the instructions with an effect, the choices and the results of a function get
// before a pass. That a word from elsewhere is below 2^32 was known then, and is still so when
// nothing tells it any more.
type meant struct {
	half, whole []bool
	uses        []wanted
	are         [][]int64 // for each try, by the uses
}

// wanted is a use of a value: by an instruction, by a phi, or as the end of a block.
type wanted struct {
	by *Value
	at *Block
	n  int
}

const tries = 2 // so many words for each value

// meant says what a pass has to leave as it is that only puts numbers together in another way,
// and nil unless the compiler looks for its own mistakes. What it says does not change with what the
// pass does to the values. A value that is changed for one use while another needs it as it was, and
// two instructions that become one with fewer or more bits, both show there.
func (b *builder) meant() *meant {
	if !Careful {
		return nil
	}
	out := &meant{half: b.halves(), whole: b.wholes(), uses: b.wanted()}
	for try := range uint64(tries) {
		m, are := b.meaning(out, try), make([]int64, len(out.uses))
		for i, p := range out.uses {
			are[i] = m.gets(p)
		}
		out.are = append(out.are, are)
	}
	return out
}

func (b *builder) meaning(before *meant, try uint64) *meaning {
	return &meaning{before, try, make([]int64, b.ids+1), make([]bool, b.ids+1)}
}

// holds compares what is so now with what was so before some passes.
func (b *builder) holds(before *meant, passes string) {
	if before == nil {
		return
	}
	whole, there := b.wholes(), make([]bool, b.ids+1)
	for _, x := range b.Blocks {
		for _, vs := range [2][]*Value{x.Phis, x.Values} {
			for _, v := range vs {
				there[v.ID] = true
			}
		}
	}
	for try, are := range before.are {
		m := b.meaning(before, uint64(try))
		for i, p := range before.uses {
			if p.by != nil && !there[p.by.ID] {
				continue
			}
			was, is := are[i], m.gets(p)
			if v := p.by; v != nil && v.Op == Phi && !before.whole[v.ID] && !whole[v.ID] {
				was, is = was&lowHalf, is&lowHalf
			}
			if was != is {
				who := ""
				if p.by != nil {
					who = p.by.String()
				} else {
					who = fmt.Sprintf("the end of block %d", p.at.ID)
				}
				panic(fmt.Errorf("%s: %s changes what %s gets as word %d: it was %#x and is %#x\n%s", b.Name, passes, who, p.n, was, is, b.Func))
			}
		}
	}
}

func (b *builder) wanted() []wanted {
	var out []wanted
	for _, x := range b.Blocks {
		for _, vs := range [2][]*Value{x.Phis, x.Values} {
			for _, v := range vs {
				switch {
				case v.Op != Phi && !v.ordered() || v.Op == Result:
				case v.Op == Store:
					out = append(out, wanted{by: v, n: 0}, wanted{by: v, n: 1})
				default:
					for i, a := range v.Args {
						if !a.State {
							out = append(out, wanted{by: v, n: i})
						}
					}
				}
			}
		}
		if x.If != nil {
			out = append(out, wanted{at: x, n: -1})
		}
		for i := range x.Out {
			out = append(out, wanted{at: x, n: i})
		}
	}
	return out
}

func (m *meaning) gets(p wanted) int64 {
	switch {
	case p.by == nil && p.n < 0:
		return m.of(p.at.If)
	case p.by == nil:
		return m.of(p.at.Out[p.n])
	case p.by.Op == Store && p.n == 1:
		return m.address(p.by, 1)
	case p.by.Op == Store && p.by.Size < 8:
		return m.of(p.by.Args[0]) & (1<<(8*p.by.Size) - 1)
	}
	return m.of(p.by.Args[p.n])
}

func (m *meaning) address(v *Value, at int) int64 {
	n := v.Imm + m.of(v.Args[at])
	if len(v.Args) > at+1 {
		n += m.of(v.Args[at+1]) << uint(v.Shift)
	}
	return n
}

func mixed(h uint64, ns ...uint64) uint64 {
	for _, n := range ns {
		h = (bits.RotateLeft64(h, 27) ^ n) * 0x9E3779B97F4A7C15
		h ^= h >> 32
	}
	return h
}

func (m *meaning) of(v *Value) int64 {
	v = find(v)
	if !m.seen[v.ID] {
		m.is[v.ID], m.seen[v.ID] = m.compute(v), true
	}
	return m.is[v.ID]
}

func (m *meaning) compute(v *Value) int64 {
	// Any word will do that the instruction could give.
	some := func(h uint64) int64 {
		switch {
		case v.Tests():
			return int64(h & 1)
		case v.Op == Load && v.Size > 0 && v.Size < 8:
			return int64(h & (1<<(8*v.Size) - 1))
		case v.Half || m.before.half[v.ID] && (v.Op == Phi || v.Op == Load):
			return int64(h & lowHalf)
		}
		return int64(h)
	}
	if v.ordered() || v.Op == Alloc || v.Op == Slot {
		return some(mixed(m.try, uint64(v.ID)))
	}
	if v.Op == Load {
		h := mixed(m.try, uint64(m.address(v, 0)), uint64(v.Size))
		if v.Mem != nil {
			h = mixed(h, uint64(find(v.Mem).ID))
		}
		return some(h)
	}
	if n, ok := v.worth(m.of); ok {
		return n
	}
	h := mixed(m.try, uint64(v.Op), uint64(v.Imm), uint64(v.Size))
	for _, a := range v.Args {
		h = mixed(h, uint64(m.of(a)))
	}
	for _, c := range []byte(v.Sym) {
		h = mixed(h, uint64(c))
	}
	return some(h)
}

// worth gives what an instruction makes of numbers alone, and false if it is none of that kind or
// one that has no result for these.
func (v *Value) worth(of func(*Value) int64) (int64, bool) {
	arg := func(i int) int64 { return of(v.Args[i]) }
	low := func(n int64) int64 {
		if v.Size == 4 {
			return n & lowHalf
		}
		return n
	}
	turn := func(n int64) int64 {
		if v.Size == 8 {
			return int64(bits.RotateLeft64(uint64(n), -int(v.Imm)))
		}
		return int64(bits.RotateLeft32(uint32(n), -int(v.Imm)))
	}
	switch v.Op {
	case Const:
		return v.Imm, true
	case Neg:
		return -arg(0), true
	case Ror:
		return turn(arg(0)), true
	case XorRor:
		if v.Size == 8 {
			return arg(0) ^ turn(arg(1)), true
		}
		return (arg(0) ^ turn(arg(1))) & lowHalf, true
	case Without:
		return arg(0) &^ arg(1), true
	case Rev:
		return int64(bits.ReverseBytes64(uint64(arg(0))) >> (64 - 8*v.Size)), true
	case Ones:
		return int64(bits.OnesCount64(uint64(arg(0)))), true
	case Low:
		return int64(bits.TrailingZeros64(uint64(arg(0)))), true
	case Clear:
		return int64(bits.LeadingZeros64(uint64(arg(0)))), true
	case Flip:
		return int64(bits.Reverse64(uint64(arg(0)))), true
	case In:
		n := uint64(arg(0))
		return truth(n < 64 && uint64(arg(1))<<(n&63)>>63 == 1), true
	case AddShl:
		return low(arg(0) + arg(1)<<uint(v.Imm)), true
	case MulAdd:
		return low(arg(0)*arg(1) + arg(2)), true
	case MulSub:
		return low(arg(2) - arg(0)*arg(1)), true
	case AddUlt:
		return arg(0) + truth(uint64(arg(1)) < uint64(arg(2))), true
	case AddWith:
		return arg(0) + arg(1) + arg(2), true
	case SubWith:
		return arg(0) - arg(1) - arg(2), true
	case Over:
		s := v.Args[0]
		x, y, in := of(s.Args[0]), of(s.Args[1]), int64(0)
		if len(s.Args) > 2 {
			in = of(s.Args[2])
		}
		if s.Op == Sub || s.Op == SubWith {
			_, out := bits.Sub64(uint64(x), uint64(y), uint64(in))
			return int64(out), true
		}
		_, out := bits.Add64(uint64(x), uint64(y), uint64(in))
		return int64(out), true
	case Select:
		if arg(0) != 0 {
			return arg(1), true
		}
		return arg(2), true
	case High:
		n, _ := bits.Mul64(uint64(arg(0)), uint64(arg(1)))
		return int64(n), true
	}
	if len(v.Args) == 2 {
		if n, ok := compute(v.Op, arg(0), arg(1)); ok {
			return low(n), true
		}
	}
	return 0, false
}
