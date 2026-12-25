package ir

import "math/bits"

// bytes is a set of numbers from -1 to 255, which are what a byte can be and
// the usual sign for none.
type byteSet [257]bool

// isSmall says that v is known to be from -1 to 255.
func isSmall(v *Value) bool {
	if v.Op == Phi && !v.complete() {
		return false
	}
	if v.Op == Phi || v.Op == Select {
		args := v.Args
		if v.Op == Select {
			args = args[1:]
		}
		for _, a := range args {
			if !(a.Op == Const && a.Imm >= -1 && a.Imm < 256 || a.Op == Load && a.Size == 1) {
				return false
			}
		}
		return true
	}
	return isByte(v)
}

// subject finds the x that members finds, and takes less time.
func subject(v *Value) *Value {
	switch v.Op {
	case And, Or:
		if x := subject(v.Args[0]); x != nil && x == subject(v.Args[1]) {
			return x
		}
	case Xor:
		if isConst(v.Args[1], 1) {
			return subject(v.Args[0])
		}
	case Eq, Ne, Lt, Le, Ult, Ule, In:
		at := 0
		if v.Args[0].Op == Const {
			at = 1
		}
		x := v.Args[at]
		if v.Args[1-at].Op != Const {
			return nil
		}
		if x.Op == Add && x.Args[1].Op == Const {
			x = x.Args[0]
		}
		if isSmall(x) {
			return x
		}
	}
	return nil
}

// members finds the x for which v is true, if v is a test of nothing but one
// small number. It also counts the comparisons.
func members(v *Value) (x *Value, s byteSet, tests int) {
	switch v.Op {
	case And, Or:
		x, p, n := members(v.Args[0])
		y, q, m := members(v.Args[1])
		if x == nil || x != y {
			return nil, s, 0
		}
		for i := range s {
			s[i] = v.Op == And && p[i] && q[i] || v.Op == Or && (p[i] || q[i])
		}
		return x, s, n + m
	case Xor:
		if !isConst(v.Args[1], 1) {
			return nil, s, 0
		}
		x, s, n := members(v.Args[0])
		for i := range s {
			s[i] = !s[i]
		}
		return x, s, n
	case Eq, Ne, Lt, Le, Ult, Ule, In:
		at := 0
		if v.Args[0].Op == Const {
			at = 1
		}
		x := v.Args[at]
		if v.Args[1-at].Op != Const {
			return nil, s, 0
		}
		off := int64(0)
		if x.Op == Add && x.Args[1].Op == Const {
			x, off = x.Args[0], x.Args[1].Imm
		}
		if !isSmall(x) {
			return nil, s, 0
		}
		for i := range s {
			args := [2]int64{v.Args[0].Imm, v.Args[1].Imm}
			args[at] = int64(i) - 1 + off
			if v.Op == In {
				s[i] = uint64(args[0]) < 64 && uint64(args[1])<<uint(args[0])>>63 != 0
				continue
			}
			r, _ := compute(v.Op, args[0], args[1])
			s[i] = r != 0
		}
		return x, s, 1
	}
	return nil, s, 0
}

// test says in the shortest way that x is in s.
func (b *builder) test(x *Value, s byteSet) *Value {
	for _, not := range []bool{false, true} {
		low, high, n := -2, -2, 0
		for i, in := range s {
			if in != not {
				if n++; n == 1 {
					low = i - 1
				}
				high = i - 1
			}
		}
		var v *Value
		switch {
		case n == 0:
			v = b.num(0)
		case n == 1:
			v = b.op(Eq, x, b.num(int64(low)))
		case low < 0:
			continue
		case high-low == n-1:
			v = b.op(Ule, b.op(Sub, x, b.num(int64(low))), b.num(int64(high-low)))
		case high-low < 64:
			if high < 64 {
				low = 0
			}
			mask := uint64(0)
			for i, in := range s {
				if in != not {
					mask |= 1 << uint(i-1-low)
				}
			}
			v = b.emit(In, 0, b.op(Sub, x, b.num(int64(low))), b.num(int64(bits.Reverse64(mask))))
		default:
			continue
		}
		if not {
			return b.not(v)
		}
		return v
	}
	return nil
}

// sets replaces tests that compare one byte several times.
func (b *builder) sets() {
	if b.skips("sets") {
		return
	}
	b.sweep()
	for _, x := range b.Blocks {
		inner := map[*Value]bool{}
		for _, v := range x.Values {
			if v.Op == And || v.Op == Or || v.Op == Xor {
				if y := subject(v); y != nil {
					inner[v.Args[0]], inner[v.Args[1]] = v.Args[0].uses == 1, v.Args[1].uses == 1
				}
			}
		}
		old := x.Values
		x.Values = nil
		b.cur = x
		for _, v := range old {
			x.Values = append(x.Values, v)
			if v.Op != And && v.Op != Or || inner[v] {
				continue
			}
			resolve(v)
			if y, s, n := members(v); n > 2 {
				if r := b.test(y, s); r != nil {
					v.same = r
				}
			}
		}
	}
	b.rewrite()
}
