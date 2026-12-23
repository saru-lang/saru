package ir

import "slices"

const lowHalf = 1<<32 - 1

// narrow does arithmetic modulo 2^32 in half registers, where the remainder
// takes no instruction, and finds the rotations among it.
func (b *builder) narrow() {
	half := b.halves()
	b.sweep()
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			if v.Op != And || !isConst(v.Args[1], lowHalf) {
				continue
			}
			p := unmasked(v.Args[0])
			if half[p] {
				v.same = p
				continue
			}
			p = low(p)
			switch p.Op {
			case Or, Xor, Add:
				if y, n := rotated(p, half); y != nil {
					v.Op, v.Args, v.Imm = Ror, []*Value{y}, n
					continue
				}
				if p.Op != Add && p.Args[1].Op == Const {
					continue
				}
			case Sub, Mul:
			default:
				continue
			}
			v.Op, v.Args, v.Size = p.Op, []*Value{low(p.Args[0]), low(p.Args[1])}, 4
		}
	}
	b.rewrite()
	b.sweep()
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			if (v.Op == Or || v.Op == Add) && v.Size == 0 {
				if y, n := turned(v); y != nil {
					v.Op, v.Args, v.Imm, v.Size = Ror, []*Value{y}, n, 8
				}
			}
			if v.Op == And && v.Args[1].Op != Const {
				for i, y := range v.Args {
					n := y
					if y.Op == Xor && isConst(y.Args[1], -1) || y.Op == Sub && isConst(y.Args[0], -1) {
						n = y.Args[len(y.Args)-1]
						if y.Op == Xor {
							n = y.Args[0]
						}
					} else if n = inverted(y); n == nil || !half[n] || !half[v.Args[1-i]] {
						continue
					}
					v.Op, v.Args = Without, []*Value{v.Args[1-i], n}
					break
				}
			}
			if v.Op == Xor && v.Args[1].Op != Const {
				for i, y := range v.Args {
					if y.Op == Ror && y.uses == 1 && v.Args[1-i].Op != Const {
						if y.Size == 8 || half[v.Args[1-i]] {
							v.Op, v.Args, v.Imm, v.Size = XorRor, []*Value{v.Args[1-i], y.Args[0]}, y.Imm, y.Size
						}
						break
					}
				}
			}
		}
	}
	b.sweep()
}

func unmasked(v *Value) *Value {
	for v.Op == And && isConst(v.Args[1], lowHalf) {
		v = v.Args[0]
	}
	return v
}

// low drops what changes only the upper half of v.
func low(v *Value) *Value {
	v = unmasked(v)
	switch v.Op {
	case Add, Sub, Mul, Or, Xor:
		if v.uses == 1 && v.Size == 0 {
			for i, a := range v.Args {
				v.Args[i] = low(a)
			}
		}
	}
	return v
}

// rotated recognizes y >> n | y << 32 - n for a y without an upper half.
func rotated(v *Value, half map[*Value]bool) (y *Value, n int64) {
	for i, p := range v.Args {
		q := v.Args[1-i]
		if p.Op == Shr && q.Op == Shl && p.Args[1].Op == Const && q.Args[1].Op == Const &&
			p.Args[1].Imm+q.Args[1].Imm == 32 && (p.Args[0] == q.Args[0] || unmasked(p.Args[0]) == q.Args[0]) && half[p.Args[0]] {
			return p.Args[0], p.Args[1].Imm
		}
	}
	return nil, 0
}

// turned recognizes y >> n | y << 64 - n.
func turned(v *Value) (y *Value, n int64) {
	for i, p := range v.Args {
		q := v.Args[1-i]
		if p.Op == Shr && q.Op == Shl && p.Args[1].Op == Const && q.Args[1].Op == Const &&
			p.Args[1].Imm+q.Args[1].Imm == 64 && p.Args[0] == q.Args[0] {
			return p.Args[0], p.Args[1].Imm
		}
	}
	return nil, 0
}

// inverted gives y if v is y with every bit of its lower half turned.
func inverted(v *Value) *Value {
	if v.Op == Sub && isConst(v.Args[0], lowHalf) {
		return v.Args[1]
	}
	if v.Op == Xor && isConst(v.Args[1], lowHalf) {
		return v.Args[0]
	}
	return nil
}

// halves finds the values that are below 2^32. It takes all for such that may
// be until it meets one that is not.
func (b *builder) halves() map[*Value]bool {
	half := map[*Value]bool{}
	for _, x := range b.Blocks {
		for _, v := range append(x.Phis[:len(x.Phis):len(x.Phis)], x.Values...) {
			half[v] = !v.State && !v.Float()
		}
	}
	is := func(v *Value) bool {
		switch v.Op {
		case Const:
			return uint64(v.Imm) <= lowHalf
		case Param, Result, Load:
			return v.Half || v.Op == Load && v.Size <= 4
		case And:
			return half[v.Args[0]] || half[v.Args[1]]
		case Or, Xor, Phi:
			for _, a := range v.Args {
				if !half[a] {
					return false
				}
			}
			return true
		case Select:
			return half[v.Args[1]] && half[v.Args[2]]
		case Shr:
			return half[v.Args[0]] || v.Args[1].Op == Const && v.Args[1].Imm >= 32
		case Ror, XorRor:
			return v.Size != 8
		case Without:
			return half[v.Args[0]]
		case Rev:
			return v.Size <= 4
		}
		return v.Size == 4 && v.Op >= Add && v.Op <= Xor || v.Tests()
	}
	for more := true; more; {
		more = false
		for _, x := range b.Blocks {
			for _, v := range append(x.Phis[:len(x.Phis):len(x.Phis)], x.Values...) {
				if half[v] && !is(v) {
					half[v], more = false, true
				}
			}
		}
	}
	return half
}

// gather reads numbers that are put together from bytes in one go.
func (b *builder) gather() {
	b.sweep()
	for _, x := range b.Blocks {
		order := map[*Value]int{}
		for i, v := range x.Values {
			order[v] = i
		}
		inner := map[*Value]bool{}
		for i := len(x.Values) - 1; i >= 0; i-- {
			v := x.Values[i]
			if v.Op != Add && v.Op != Or || v.Size != 0 || inner[v] {
				continue
			}
			var parts []*Value
			var split func(w *Value)
			split = func(w *Value) {
				if w == v || (w.Op == Add || w.Op == Or) && w.uses == 1 && w.Block == x && w.Size == 0 {
					inner[w] = true
					split(w.Args[0])
					split(w.Args[1])
					return
				}
				parts = append(parts, w)
			}
			split(v)
			if n := len(parts); n != 2 && n != 4 && n != 8 {
				continue
			}
			b.gathered(v, parts, order)
		}
	}
	b.rewrite()
	b.sweep()
}

func (b *builder) gathered(v *Value, parts []*Value, order map[*Value]int) {
	n := len(parts)
	loads := make([]*Value, n) // by the byte of the number that they give
	for _, p := range parts {
		at := int64(0)
		if p.Op == Shl && p.Args[1].Op == Const && p.uses == 1 {
			p, at = p.Args[0], p.Args[1].Imm
		}
		_, here := order[p]
		if !here || p.Op != Load || p.Size != 1 || p.uses != 1 || at%8 != 0 || at/8 >= int64(n) || loads[at/8] != nil {
			return
		}
		loads[at/8] = p
	}
	base, first := address(loads[0])
	last := loads[0]
	up, down := true, true
	for i, p := range loads {
		terms, off := address(p)
		if p.Mem != loads[0].Mem || !slices.Equal(terms, base) {
			return
		}
		up, down = up && off == first+int64(i), down && off == first-int64(i)
		if order[p] > order[last] {
			last = p
		}
	}
	low := loads[0]
	if down {
		low = loads[n-1]
	} else if !up {
		return
	}
	last.Args, last.Imm, last.Size = []*Value{low.Args[0]}, low.Imm, n
	if up {
		v.same = last
		return
	}
	v.Op, v.Args, v.Size = Rev, []*Value{last}, n
}

// address splits the address that v loads from into terms and a distance.
func address(v *Value) (terms []*Value, off int64) {
	off = v.Imm
	var split func(a *Value)
	split = func(a *Value) {
		switch a.Op {
		case Add:
			split(a.Args[0])
			split(a.Args[1])
		case Const:
			off += a.Imm
		default:
			terms = append(terms, a)
		}
	}
	split(v.Args[0])
	slices.SortFunc(terms, func(p, q *Value) int { return p.ID - q.ID })
	return terms, off
}
