package ir

import "slices"

const lowHalf = 1<<32 - 1

// narrow does arithmetic modulo 2^32 in half registers, where the remainder
// takes no instruction, and finds the rotations among it.
//
// It changes a value in place only if nobody needs its upper half. All others
// stay the numbers that they were, so what halves says of them stays true.
func (b *builder) narrow() {
	if b.skips("narrow") {
		return
	}
	half := b.halves()
	masks := func(yield func(v *Value) bool) {
		for _, x := range b.Blocks {
			for _, v := range x.Values {
				if v.Op == And && isConst(v.Args[1], lowHalf) && !yield(v) {
					return
				}
			}
		}
	}
	// Who asks for the lower half of a value that has no other needs all of it from here on.
	for v := range masks {
		if half[v.Args[0].ID] {
			v.same = v.Args[0]
		}
	}
	b.rewrite()
	b.sweep()
	whole := b.wholes()
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			if half[v.ID] = half[v.ID] && whole[v.ID]; whole[v.ID] || v.Size != 0 {
				continue
			}
			if y, n := rotated(v, half); y != nil {
				v.Op, v.Args, v.Imm, half[v.ID] = Ror, []*Value{y}, n, true
			}
		}
	}
	for v := range masks {
		p := unmasked(v.Args[0])
		switch {
		case !whole[v.ID] || half[p.ID]:
			v.same = p
		case p.Size != 0:
		case !whole[p.ID]:
			if p.narrows() {
				p.Size, half[p.ID], v.same = 4, true, p
			}
		default:
			if y, n := rotated(p, half); y != nil {
				v.Op, v.Args, v.Imm = Ror, []*Value{y}, n
			} else if p.narrows() {
				v.Op, v.Args, v.Imm, v.Size = p.Op, []*Value{unmasked(p.Args[0]), unmasked(p.Args[1])}, p.Imm, 4
			}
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
			// Here the upper half of the result may be another one than the instruction says.
			free := !whole[v.ID] || v.Size == 4
			if v.Op == And && v.Args[1].Op != Const {
				for i, y := range v.Args {
					n := y
					if y.Op == Xor && isConst(y.Args[1], -1) || y.Op == Sub && isConst(y.Args[0], -1) {
						if y.Size == 4 && !free && !half[v.Args[1-i].ID] {
							continue // it drops the upper half of the other too
						}
						n = y.Args[len(y.Args)-1]
						if y.Op == Xor {
							n = y.Args[0]
						}
					} else if n = inverted(y); n == nil || !free && (!half[n.ID] || !half[v.Args[1-i].ID]) {
						continue
					}
					v.Op, v.Args = Without, []*Value{v.Args[1-i], n}
					break
				}
			}
			if v.Op == Xor && v.Args[1].Op != Const {
				for i, y := range v.Args {
					if y.Op == Ror && y.uses == 1 && v.Args[1-i].Op != Const {
						// The result has as many bits as what is turned.
						if y.Size == 8 && v.Size == 0 || y.Size != 8 && (free || half[v.Args[1-i].ID]) {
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

// narrows says that processors have v as an operation on half registers. For arm64 a
// constant of Or and Xor has all 64 bits.
func (v *Value) narrows() bool {
	switch v.Op {
	case Add, Sub, Mul:
		return true
	case AddShl:
		return v.Imm < 32
	case Or, Xor:
		return unmasked(v.Args[1]).Op != Const
	}
	return false
}

// wholes finds the values of which someone needs the upper half. Of any other
// it does not matter what stands there.
func (b *builder) wholes() []bool {
	whole := make([]bool, b.ids+1)
	var todo []*Value
	need := func(v *Value) {
		if !whole[v.ID] {
			whole[v.ID] = true
			todo = append(todo, v)
		}
	}
	for _, x := range b.Blocks {
		for _, v := range append(x.Phis[:len(x.Phis):len(x.Phis)], x.Values...) {
			for i, a := range v.Args {
				if !v.passes(i) && !(v.Op == And && a != v.Args[1] && isBelow(v.Args[1])) && !(v.Op == Store && i == 0 && v.Size <= 4) {
					need(a)
				}
			}
		}
		for _, v := range x.Out {
			need(v)
		}
		if x.If != nil {
			need(x.If)
		}
	}
	for len(todo) > 0 {
		v := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		for i, a := range v.Args {
			if v.passes(i) && v.Size != 4 {
				need(a)
			}
		}
	}
	return whole
}

// isBelow says that v is a constant below 2^32.
func isBelow(v *Value) bool { return v.Op == Const && uint64(v.Imm) <= lowHalf }

// passes says that the lower half of v takes no more than the lower half of
// argument i.
func (v *Value) passes(i int) bool {
	switch v.Op {
	case And:
		return !isBelow(v.Args[1])
	case Add, Sub, Mul, Or, Xor, Neg, Without, AddShl, MulAdd, MulSub, Phi:
		return true
	case XorRor:
		return i == 0
	case Shl:
		return i == 0 && v.Args[1].Op == Const
	case Select:
		return i > 0
	}
	return false
}

func unmasked(v *Value) *Value {
	for v = find(v); v.Op == And && isConst(v.Args[1], lowHalf); {
		v = find(v.Args[0])
	}
	return v
}

// rotated recognizes y >> n | y << 32 - n for a y without an upper half.
func rotated(v *Value, half []bool) (y *Value, n int64) {
	if v.Op != Or && v.Op != Xor && v.Op != Add {
		return nil, 0
	}
	for i, p := range v.Args {
		p, q := unmasked(p), unmasked(v.Args[1-i])
		if p.Op == Shr && q.Op == Shl && p.Args[1].Op == Const && q.Args[1].Op == Const &&
			p.Args[1].Imm+q.Args[1].Imm == 32 && unmasked(p.Args[0]) == unmasked(q.Args[0]) && half[find(p.Args[0]).ID] {
			return find(p.Args[0]), p.Args[1].Imm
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
func (b *builder) halves() []bool {
	half := make([]bool, b.ids+1)
	for _, x := range b.Blocks {
		for _, v := range append(x.Phis[:len(x.Phis):len(x.Phis)], x.Values...) {
			half[v.ID] = !v.State && !v.Float()
		}
	}
	is := func(v *Value) bool {
		switch v.Op {
		case Const:
			return uint64(v.Imm) <= lowHalf
		case Param, Result, Load:
			return v.Half || v.Op == Load && v.Size <= 4
		case And:
			return half[v.Args[0].ID] || half[v.Args[1].ID]
		case Or, Xor, Phi:
			for _, a := range v.Args {
				if !half[a.ID] {
					return false
				}
			}
			return true
		case Select:
			return half[v.Args[1].ID] && half[v.Args[2].ID]
		case Shr:
			return half[v.Args[0].ID] || v.Args[1].Op == Const && v.Args[1].Imm >= 32
		case Ror, XorRor:
			return v.Size != 8
		case Without:
			return half[v.Args[0].ID]
		case Rev:
			return v.Size <= 4
		}
		return v.Size == 4 && (v.Op >= Add && v.Op <= Xor || v.Op >= AddShl && v.Op <= MulSub) || v.Tests()
	}
	for more := true; more; {
		more = false
		for _, x := range b.Blocks {
			for _, v := range append(x.Phis[:len(x.Phis):len(x.Phis)], x.Values...) {
				if half[v.ID] && !is(v) {
					half[v.ID], more = false, true
				}
			}
		}
	}
	return half
}

// gather reads numbers that are put together from bytes in one go.
func (b *builder) gather() {
	if b.skips("gather") {
		return
	}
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
			if all := gathered(v, parts, order); all != nil {
				all.ID, all.Block, all.Place = b.id(), x, v.Place
				at := 0
				for _, a := range parts {
					at = max(at, order[byteLoad(a)]+1)
				}
				x.Values = slices.Insert(x.Values, at, all)
				for k := at; k < len(x.Values); k++ {
					order[x.Values[k]] = k
				}
				i++
			}
		}
	}
	b.rewrite()
	b.sweep()
}

// byteLoad gives the load of a byte that may be shifted.
func byteLoad(v *Value) *Value {
	if v.Op == Shl && v.Args[1].Op == Const {
		v = v.Args[0]
	}
	return v
}

// gathered makes the one load that gives all parts of v, if they are bytes that
// lie side by side. Others may need some of these bytes too, so their loads stay.
func gathered(v *Value, parts []*Value, order map[*Value]int) *Value {
	n := len(parts)
	loads := make([]*Value, n) // by the byte of the number that they give
	for _, q := range parts {
		p, at := byteLoad(q), int64(0)
		if p != q {
			at = q.Args[1].Imm
		}
		_, here := order[p]
		if !here || p.Op != Load || p.Size != 1 || at%8 != 0 || at/8 >= int64(n) || loads[at/8] != nil {
			return nil
		}
		loads[at/8] = p
	}
	base, first := address(loads[0], 0)
	up, down := true, true
	for i, p := range loads {
		terms, off := address(p, 0)
		if p.Mem != loads[0].Mem || !slices.Equal(terms, base) {
			return nil
		}
		up, down = up && off == first+int64(i), down && off == first-int64(i)
	}
	low := loads[0]
	if down {
		low = loads[n-1]
	} else if !up {
		return nil
	}
	all := &Value{Op: Load, Args: []*Value{low.Args[0]}, Imm: low.Imm, Size: n, Mem: low.Mem}
	if up {
		v.same = all
	} else {
		v.Op, v.Args, v.Size = Rev, []*Value{all}, n
	}
	return all
}

// address splits an address, which is argument at of v, into terms and a
// distance.
func address(v *Value, at int) (terms []*Value, off int64) {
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
	split(v.Args[at])
	slices.SortFunc(terms, func(p, q *Value) int { return p.ID - q.ID })
	return terms, off
}

// scatter writes the bytes of a number in one go when they lie side by side.
func (b *builder) scatter() {
	if b.skips("scatter") {
		return
	}
	b.sweep()
	for _, x := range b.Blocks {
		b.cur = x
		old := x.Values
		x.Values = nil
		var run []*Value
		flush := func() {
			for len(run) > 0 {
				n := 8
				for n > 1 && !b.scattered(run, n) {
					n /= 2
				}
				run = run[n:]
			}
		}
		for _, v := range old {
			// Between the stores there is nothing that looks at memory.
			single := v.Op == Store && v.Size == 1 && len(v.Args) == 2
			if !single && (v.Acts() || v.ordered() || v.Op == Load || v.Mem != nil) {
				flush()
			}
			x.Values = append(x.Values, v)
			if single {
				run = append(run, v)
			}
		}
		flush()
	}
	b.cur = nil
	b.rewrite()
	b.sweep()
}

// byteOf says that a byte that is stored is the one of w that begins at bit.
func byteOf(v *Value) (w *Value, bit int64) {
	for {
		switch {
		case v.Op == And && v.Args[1].Op == Const && v.Args[1].Imm&(0xff<<uint(bit)) == 0xff<<uint(bit) && bit <= 48:
			v = v.Args[0]
		case v.Op == Shr && v.Size == 0 && v.Args[1].Op == Const && v.Args[1].Imm%8 == 0 && bit+v.Args[1].Imm < 64:
			v, bit = v.Args[0], bit+v.Args[1].Imm
		default:
			return v, bit
		}
	}
}

// scattered joins the first n stores of run into one, if it can.
func (b *builder) scattered(run []*Value, n int) bool {
	if len(run) < n {
		return false
	}
	base, first := address(run[0], 1)
	of, bit := byteOf(run[0].Args[0])
	known := uint64(0)
	up, down, fixed := true, true, true
	for i, v := range run[:n] {
		terms, off := address(v, 1)
		if !slices.Equal(terms, base) || off != first+int64(i) {
			return false
		}
		if v.Args[0].Op == Const {
			known |= uint64(v.Args[0].Imm&0xff) << uint(8*i)
		} else {
			fixed = false
		}
		w, at := byteOf(v.Args[0])
		up = up && w == of && at == bit+int64(8*i)
		down = down && w == of && at == bit-int64(8*i)
	}
	if run[0].Imm%int64(n) != 0 || !fixed && !up && !down {
		return false
	}
	// The last one becomes the store of all, and what it needs goes before it.
	last := run[n-1]
	at := slices.Index(b.cur.Values, last)
	rest := slices.Clone(b.cur.Values[at:])
	b.cur.Values = b.cur.Values[:at]
	x := of
	switch {
	case fixed:
		x = b.num(int64(known))
	case !up:
		bit -= int64(8 * (n - 1))
		fallthrough
	default:
		if bit > 0 {
			x = b.emit(Shr, 0, of, b.num(bit))
		}
		if !up {
			x = b.emit(Rev, 0, x)
			x.Size = n
		}
	}
	last.Args, last.Imm, last.Size = []*Value{x, run[0].Args[1]}, run[0].Imm, n
	b.cur.Values = append(b.cur.Values, rest...)
	for _, v := range run[:n-1] {
		v.same = last
	}
	return true
}
