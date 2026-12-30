package ir

import (
	"fmt"
	"math/bits"
)

// wide does what the instructions with a Lane do, one round after the other. All that is read
// for the rounds of a Map or a Weave is read before any of them writes, as so many run at once.
func (r *run) wide(v *Value) {
	t := r.of(v.Args[0])
	first := 1 + int(v.Imm)
	at := func(i int, round, size int64) int64 { return r.of(v.Args[first+i]) + round*size }
	if v.Op == Decimal {
		n := int64(0)
		if t < 0 || t > 16 {
			panic(wrong("a number has too many digits"))
		}
		for i := range t {
			b, _ := r.read(r.of(v.Args[1]) + i)
			n = 10*n + int64(b)
		}
		r.gives(v, n)
		return
	}
	size := uint(8) // bits
	if v.Op == Map || v.Op == Weave {
		size <<= uint(v.Shift)
	}
	param := func(i int) uint64 { return uint64(r.of(v.Args[first+v.Size+i])) }
	reads := func(all *Lane, base int) int64 {
		n := int64(size / 8)
		for x := all; x != nil && size == 64; x = x.More {
			if m := x.Reads(base); m > 0 {
				n = int64(m)
			}
		}
		return n
	}
	var sizes []int64
	for i := range v.Size {
		sizes = append(sizes, reads(v.Lane, i))
	}
	each := func(x *Lane, round int64) uint64 {
		r.steps++
		return x.round(size, round, func(i int) uint64 {
			return uint64(r.load(at(i, round, sizes[i]), int(sizes[i]), number))
		}, param)
	}
	switch v.Op {
	case Scan:
		n := int64(0)
		for n < t && each(v.Lane, n) != 0 {
			n++
		}
		r.gives(v, n)
	case Mask:
		n, all := uint64(0), min(max(t, 0), 64)
		for i := range all {
			if each(v.Lane, i) != 0 {
				n |= 1 << uint(i)
			}
		}
		if n != 0 { // others behind the first may be said to be true
			n |= ^uint64(0) << uint(bits.TrailingZeros64(n)) & (^uint64(0) >> uint(64-all))
		}
		r.gives(v, int64(n))
	case Fold:
		one, two := r.of(v.Args[1]), int64(0)
		if v.Shift != 0 {
			two = r.of(v.Args[2])
		}
		for i := range max(t, 0) {
			one += int64(each(v.Lane, i))
			two += one
		}
		r.several(v, one, two)
	case Map, Weave:
		type write struct {
			at   int64
			size int
			n    uint64
		}
		var writes []write
		var sums []int64
		k := 0
		for x := v.Lane; x != nil; x = x.More {
			to := r.of(v.Args[1+k])
			k++
			if x.Into != Store && x.Into != None {
				for i := range max(t, 0) {
					to = join(x.Into, to, int64(each(x, i)))
				}
				sums = append(sums, to)
				continue
			}
			bytes := int64(x.Size)
			if bytes == 0 {
				bytes = int64(size / 8)
			}
			for i := range max(t, 0) {
				writes = append(writes, write{to + i*bytes, int(bytes), each(x, i)})
			}
		}
		for _, w := range writes {
			r.store(w.at, w.size, int64(w.n))
		}
		if v.Op == Weave {
			r.several(v, sums...)
		}
	}
}

// several keeps the results of an instruction behind those of the others.
func (r *run) several(v *Value, all ...int64) {
	r.gives(v, int64(len(r.are)))
	r.are = append(r.are, all...)
}

func join(op Op, x, y int64) int64 {
	switch op {
	case Add, Sub, And, Or, Xor:
		n, _ := compute(op, x, y)
		return n
	case FAdd, FSub:
		n, _ := floats(op, x, y, 0)
		return n
	case Lt:
		return max(x, y)
	case Le:
		return min(x, y)
	case Ult:
		return int64(max(uint64(x), uint64(y)))
	case Ule:
		return int64(min(uint64(x), uint64(y)))
	}
	panic(wrong(fmt.Sprintf("nothing is joined by %s", names[op])))
}

// round gives what a Lane computes in one round, on elements of so many bits.
func (x *Lane) round(size uint, n int64, load func(int) uint64, param func(int) uint64) uint64 {
	all := ^uint64(0) >> (64 - size)
	is := func(b bool) uint64 { return uint64(-truth(b)) & all }
	switch x.Op {
	case Load:
		return load(x.N) & all
	case Param:
		return param(x.N) & all
	case Const:
		return uint64(x.N) & all
	case Round:
		return uint64(n) & all
	}
	p := x.X.round(size, n, load, param)
	switch x.Op {
	case In:
		return is(p < 128 && x.Table[p&15]>>(p>>4)&1 == 1)
	case Shl:
		return p << uint(x.N) & all
	case Shr:
		return p >> uint(x.N)
	case Ones:
		return uint64(bits.OnesCount64(p))
	}
	if x.Y == nil {
		switch x.Op {
		case Xor:
			return ^p & all
		case FOf:
			if x.N == 1 && p >= 1<<52 {
				panic(wrong(fmt.Sprintf("%d is said to be small", p)))
			}
		}
		if f, ok := floats(x.Op, int64(p), 0, 0); ok {
			return uint64(f)
		}
		panic(wrong(fmt.Sprintf("no Lane does %s", names[x.Op])))
	}
	q := x.Y.round(size, n, load, param)
	switch x.Op {
	case Select:
		return p&q | ^p&x.Z.round(size, n, load, param)
	case FMA:
		f, _ := floats(FMA, int64(p), int64(q), int64(x.Z.round(size, n, load, param)))
		return uint64(f)
	case FLt, FLe:
		f, _ := floats(x.Op, int64(p), int64(q), 0)
		return is(f == 1)
	case Lt, Le:
		up := 64 - size
		p, q = uint64(int64(p<<up)>>up), uint64(int64(q<<up)>>up)
	case Mul:
		if size == 64 && (x.N > 0 && (p|q)>>32 != 0 || x.N == 2 && p*q>>32 != 0) {
			panic(wrong(fmt.Sprintf("%d and %d are said to be small", p, q)))
		}
	}
	if f, ok := floats(x.Op, int64(p), int64(q), 0); ok {
		return uint64(f)
	}
	r, ok := compute(x.Op, int64(p), int64(q))
	if !ok {
		panic(wrong(fmt.Sprintf("no Lane does %s", names[x.Op])))
	}
	if x.Op >= Eq && x.Op <= Ule {
		return is(r == 1)
	}
	return uint64(r) & all
}
