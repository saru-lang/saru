package ir

import (
	"math/bits"
	"math/rand"
	"testing"
)

func TestDivisionByConstants(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for range 20000 {
		d := r.Int63()>>uint(r.Intn(62)) + 1
		n := r.Int63() >> uint(r.Intn(63))
		b := &builder{Func: &Func{}}
		b.begin(b.block())
		x := b.emit(Param, 0)
		for op, want := range map[Op]int64{Div: n / d, Mod: n % d} {
			if got := eval(b.op(op, x, b.num(d)), n); got != want {
				t.Fatalf("%d %s %d gives %d, not %d", n, names[op], d, got, want)
			}
		}
	}
}

// eval computes a value made from one parameter.
func eval(v *Value, param int64) int64 {
	arg := func(i int) int64 { return eval(v.Args[i], param) }
	switch v.Op {
	case Param:
		return param
	case Const:
		return v.Imm
	case High:
		hi, _ := bits.Mul64(uint64(arg(0)), uint64(arg(1)))
		return int64(hi)
	case MulSub:
		return arg(2) - arg(0)*arg(1)
	case AddShl:
		return arg(0) + arg(1)<<uint(v.Imm)
	}
	n, ok := compute(v.Op, arg(0), arg(1))
	if !ok {
		panic(v.String())
	}
	return n
}
