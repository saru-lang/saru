package ir

import (
	"fmt"
	"slices"
)

// Careful has Optimize look for mistakes in what it made, which takes time. The
// tests want that.
var Careful bool

// sound says what is wrong with the code of a function: it uses a value where
// nothing has made it yet on some way there. That holds for constants too, since
// one can have a register, which holds something else before. A Result stands in the block of
// its call: it is put in its place there, and that is kept for it from its own block on.
func (f *Func) sound() error {
	at := map[*Value]int{} // the flag of each value
	for _, b := range f.Blocks {
		for _, vs := range [][]*Value{b.Phis, b.Values} {
			for _, v := range vs {
				at[v] = len(at)
			}
		}
	}
	size := (len(at) + 63) / 64
	made := map[*Block]flags{} // what each block can count on at its end
	// before leaves in now what a block can count on when it begins.
	before := func(b *Block, now flags) {
		clear(now)
		first := true
		for _, p := range b.Preds {
			from, seen := made[p]
			if !seen {
				continue // it is met later, and may still take values away
			}
			if first {
				copy(now, from)
				first = false
				continue
			}
			for i := range now {
				now[i] &= from[i]
			}
		}
	}
	now := make(flags, size)
	for changed := true; changed; {
		changed = false
		for i, b := range f.Blocks {
			clear(now)
			if i > 0 {
				before(b, now)
			}
			for _, vs := range [][]*Value{b.Phis, b.Values} {
				for _, v := range vs {
					now.set(at[v])
				}
			}
			if old, seen := made[b]; !seen || !slices.Equal(old, now) {
				made[b], changed = slices.Clone(now), true
			}
		}
	}
	for i, b := range f.Blocks {
		if i > 0 && len(b.Preds) == 0 {
			continue // nothing leads here
		}
		clear(now)
		if i > 0 {
			before(b, now)
		}
		has := func(s flags, v *Value) bool {
			i, known := at[v]
			return known && s != nil && s.has(i)
		}
		lacks := func(v *Value, what func() string) error {
			if v = find(v); has(now, v) {
				return nil
			}
			_, elsewhere := at[v]
			return fmt.Errorf("%s, block %d: %s needs v%d (%s), which is not there; made elsewhere: %t", f.Name, b.ID, what(), v.ID, v, elsewhere)
		}
		for _, p := range b.Phis {
			for k, v := range p.Args {
				if v = find(v); !has(made[b.Preds[k]], v) {
					return fmt.Errorf("%s, block %d: phi v%d needs v%d from block %d", f.Name, b.ID, p.ID, v.ID, b.Preds[k].ID)
				}
			}
			now.set(at[p])
		}
		for _, v := range b.Values {
			for _, x := range v.Args {
				if err := lacks(x, func() string { return fmt.Sprintf("v%d", v.ID) }); err != nil {
					return err
				}
			}
			if v.Op == Result && !slices.Contains(b.Values, find(v.Args[0])) {
				return fmt.Errorf("%s, block %d: v%d is a result of v%d, which another block calls", f.Name, b.ID, v.ID, find(v.Args[0]).ID)
			}
			if err := v.halved(); err != nil {
				return fmt.Errorf("%s, block %d: %w", f.Name, b.ID, err)
			}
			now.set(at[v])
		}
		if b.If != nil {
			if err := lacks(b.If, func() string { return "the condition" }); err != nil {
				return err
			}
		}
		for _, v := range b.Out {
			if err := lacks(v, func() string { return "the result" }); err != nil {
				return err
			}
		}
	}
	return nil
}

// halved refuses arithmetic modulo 2^32 of a kind that processors compute on 64 bits, whatever Size
// says, and one that asks for the carry of all 64.
func (v *Value) halved() error {
	if v.Size != 4 {
		return nil
	}
	switch v.Op {
	case Add, Sub, Mul:
		if !v.Carries {
			return nil
		}
	case Or, Xor:
		if v.Args[1].Op != Const { // arm64 takes a mask of 64 bits
			return nil
		}
	case AddShl:
		if v.Imm < 32 {
			return nil
		}
	case MulAdd, MulSub, Ror, XorRor, Rev:
		return nil
	default:
		if v.Op > Xor && v.Op != Shl && v.Op != Shr && v.Op != Asr && v.Op != Neg && v.Op != Without && (v.Op < AddUlt || v.Op > Select) {
			return nil // Size says how it uses memory
		}
	}
	return fmt.Errorf("v%d (%s) has the size of half a register, and is computed on a whole one", v.ID, v)
}

type flags []uint64

func (s flags) set(i int)      { s[i/64] |= 1 << (i % 64) }
func (s flags) has(i int) bool { return s[i/64]>>(i%64)&1 == 1 }
