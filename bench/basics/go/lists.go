package main

import (
	"bytes"
	"fmt"
	"math/bits"
	"slices"
)

func total(xs []uint64) uint64 {
	var sum uint64
	for _, x := range xs {
		sum += x
	}
	return sum
}

func equal(a, b []byte) uint64 {
	if bytes.Equal(a, b) {
		return fold(1, uint64(len(a)))
	}
	return 0
}

type node struct{ a, b, c, d uint64 }

func arena(n int) uint64 {
	nodes := make([]node, 0, n)
	for i := range uint64(n) {
		nodes = append(nodes, node{i, mix(i), i + 1, mix(i + 1)})
	}
	sum := fold(uint64(len(nodes)-1), uint64(len(nodes)))
	for _, n := range nodes {
		sum = absorb(absorb(absorb(absorb(sum, n.a), n.b), n.c), n.d)
	}
	return sum
}

func both(a, b []uint64) uint64 {
	c := slices.Clone(a)
	for i := range c {
		c[i] &= b[i]
	}
	ones := 0
	for _, x := range c {
		ones += bits.OnesCount64(x)
	}
	return uint64(ones)
}

func makeBits(n int, from uint64) []uint64 {
	out := make([]uint64, (n+63)/64)
	for i := range n {
		if mix(uint64(i)+from)&1 == 0 {
			out[i/64] |= 1 << (i % 64)
		}
	}
	return out
}

func sortTexts(times int) uint64 {
	base := make([]string, 256)
	for i := range base {
		base[i] = fmt.Sprintf("key_%d", i*2654435761%1000003+1000000)
	}
	var sum uint64
	for range times {
		sorted := slices.Clone(base)
		slices.Sort(sorted)
		var part uint64
		for i, s := range sorted {
			for _, c := range []byte(s) {
				part = part*31 + uint64(c)
			}
			if i+1 < len(sorted) && sorted[i+1] < s {
				part += uint64(i) + 1
			}
		}
		sum += part
	}
	return sum
}

func sortNumbers(times int) uint64 {
	var sum uint64
	for p := range times {
		xs := make([]uint64, 0, 4096)
		for i := range 4096 {
			xs = append(xs, mix(uint64(p<<12|i)))
		}
		slices.Sort(xs)
		var part uint64
		for i, x := range xs {
			part = part*31 + x
			if i+1 < len(xs) && xs[i+1] < x {
				part += uint64(i) + 1
			}
		}
		sum += part
	}
	return sum
}

func pushBytes(n int) uint64 {
	var out []byte
	for i := range n {
		out = append(out, byte(i))
	}
	return uint64(len(out)) ^ uint64(out[n/2])
}

func replace(n int) uint64 {
	xs := make([]uint64, 4096)
	for i := range n {
		xs[i*7&4095] = uint64(i)
	}
	return xs[0] ^ xs[4095]
}

func pushPop(n int) uint64 {
	var xs []uint64
	for i := range n {
		xs = append(xs, uint64(i))
	}
	var sum uint64
	for range n {
		sum += xs[len(xs)-1]
		xs = xs[:len(xs)-1]
	}
	return sum
}

func push(n int) uint64 {
	var xs []uint64
	for i := range n {
		xs = append(xs, uint64(i))
	}
	return uint64(len(xs)) ^ xs[len(xs)-1]
}

func chain(xs []uint64, least uint64) uint64 {
	sum := uint64(offset)
	for _, x := range xs {
		if x&0xffff >= least {
			sum = fold(sum, x*0x9e3779b97f4a7c15^0xbf58476d1ce4e5b9)
		}
	}
	return sum
}

func makeChained(n int) []uint64 {
	out := make([]uint64, n)
	for i := range out {
		out[i] = mix(uint64(i) + 0x517cc1b7)
	}
	return out
}
