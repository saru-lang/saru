package main

import (
	"fmt"
	"slices"
)

func intern(names []string) uint64 {
	ids := make(map[string]uint32, len(names))
	var sum uint64
	for _, name := range names {
		id, ok := ids[name]
		if !ok {
			id = uint32(len(ids))
			ids[name] = id
		}
		sum += uint64(id)
	}
	return fold(sum, uint64(len(ids)))
}

func lookUp(m map[uint64]uint64, n int) uint64 {
	var sum uint64
	for i := range uint64(n) {
		sum += m[i]
	}
	return sum
}

func makeMap(n int) map[uint64]uint64 {
	m := map[uint64]uint64{}
	for i := range uint64(n) {
		m[i] = mix(i)
	}
	return m
}

func insert(names []string) uint64 {
	m := make(map[string]uint64, len(names))
	for i, name := range names {
		m[name] = uint64(i)
	}
	sum := fold(uint64(len(m)), uint64(len(names[0])))
	for _, name := range names {
		for _, c := range []byte(name) {
			sum = fold(sum, uint64(c))
		}
		sum = absorb(absorb(sum, uint64(len(name))), m[name])
	}
	for i := 0; i < len(names); i += 8 {
		sum = absorb(sum, m[names[i]]^uint64(i))
	}
	return sum
}

func countWords(n int) uint64 {
	words := make([]string, 256)
	for i := range words {
		words[i] = fmt.Sprintf("word%d", i+100)
	}
	counts := map[string]uint64{}
	for i := range n {
		counts[words[i*7&255]]++
	}
	return uint64(len(counts)) ^ counts[words[3]]
}

func fill(times int) uint64 {
	var sum uint64
	for p := range uint64(times) {
		m := map[uint64]uint64{}
		for i := range uint64(4096) {
			m[(i+p)*2654435761] = i
		}
		sum += uint64(len(m)) + m[(p+5)*2654435761]
	}
	return sum
}

func mixed(n int) uint64 {
	keys := make([]uint64, 0, n)
	x := uint64(3)
	for range n {
		x = following(x)
		keys = append(keys, x|1)
	}
	m := map[uint64]uint64{}
	for i, k := range keys {
		m[k] = uint64(i)
	}
	sum := uint64(offset)
	for i := range 2 * n {
		k := keys[i*7%n]
		if i%2 == 1 {
			k ^= 2
		}
		var found uint64
		if v, ok := m[k]; ok {
			found = v + 1
		}
		sum = fold(sum, found)
	}
	return sum
}

func group(names []string, n int) uint64 {
	m := map[string][]uint64{}
	for i := range uint64(n) {
		name := names[mix(i)%uint64(len(names))]
		x := mix(i + 0x9e3779b9)
		xs := append(m[name], x)
		if i&7 == 0 {
			xs[0] += x
		}
		m[name] = xs
	}
	sum := uint64(offset)
	for i, name := range names {
		xs, ok := m[name]
		if !ok {
			continue
		}
		slices.Sort(xs)
		size := uint64(len(xs))
		last := xs[size-1] ^ total(xs)
		sum = fold(sum, uint64(i)^fold(fold(fold(size, xs[0]), xs[size/2]), last))
	}
	return sum
}

func makeSymbols(n int) []string {
	out := make([]string, n)
	for i := range out {
		h := mix(uint64(i) + 777)
		name := fmt.Appendf(nil, "sym_%d", i)
		if h%8 > 0 {
			name = append(name, '_')
		}
		for k := range h % 8 {
			name = append(name, 'a'+byte(h>>(k*4)&15))
		}
		out[i] = string(name)
	}
	return out
}
