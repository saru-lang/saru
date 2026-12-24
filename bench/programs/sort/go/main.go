package main

import (
	"slices"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

func main() {
	var xs []int64
	x := uint64(1)
	for range shared.Number() {
		x = shared.Following(x)
		xs = append(xs, int64(x>>24))
	}
	slices.Sort(xs)
	var h uint64
	for _, x := range xs {
		h = h*31 + uint64(x)
	}
	shared.Answer(int64(h >> 1))
}
