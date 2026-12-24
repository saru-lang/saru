package main

import (
	"slices"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

func main() {
	n := shared.Number()
	xs := make([]int64, 0, n)
	x := uint64(1)
	for range n {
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
