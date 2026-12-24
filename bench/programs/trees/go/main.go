package main

import shared "github.com/saru-lang/saru/bench/programs/shared/go"

// A leaf is no node, as a tree without kids takes no memory in Saru either.
type tree struct{ left, right *tree }

func build(depth int) *tree {
	if depth == 0 {
		return nil
	}
	return &tree{build(depth - 1), build(depth - 1)}
}

func (t *tree) count() int64 {
	if t == nil {
		return 1
	}
	return 1 + t.left.count() + t.right.count()
}

func main() {
	most := shared.Number()
	stays := build(most)
	var total int64
	for depth := 4; depth <= most; depth += 4 {
		for range 1 << (most - depth) {
			total += build(depth).count()
		}
	}
	shared.Answer(total + stays.count())
}
