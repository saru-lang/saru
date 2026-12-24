package main

import shared "github.com/saru-lang/saru/bench/programs/shared/go"

// A leaf is no node, as a tree without kids takes no memory in Saru either. The
// nodes of a tree lie in one list and go together, so they name each other by
// their places in it, which also leaves nothing for the garbage collector to
// follow.
type node struct{ left, right uint32 }

const leaf = 1<<32 - 1

type tree []node

func (t *tree) build(depth int) uint32 {
	if depth == 0 {
		return leaf
	}
	left := t.build(depth - 1)
	right := t.build(depth - 1)
	*t = append(*t, node{left, right})
	return uint32(len(*t) - 1)
}

func (t tree) count(at uint32) int64 {
	if at == leaf {
		return 1
	}
	return 1 + t.count(t[at].left) + t.count(t[at].right)
}

func main() {
	most := shared.Number()
	lasting := make(tree, 0, 1<<most)
	stays := lasting.build(most)
	var total int64
	for depth := 4; depth <= most; depth += 4 {
		t := make(tree, 0, 1<<depth)
		for range 1 << (most - depth) {
			t = t[:0]
			total += t.count(t.build(depth))
		}
	}
	shared.Answer(total + lasting.count(stays))
}
