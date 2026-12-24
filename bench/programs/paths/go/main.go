package main

import (
	"math"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

const roads = 4

type road struct{ to, length uint32 }
type stop struct{ far, place int }

func (a stop) before(b stop) bool { return a.far < b.far || a.far == b.far && a.place < b.place }

// queue is a heap of its own, because container/heap calls through an interface.
type queue []stop

func (q *queue) push(s stop) {
	*q = append(*q, s)
	h, at := *q, len(*q)-1
	for at > 0 && s.before(h[(at-1)/2]) {
		h[at] = h[(at-1)/2]
		at = (at - 1) / 2
	}
	h[at] = s
}

func (q *queue) pop() stop {
	h := *q
	first, last := h[0], h[len(h)-1]
	h = h[:len(h)-1]
	*q = h
	at := 0
	for 2*at+1 < len(h) {
		kid := 2*at + 1
		if kid+1 < len(h) && h[kid+1].before(h[kid]) {
			kid++
		}
		if !h[kid].before(last) {
			break
		}
		h[at] = h[kid]
		at = kid
	}
	if len(h) > 0 {
		h[at] = last
	}
	return first
}

func main() {
	n := shared.Number()
	net := make([]road, 0, n*roads)
	x := uint64(1)
	for range n * roads {
		x = shared.Following(x)
		net = append(net, road{uint32((x >> 32) % uint64(n)), uint32((x>>20)%1000) + 1})
	}
	far := make([]int, n)
	for i := range far {
		far[i] = math.MaxInt
	}
	far[0] = 0
	q := queue{{0, 0}}
	for len(q) > 0 {
		s := q.pop()
		if s.far != far[s.place] {
			continue
		}
		for _, r := range net[s.place*roads : s.place*roads+roads] {
			if d := s.far + int(r.length); d < far[r.to] {
				far[r.to] = d
				q.push(stop{d, int(r.to)})
			}
		}
	}
	sum := 0
	for _, d := range far {
		if d != math.MaxInt {
			sum += d
		}
	}
	shared.Answer(int64(sum))
}
