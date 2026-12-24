package main

import (
	"math"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

const roads = 4

type road struct{ to, length uint32 }

// A stop is a place and how far it is, in one number, the nearest smallest. To
// compare two takes no branch that could be guessed wrong.
type stop uint64

func stopAt(far, place int) stop { return stop(far<<24 | place) }

// queue is a heap of its own, because container/heap calls through an interface.
type queue []stop

func (q *queue) push(s stop) {
	*q = append(*q, s)
	h, at := *q, len(*q)-1
	for at > 0 && s < h[(at-1)/2] {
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
		if kid+1 < len(h) && h[kid+1] < h[kid] {
			kid++
		}
		if h[kid] >= last {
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
	q := queue{stopAt(0, 0)}
	for len(q) > 0 {
		s := q.pop()
		known, place := int(s>>24), int(s&0xffffff)
		if known != far[place] {
			continue
		}
		for _, r := range net[place*roads : place*roads+roads] {
			if d := known + int(r.length); d < far[r.to] {
				far[r.to] = d
				q.push(stopAt(d, int(r.to)))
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
