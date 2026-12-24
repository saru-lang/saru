package main

import (
	"os"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

func turnsOf(order, xs []int) int {
	copy(xs, order)
	turns := 0
	for ; xs[0] != 0; turns++ {
		for i, k := 0, xs[0]; i < k; i, k = i+1, k-1 {
			xs[i], xs[k] = xs[k], xs[i]
		}
	}
	return turns
}

func next(order, counts []int) bool {
	for r := 1; r < len(order); r++ {
		first := order[0]
		for i := range r {
			order[i] = order[i+1]
		}
		order[r] = first
		if counts[r] > 1 {
			counts[r]--
			return true
		}
		counts[r] = r + 1
	}
	return false
}

func main() {
	n := shared.Number()
	if n < 3 || n > 12 {
		os.Exit(3)
	}
	order, counts, xs := make([]int, n), make([]int, n), make([]int, n)
	for i := range n {
		order[i], counts[i] = i, i+1
	}
	most, sum := 0, 0
	for k, more := 0, true; more; k++ {
		turns := turnsOf(order, xs)
		most = max(most, turns)
		if k%2 == 0 {
			sum += turns
		} else {
			sum -= turns
		}
		more = next(order, counts)
	}
	shared.Answer(int64(sum*1000 + most))
}
