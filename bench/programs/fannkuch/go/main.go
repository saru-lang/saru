package main

import (
	"os"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

type order [12]int8

// The number at the front is kept by itself, and an order whose second turn
// brings 0 to the front needs no copy.
func turnsOf(from, xs *order) int {
	first := int(from[0])
	if first == 0 {
		return 0
	}
	if from[first%12] == 0 {
		return 1
	}
	*xs = *from
	turns := 0
	for ; first != 0; turns++ {
		next := int(xs[first%12])
		xs[first%12] = int8(first)
		for i, k := 1, first-1; i < k; i, k = i+1, k-1 {
			xs[i], xs[k] = xs[k], xs[i]
		}
		first = next
	}
	return turns
}

func next(order, counts *order, n int) bool {
	for r := 1; r < n; r++ {
		first := order[0]
		for i := range r {
			order[i] = order[i+1]
		}
		order[r] = first
		if counts[r] > 1 {
			counts[r]--
			return true
		}
		counts[r] = int8(r + 1)
	}
	return false
}

func main() {
	n := shared.Number()
	if n < 3 || n > 12 {
		os.Exit(3)
	}
	var at, counts, xs order
	for i := range n {
		at[i], counts[i] = int8(i), int8(i+1)
	}
	most, sum := 0, 0
	for k, more := 0, true; more; k++ {
		turns := turnsOf(&at, &xs)
		most = max(most, turns)
		if k%2 == 0 {
			sum += turns
		} else {
			sum -= turns
		}
		more = next(&at, &counts, n)
	}
	shared.Answer(int64(sum*1000 + most))
}
