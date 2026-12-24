package main

import (
	"os"
	"runtime"
	"sync"
	"sync/atomic"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

const n = 1024

func small(x float64) int64 {
	if k := int64(x); k > 0 {
		return k % 65536
	}
	return 0
}

// rowOf works out row i of the product in line and adds it up.
func rowOf(cells, line []float64, i int) (total int64) {
	clear(line)
	left, right := cells[i*n:i*n+n], cells[n*n:]
	for k, f := range left {
		r := right[k*n : k*n+n]
		for j := range line {
			line[j] += f * r[j]
		}
	}
	for _, x := range line {
		total += small(x)
	}
	return total
}

func scaled(s []byte) []float64 {
	if len(s) != 2*n*n {
		os.Exit(3)
	}
	cells := make([]float64, len(s))
	for i, c := range s {
		cells[i] = float64(c) * 0.0625
	}
	return cells
}

func main() {
	cells := scaled(shared.Input())
	var next, sum atomic.Int64
	var crew sync.WaitGroup
	for range runtime.GOMAXPROCS(0) {
		crew.Go(func() {
			line := make([]float64, n)
			var mine int64
			for i := int(next.Add(4)) - 4; i < n; i = int(next.Add(4)) - 4 {
				for row := i; row < i+4; row++ {
					mine += rowOf(cells, line, row)
				}
			}
			sum.Add(mine)
		})
	}
	crew.Wait()
	total := sum.Load()
	shared.Answer(total)
}
