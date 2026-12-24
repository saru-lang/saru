package main

import (
	"os"
	"runtime"
	"sync"
	"sync/atomic"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

// The compiler works out one number at a time, so the sums of four rows for two
// columns are what fits the registers. The right matrix is laid out in strips
// of these columns, which fit the nearest cache.
const (
	n    = 1024
	wide = 2
)

func small(x float64) int64 {
	if k := int64(x); k > 0 {
		return k % 65536
	}
	return 0
}

func times(left, strip []float64) int64 {
	a, b, c, d := left[:n], left[n:2*n], left[2*n:3*n], left[3*n:4*n]
	strip = strip[:wide*n]
	var a0, a1, b0, b1, c0, c1, d0, d1 float64
	for k := range n {
		x, y := strip[2*k], strip[2*k+1]
		a0 += a[k] * x
		a1 += a[k] * y
		b0 += b[k] * x
		b1 += b[k] * y
		c0 += c[k] * x
		c1 += c[k] * y
		d0 += d[k] * x
		d1 += d[k] * y
	}
	return small(a0) + small(a1) + small(b0) + small(b1) + small(c0) + small(c1) + small(d0) + small(d1)
}

// column works out the columns of a strip and adds them up.
func column(left, strip []float64) (total int64) {
	for i := 0; i < n; i += 4 {
		total += times(left[i*n:(i+4)*n], strip)
	}
	return total
}

func scaled(s []byte) (left, right []float64) {
	if len(s) != 2*n*n {
		os.Exit(3)
	}
	left, right = make([]float64, n*n), make([]float64, 0, n*n)
	for i := range left {
		left[i] = float64(s[i]) * 0.0625
	}
	for j := 0; j < n; j += wide {
		for k := range n {
			at := n*n + k*n + j
			right = append(right, float64(s[at])*0.0625, float64(s[at+1])*0.0625)
		}
	}
	return left, right
}

func main() {
	left, right := scaled(shared.Input())
	var next, total atomic.Int64
	var crew sync.WaitGroup
	for range runtime.GOMAXPROCS(0) {
		crew.Go(func() {
			var mine int64
			for at := int(next.Add(wide*n)) - wide*n; at < n*n; at = int(next.Add(wide*n)) - wide*n {
				mine += column(left, right[at:at+wide*n])
			}
			total.Add(mine)
		})
	}
	crew.Wait()
	shared.Answer(total.Load())
}
