package main

import (
	"math"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

func cell(i, j int) float64 { return 1 / float64((i+j)*(i+j+1)/2+i+1) }

func multiply(v, out []float64) {
	for i := range out {
		s := 0.0
		for j, x := range v {
			s += cell(i, j) * x
		}
		out[i] = s
	}
}

func multiplyTurned(v, out []float64) {
	for i := range out {
		s := 0.0
		for j, x := range v {
			s += cell(j, i) * x
		}
		out[i] = s
	}
}

func main() {
	n := shared.Number()
	u, v, half := make([]float64, n), make([]float64, n), make([]float64, n)
	for i := range u {
		u[i] = 1
	}
	for range 10 {
		multiply(u, half)
		multiplyTurned(half, v)
		multiply(v, half)
		multiplyTurned(half, u)
	}
	uv, vv := 0.0, 0.0
	for i, x := range v {
		uv += u[i] * x
		vv += x * x
	}
	shared.Answer(int64(math.Sqrt(uv/vv) * 1e9))
}
