package main

import shared "github.com/saru-lang/saru/bench/programs/shared/go"

func steps(cx, cy float64) int64 {
	x, y := 0.0, 0.0
	for i := range int64(50) {
		xx, yy := x*x, y*y
		if !(xx+yy <= 4) {
			return i
		}
		y = 2*x*y + cy
		x = xx - yy + cx
	}
	return 50
}

func main() {
	n := shared.Number()
	var total int64
	for row := range n {
		cy := 2*float64(row)/float64(n) - 1
		for column := range n {
			total += steps(2*float64(column)/float64(n)-1.5, cy)
		}
	}
	shared.Answer(total)
}
