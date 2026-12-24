package main

import (
	"strconv"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

func main() {
	a, b := uint64(1), uint64(0)
	s := shared.Input()
	for len(s) > 0 {
		n := min(len(s), 5552)
		for _, c := range s[:n] {
			a += uint64(c)
			b += a
		}
		a %= 65521
		b %= 65521
		s = s[n:]
	}
	shared.Output(strconv.AppendUint(nil, b*65536+a, 10))
}
