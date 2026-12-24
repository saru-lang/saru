package main

import shared "github.com/saru-lang/saru/bench/programs/shared/go"

func main() {
	m := map[int64]int64{}
	x, found := uint64(1), int64(0)
	for i := range shared.Number() {
		x = shared.Following(x)
		key := int64((x >> 32) % 0x100000 * 977)
		switch what := x >> 56 & 7; {
		case what < 4:
			found += m[key]
		case what < 7:
			m[key] = int64(i)
		default:
			delete(m, key)
		}
	}
	shared.Answer(found + int64(len(m)))
}
