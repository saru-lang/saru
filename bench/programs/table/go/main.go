package main

import (
	"math"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

// No key of this program is free, which spares each slot a mark.
const free = math.MinInt64

type slot struct{ key, value int64 }

// table does for these keys what a map does, in less time. Linear probing, half
// full at most. An entry that goes leaves no mark: those behind it that can move
// closer to their place do.
type table struct {
	slots []slot
	used  int
}

func sized(n int) []slot {
	slots := make([]slot, n)
	for i := range slots {
		slots[i].key = free
	}
	return slots
}

func hash(key int64) int { return int(uint64(key) * 0x9E3779B97F4A7C15 >> 32) }

func (t *table) place(key int64) int {
	slots := t.slots
	for at := hash(key); ; at++ {
		at &= len(slots) - 1
		if k := slots[at].key; k == key || k == free {
			return at
		}
	}
}

func (t *table) find(key int64) int64 {
	if s := &t.slots[t.place(key)]; s.key != free {
		return s.value
	}
	return 0
}

func (t *table) put(key, value int64) {
	at := t.place(key)
	if t.slots[at].key == free {
		if t.used++; t.used*2 > len(t.slots) {
			old := t.slots
			t.slots = sized(2 * len(old))
			for _, s := range old {
				if s.key != free {
					t.slots[t.place(s.key)] = s
				}
			}
			at = t.place(key)
		}
	}
	t.slots[at] = slot{key, value}
}

func (t *table) remove(key int64) {
	hole := t.place(key)
	if t.slots[hole].key == free {
		return
	}
	t.used--
	mask := len(t.slots) - 1
	for at := (hole + 1) & mask; t.slots[at].key != free; at = (at + 1) & mask {
		if (at-hash(t.slots[at].key))&mask < (at-hole)&mask {
			continue
		}
		t.slots[hole] = t.slots[at]
		hole = at
	}
	t.slots[hole].key = free
}

func main() {
	t := table{slots: sized(16)}
	x, found := uint64(1), int64(0)
	for i := range shared.Number() {
		x = shared.Following(x)
		key := int64((x >> 32) % 0x100000 * 977)
		switch what := x >> 56 & 7; {
		case what < 4:
			found += t.find(key)
		case what < 7:
			t.put(key, int64(i))
		default:
			t.remove(key)
		}
	}
	shared.Answer(found + int64(t.used))
}
