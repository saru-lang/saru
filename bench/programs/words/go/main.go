package main

import (
	"encoding/binary"
	"strconv"

	shared "github.com/saru-lang/saru/bench/programs/shared/go"
)

type entry struct {
	hash     uint64
	at, size uint32
	count    int64
}

// words does for these keys what a map does, in less time.
type words struct {
	keys    []byte
	entries []entry
	slots   []uint64 // the high half of a hash and the entry, from 1; half full at most
}

func mix(h uint64) uint64 {
	h *= 0x9E3779B97F4A7C15
	return h ^ h>>32
}

func (w *words) add(word []byte) {
	const small = 0x2020202020202020
	h, rest := uint64(len(word)), word
	for ; len(rest) > 8; rest = rest[8:] {
		h = mix(h ^ (binary.LittleEndian.Uint64(rest) | small))
	}
	var part uint64
	for _, c := range rest {
		part = part<<8 | uint64(c|32)
	}
	h = mix(h ^ part)
	at := int(h) & (len(w.slots) - 1)
	for ; w.slots[at] != 0; at = (at + 1) & (len(w.slots) - 1) {
		if w.slots[at]>>32 != h>>32 {
			continue
		}
		if e := &w.entries[uint32(w.slots[at])-1]; e.hash == h && int(e.size) == len(word) && same(w.keys[e.at:], word) {
			e.count++
			return
		}
	}
	w.entries = append(w.entries, entry{h, uint32(len(w.keys)), uint32(len(word)), 1})
	for _, c := range word {
		w.keys = append(w.keys, c|32)
	}
	w.slots[at] = h>>32<<32 | uint64(len(w.entries))
	if len(w.entries)*2 > len(w.slots) {
		w.grow()
	}
}

// same is about a key and a word of the same size and hash. The hashes are the
// same only if the words are, as long as they have at most 8 letters.
func same(key, word []byte) bool {
	if len(word) <= 8 {
		return true
	}
	for i, c := range word {
		if key[i] != c|32 {
			return false
		}
	}
	return true
}

func (w *words) grow() {
	w.slots = make([]uint64, 2*len(w.slots))
	for k, e := range w.entries {
		at := int(e.hash) & (len(w.slots) - 1)
		for w.slots[at] != 0 {
			at = (at + 1) & (len(w.slots) - 1)
		}
		w.slots[at] = e.hash>>32<<32 | uint64(k+1)
	}
}

func letter(c byte) bool { return (c|32)-'a' < 26 }

func main() {
	s := shared.Input()
	w := words{slots: make([]uint64, 4096)}
	for i := 0; i < len(s); {
		if !letter(s[i]) {
			i++
			continue
		}
		from := i
		for i++; i < len(s) && letter(s[i]); i++ {
		}
		w.add(s[from:i])
	}
	var out []byte
	for _, e := range w.entries {
		out = append(append(out, w.keys[e.at:e.at+e.size]...), ' ')
		out = append(strconv.AppendInt(out, e.count, 10), '\n')
	}
	shared.Output(out)
}
