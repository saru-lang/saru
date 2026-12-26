package native

import (
	"encoding/binary"
	"fmt"
	"slices"

	"github.com/saru-lang/saru/pkg/ir"
)

// Constants that hold places of their own, as a list of texts does, need the
// address of each. On Linux a program is always at the same address, so they lie
// behind the code. On macOS it is not, and the loader puts the addresses right in
// a segment that it can write to.

// Static gives the label of such a constant.
func (c *Compiler) Static(sym string) string {
	i := slices.Index(c.statics, sym)
	if i < 0 {
		i = len(c.statics)
		c.statics = append(c.statics, sym)
	}
	return staticLabel(i)
}

func staticLabel(i int) string { return fmt.Sprintf("static %d", i) }

// eights fills up to a multiple of 8 bytes.
func eights(data []byte) []byte { return append(data, make([]byte, -len(data)&7)...) }

// StaticsFrom says where each constant is if the first is at some place.
func (c *Compiler) StaticsFrom(at int, visit func(label string, at int)) {
	for i, s := range c.statics {
		visit(staticLabel(i), at)
		data, _ := ir.Laid(s)
		at += len(eights(data))
	}
}

// lay writes the constants behind the code of a program for Linux, and gives where
// each ends.
func (c *Compiler) lay() (ends []int) {
	if !c.Linux {
		return nil
	}
	for i, s := range c.statics {
		data, _ := ir.Laid(s)
		c.Bytes(staticLabel(i), string(eights(data)))
		ends = append(ends, c.Here())
	}
	return ends
}

// place turns the places in the constants into addresses, or, for macOS, gives
// the constants and where they have such places.
func (c *Compiler) place(code []byte, at func(int) int, ends []int) (all []byte, places []int) {
	for i, s := range c.statics {
		data, in := ir.Laid(s)
		data = eights(data)
		from := len(all)
		if c.Linux {
			from = at(ends[i]) - len(data)
		}
		for _, w := range in {
			n := binary.LittleEndian.Uint64(data[w:]) + uint64(from)
			if c.Linux {
				binary.LittleEndian.PutUint64(code[from+w:], n+c.Origin)
			} else {
				binary.LittleEndian.PutUint64(data[w:], n)
				places = append(places, from+w)
			}
		}
		if !c.Linux {
			all = append(all, data...)
		}
	}
	return all, places
}
