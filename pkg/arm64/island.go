package arm64

import (
	"fmt"
	"slices"
)

// Reach is how many instructions a conditional jump and the address of a label
// can go. Tests make it smaller, so that small programs show what large ones do.
var Reach = 1 << 18

// The jumps and addresses that look for a label too far away find an island on
// the way: a piece between two functions, or within one, that takes them there.
// A short text has a copy on it, which costs nothing when the program runs.

// smallText is how long a text can be of which every island gets a copy.
const smallText = 1024

// near says whether a place can be reached from another one.
func near(from, to int) bool { return to-from >= -Reach && to-from < Reach }

// firstFixup passes the fixups that need no island and gives the first that
// does, and whether its label is already known.
func (c *compiler) firstFixup() (at int, known bool) {
	for ; c.settled < len(c.fixups); c.settled++ {
		f := c.fixups[c.settled]
		if f.form == 'b' || f.form == 'p' {
			continue
		}
		to, ok := c.labels[f.label]
		if !ok {
			return f.at, false
		}
		if !near(f.at, to) {
			return f.at, true
		}
	}
	return -1, false
}

// Settle comes between two functions, and once more behind the last one before
// size bytes of other things follow.
func (c *compiler) Settle(size int) {
	first, known := c.firstFixup()
	if first < 0 || !known && c.Here()-first+size/4 < Reach/2 {
		return
	}
	c.island(false)
}

// settleInside comes before an instruction within a function. It puts an island
// in the way, with a jump over it, once a jump or an address is half a reach
// behind, or sooner if its label is already too far.
func (c *compiler) settleInside() {
	first, known := c.firstFixup()
	if first < 0 || !known && c.Here()-first < Reach/2 {
		return
	}
	over := c.Unique("island")
	c.quiet++
	c.B(over)
	c.island(false)
	c.Label(over)
	c.quiet--
}

// island helps all jumps that are not settled. last says that no label will
// follow, so that only those stay that find theirs nowhere.
func (c *compiler) island(last bool) {
	c.quiet++
	defer func() { c.quiet-- }()
	c.islands++
	made := map[string]string{}
	var kept, taken []fixup
	for _, f := range c.fixups[c.settled:] {
		to, ok := c.labels[f.label]
		if f.form == 'b' || f.form == 'p' || ok && near(f.at, to) || !ok && last {
			kept = append(kept, f)
			continue
		}
		text, isText := c.Text(f.label)
		isText = isText && len(text) <= smallText
		if f.form == 'a' && !isText {
			// The address takes a few steps from here.
			at := c.Here()
			d := c.code[f.at] & 31
			c.code[f.at] = 0x14000000 | uint32(at-f.at)&(1<<26-1)
			taken = append(taken, fixup{at, f.label, 'd'})
			c.emit(0x10000000 | d)
			c.emit(d<<5 | d)
			c.emit(d<<5 | d)
			c.emit(0x14000000 | uint32(f.at+1-c.Here())&(1<<26-1))
			continue
		}
		name := made[f.label]
		if name == "" {
			name = fmt.Sprintf("%s on island %d", f.label, c.islands)
			made[f.label] = name
			if f.form == 'a' {
				c.Bytes(name, text)
			} else {
				c.Label(name)
				taken = append(taken, fixup{c.Here(), f.label, 'b'})
				c.emit(0x14000000)
			}
		}
		kept = append(kept, fixup{f.at, name, f.form})
	}
	c.fixups = slices.Concat(c.fixups[:c.settled], kept, taken)
	c.settled = len(c.fixups)
}

// distant writes the address of a label into the steps that an island has for it.
func (a *asm) distant(at, to int) error {
	off, op := 4*(to-at), uint32(0x91000000)
	if off < 0 {
		off, op = -off, 0xD1000000
	}
	if off >= 1<<24 {
		return fmt.Errorf("a program of more than 16 megabytes")
	}
	a.code[at+1] |= op | 1<<22 | uint32(off>>12)<<10
	a.code[at+2] |= op | uint32(off&4095)<<10
	return nil
}
