package kernel

import "math/big"

// calls remembers what definitions gave for numbers, so that one computation does the same
// only once. A definition gives the same for the same arguments, so this changes no value.
type calls struct {
	values map[call]any
	// room is how many words may still be kept. It begins with as many as a computation may
	// take steps, whatever it was given, so that what a value costs does not depend on that.
	room int
}

type call struct {
	of   *Def
	with string
}

// aCall is about how many words one takes beside its arguments and its value.
const aCall = 16

// named gives the name of a call, or says no if an argument is no number or a very large one.
func (d *Def) named(in map[string]any) (call, bool) {
	var with []byte
	for _, p := range d.Params {
		x, is := in[p.Name].(*big.Int)
		if !is || x.BitLen() > 1<<12 {
			return call{}, false
		}
		with = append(x.Append(with, 62), ' ')
	}
	return call{d, string(with)}, true
}

// keep remembers a value that is a number or a truth, if there is room.
func (c *calls) keep(name call, v any) {
	size := aCall + len(name.with)/8
	switch x := v.(type) {
	case *big.Int:
		size += x.BitLen() / 64
	case bool:
	default:
		return
	}
	if c.room >= size {
		c.room -= size
		c.values[name] = v
	}
}
