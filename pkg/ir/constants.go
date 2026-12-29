package ir

import (
	"encoding/binary"
	"math"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/interp"
)

// A constant that is no plain number or text is worked out here and lies in the
// program, with all lists and texts that are in it. Code sees it through a view,
// and nothing frees it.

// cell is a word of a value: a number, or a place within the same constant.
type cell struct {
	n     int64
	place bool
}

// laid is the memory of one constant.
type laid struct {
	*layouts
	data   []byte
	places []int // the words that hold a place
	texts  map[string]int64
}

// constant gives the words of what a constant is, or of the view of it.
func (l *lowering) constant(f *core.Fn) []*Value {
	v, err := interp.Constant(l.written, l.written.Fn(f.Name))
	if err != nil {
		unsupported("%s", interp.Unfixed(f, err))
	}
	b := &laid{layouts: l.layouts, texts: map[string]int64{}}
	t := f.Result
	if t.Kind == core.Lent {
		t = t.Elem
	}
	cells := b.words(v, t)
	var at *Value
	out := make([]*Value, len(cells))
	for i, c := range cells {
		if out[i] = l.num(c.n); !c.place {
			continue
		}
		if at == nil {
			if at = l.emit(Data, 0); len(b.places) > 0 {
				at.Op = Static
				at.Sym = b.sym()
			} else {
				at.Sym = string(b.data)
			}
		}
		out[i] = l.op(Add, at, l.num(c.n))
	}
	return out
}

// words gives those of a value of type t, and puts what it owns into the block.
func (b *laid) words(v *interp.Value, t *core.Type) []cell {
	switch {
	case t.Kind == core.Float:
		return []cell{{n: int64(math.Float64bits(v.F))}}
	case t.Kind == core.Bool:
		return []cell{{n: truth(v.B)}}
	case t.IsInt():
		return []cell{{n: word(v.I)}}
	case t.IsSeq():
		n := cell{n: int64(len(v.Parts))}
		at := cell{}
		if len(v.Parts) > 0 {
			at = cell{b.elements(v.Parts, t.Elem), true}
		}
		return []cell{at, n, n}[:b.layouts.words(t)]
	case t.Kind != core.Named:
		unsupported("a %s cannot lie in a program", t.Shown())
	}
	s := b.shape(t)
	out := make([]cell, len(s.sizes))
	d := b.prog.Type(t.Name)
	if !d.Struct {
		out[0].n = int64(v.Variant)
	}
	for i, f := range d.Machine[v.Variant].Fields {
		var part []cell
		if f.Boxed {
			part = []cell{{b.elements(v.Parts[i:i+1], f.Type), true}}
		} else {
			part = b.words(v.Parts[i], f.Type)
		}
		for k, w := range s.fields[v.Variant][i] {
			out[w] = part[k]
		}
	}
	return out
}

// elements puts values one after the other and says where the first is.
func (b *laid) elements(vs []*interp.Value, t *core.Type) int64 {
	text := ""
	if t.Kind == core.U8 {
		one := make([]byte, len(vs))
		for i, v := range vs {
			one[i] = byte(v.I.Uint64())
		}
		text = string(one)
		if at, ok := b.texts[text]; ok {
			return at
		}
	}
	s := b.spread(t)
	for len(b.data)%8 != 0 {
		b.data = append(b.data, 0)
	}
	from := len(b.data)
	b.data = append(b.data, make([]byte, int(s.stride)*len(vs))...)
	if t.Kind == core.U8 {
		copy(b.data[from:], text)
		b.texts[text] = int64(from)
		return int64(from)
	}
	sizes := b.shape(t).sizes
	for i, v := range vs {
		for k, c := range b.words(v, t) {
			at := from + i*int(s.stride) + int(s.at[k])
			copy(b.data[at:], binary.LittleEndian.AppendUint64(nil, uint64(c.n))[:sizes[k]])
			if c.place {
				b.places = append(b.places, at)
			}
		}
	}
	return int64(from)
}

// sym writes a block down as the name of a Static: how many places it holds, where
// these are, and its bytes.
func (b *laid) sym() string {
	out := binary.LittleEndian.AppendUint32(nil, uint32(len(b.places)))
	for _, at := range b.places {
		out = binary.LittleEndian.AppendUint32(out, uint32(at))
	}
	return string(append(out, b.data...))
}

// Laid gives the bytes that a Static has by its name, and where in them are words
// that count from their start.
func Laid(sym string) (data []byte, places []int) {
	b := []byte(sym)
	n := int(binary.LittleEndian.Uint32(b))
	for i := range n {
		places = append(places, int(binary.LittleEndian.Uint32(b[4+4*i:])))
	}
	return b[4+4*n:], places
}
