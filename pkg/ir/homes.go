package ir

import "slices"

const (
	smallHome = 256  // bytes of the largest piece of memory that goes to the frame
	allHomes  = 1024 // and of all in one function
)

// homes gives room in the frame to small pieces of memory that a function gives
// back itself on every way that it can take. Nobody else can own such a piece,
// as it would be given back twice.
//
// It runs after the passes that move and merge values. A Load from new memory
// reads the state from before anything was written there, which is right only
// while each round of a loop has memory at an address of its own.
func (b *builder) homes() {
	if b.skips("homes") {
		return
	}
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			if v.Op == Call {
				b.Area = max(b.Area, v.Imm)
			}
		}
	}
	// If a coroutine fails, functions may give back what they are given then,
	// and the frame is not theirs to give back.
	passed := map[*Value]bool{}
	var pass func(v *Value)
	pass = func(v *Value) {
		if v = find(v); passed[v] {
			return
		}
		passed[v] = true
		if v.Op == Phi || v.Op == Select {
			for _, x := range v.Args {
				pass(x)
			}
		}
	}
	for _, x := range b.Blocks {
		for _, v := range x.Values {
			if v.Held == nil {
				continue
			}
			for _, a := range v.Held.Acts {
				for i, w := range a.Words {
					if w.From != Operand || a.Kind == Put && i == 0 {
						continue
					}
					if of := v.Args[v.Held.From+w.Of]; a.Kind != Discard || find(of).Op != Alloc {
						pass(of)
					}
				}
			}
		}
	}
	area := (b.Area + 15) &^ 15
	first := area
	gone := map[*Value]bool{}
	for _, x := range b.Blocks {
		for i, v := range x.Values {
			if v.Op != Alloc || passed[v] {
				continue
			}
			size := find(v.Args[0])
			if size.Op != Const || size.Imm <= 0 || size.Imm > smallHome {
				continue
			}
			room := (size.Imm + 15) &^ 15
			if area-first+room > allHomes || !givenBack(x, i) {
				continue
			}
			for _, y := range b.Blocks {
				for _, w := range y.Values {
					if w.Op == Free && find(w.Args[0]) == v {
						gone[w] = true
					}
				}
			}
			v.Op, v.Imm, v.Args, v.Held = Slot, area, nil, nil
			area += room
		}
	}
	if area == first {
		return
	}
	b.Area, b.Homes = area, true
	for _, x := range b.Blocks {
		x.Values = slices.DeleteFunc(x.Values, func(v *Value) bool { return gone[v] })
		for _, v := range x.Values {
			if v.Held != nil {
				v.Held = &Held{v.Held.From, slices.DeleteFunc(slices.Clone(v.Held.Acts), func(a Act) bool {
					return a.Kind == Discard && a.Words[0].From == Operand && find(v.Args[v.Held.From+a.Words[0].Of]).Op == Slot
				})}
			}
		}
	}
}

// givenBack says whether every way from value i of x on frees what that value
// allocates.
func givenBack(x *Block, i int) bool {
	v := x.Values[i]
	seen := map[*Block]bool{}
	var from func(y *Block, i int) bool
	from = func(y *Block, i int) bool {
		for _, w := range y.Values[i:] {
			if w == v {
				return false
			}
			if w.Op == Free && find(w.Args[0]) == v {
				return true
			}
		}
		for _, s := range y.Succs {
			if !seen[s] {
				seen[s] = true
				if !from(s, 0) {
					return false
				}
			}
		}
		return len(y.Succs) > 0
	}
	return from(x, i+1)
}
