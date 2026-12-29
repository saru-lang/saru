package ir

// A NaN that an operation gives has the same bits on every processor. ARM64 can
// be told so. Others hand on the bits of a NaN that they were given, or choose
// their own, and get an instruction that puts it right: Plain. It stands only
// where the bits matter, since for the next operation one NaN is like another.
// What is no operation, such as a load or the change of a sign, keeps all bits,
// also those of a NaN.

// NaN is the one that operations give.
const NaN = 0x7FF8000000000000

// origin says what is known of the bits of a float.
type origin uint8

const (
	exact origin = iota // it is no NaN, or the right one already
	loose               // a NaN has any bits, and it has to become the right one
	given               // the bits have to stay as they are
)

func ofBits(n uint64) origin {
	if n<<1 > 0x7FF<<53 && n != NaN {
		return given
	}
	return exact
}

// rounds says that an operation gives a new float, which may be a NaN.
func (op Op) rounds() bool {
	switch op {
	case FAdd, FSub, FMul, FDiv, FSqrt, FFloor, FCeil, FMA:
		return true
	}
	return false
}

// plain puts Plain where the bits of a float matter.
func (b *builder) plain() {
	from := map[*Value]origin{}
	for changed := true; changed; {
		changed = false
		for _, x := range b.Blocks {
			for _, v := range append(x.Phis[:len(x.Phis):len(x.Phis)], x.Values...) {
				now := given
				switch {
				case v.Op == Phi || v.Op == Select:
					now = exact
					for i, a := range v.Args {
						if v.Op == Phi || i > 0 {
							now = max(now, from[a])
						}
					}
				case v.Op == Const:
					now = ofBits(uint64(v.Imm))
				case v.Op.rounds():
					now = loose
				case v.Op == FOf:
					now = exact
				}
				if from[v] != now {
					from[v], changed = now, true
				}
			}
		}
	}
	made := map[*Value]map[*Block]*Value{}
	// use gives what stands for v where its bits matter, in block x, after it
	// was put at the end of code if it was not there yet.
	use := func(v *Value, x *Block, code *[]*Value) *Value {
		if from[v] != loose {
			return v
		}
		if made[v] == nil {
			made[v] = map[*Block]*Value{}
		}
		p := made[v][x]
		if p == nil {
			p = &Value{ID: b.id(), Op: Plain, Args: []*Value{v}, Block: x, Place: v.Place}
			made[v][x] = p
			*code = append(*code, p)
		}
		return p
	}
	for _, x := range b.Blocks {
		var code []*Value
		for _, v := range x.Values {
			switch {
			case v.TakesFloats() && v.Op != FNeg && v.Op != FAbs:
			case v.Op == Select && from[v] == loose:
			default:
				for i, a := range v.Args {
					if v.Op != Select || i > 0 {
						v.Args[i] = use(a, x, &code)
					}
				}
			}
			if v.Op == Map && v.Shift == words || v.Op == Weave {
				v.Lane = v.Lane.plain()
			}
			code = append(code, v)
		}
		for i, v := range x.Out {
			x.Out[i] = use(v, x, &code)
		}
		for _, y := range x.Succs {
			for _, p := range y.Phis {
				if from[p] == loose {
					continue
				}
				for i, q := range y.Preds {
					if q == x {
						p.Args[i] = use(p.Args[i], x, &code)
					}
				}
			}
		}
		x.Values = code
	}
}

// plain does the same within a Lane, whose result goes to memory or to a sum, and
// those behind it.
func (x *Lane) plain() *Lane {
	if x == nil {
		return nil
	}
	if x.Into == FAdd || x.Into == FSub {
		y := *x // whose sum becomes right at the end
		y.More = x.More.plain()
		return &y
	}
	var walk func(x *Lane) (*Lane, origin)
	// sure is for what needs the bits of an operand.
	sure := func(x *Lane) *Lane {
		y, from := walk(x)
		if from == loose {
			return &Lane{Op: Plain, X: y}
		}
		return y
	}
	walk = func(x *Lane) (*Lane, origin) {
		if x == nil {
			return nil, exact
		}
		y := *x
		switch {
		case x.Op == Load || x.Op == Param:
			return x, given
		case x.Op == FNeg || x.Op == FAbs:
			y.X = sure(x.X)
			return &y, given
		case x.Op == Select:
			p, from := walk(x.Y)
			q, other := walk(x.Z)
			if from != other && max(from, other) == given {
				p, q = sure(x.Y), sure(x.Z)
			}
			y.X, _ = walk(x.X)
			y.Y, y.Z = p, q
			return &y, max(from, other)
		}
		if x.Op < FAdd || x.Op == FOf { // it takes numbers, which may be the bits of floats
			if x.X != nil {
				y.X = sure(x.X)
			}
			if x.Y != nil {
				y.Y = sure(x.Y)
			}
			return &y, exact
		}
		y.X, _ = walk(x.X)
		y.Y, _ = walk(x.Y)
		y.Z, _ = walk(x.Z)
		if x.Op.rounds() {
			return &y, loose
		}
		return &y, exact // a test, or what a number becomes
	}
	y := *sure(x)
	y.Into, y.Size, y.More = x.Into, x.Size, x.More.plain()
	return &y
}
