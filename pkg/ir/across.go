package ir

import "slices"

// Loops that work on eight bytes in each round, floats and numbers, run several
// of them in one register. No round needs what another has computed, so
// each result is the same to the last bit.

// words is Shift of a Map over elements of eight bytes.
const words = 3

// across handles a loop that computes the elements of one sequence in place.
func (n *induction) across() bool {
	count := n.counted()
	if count == nil || len(n.blocks) != 1 {
		return false
	}
	var store *Value
	for _, v := range n.head.Values {
		if v.Op == Store && store == nil {
			store = v
		} else if v.ordered() {
			return false
		}
	}
	if store == nil || store.Size != 8 || len(store.Args) != 2 {
		return false
	}
	if d, ok := n.step(store.Args[1]); !ok || d != 8 {
		return false
	}
	state := map[*Value]bool{store: true}
	var before *Value
	for _, p := range n.head.Phis {
		if p.State && n.next(p) == store {
			before = p
			state[p] = true
		} else if _, ok := n.steps[p]; !ok {
			return false
		}
	}
	l := &lanes{induction: n, stored: store.Args[1], target: store, state: before}
	body := l.word(store.Args[0])
	if body == nil || !l.roomy(body) || !n.evenly(state) {
		return false
	}
	t := n.rounds(count)
	to := n.start(store.Args[1])
	n.cur = n.before
	to = n.op(Add, to, n.num(store.Imm))
	v := l.launch(Map, t, []*Value{to}, body)
	v.State, v.Shift = true, words
	known := map[*Value]*Value{store: v}
	if before != nil {
		known[before] = v
	}
	n.leave(t, known)
	return true
}

// word turns a computation of eight bytes into a Lane, or gives nil.
func (l *lanes) word(v *Value) *Lane {
	if l.outside(v) {
		at := slices.Index(l.params, v)
		if at < 0 {
			at = len(l.params)
			l.params = append(l.params, v)
		}
		return &Lane{Op: Param, N: at}
	}
	switch v.Op {
	case Load:
		if v.Size != 8 || len(v.Args) != 1 {
			return nil
		}
		own := l.target != nil && v.Args[0] == l.target.Args[1] && v.Imm == l.target.Imm && v.Mem == l.state
		if !l.outside(v.Mem) && !l.apart(v) && !own {
			return nil
		}
		switch d, ok := l.step(v.Args[0]); {
		case ok && d == 8:
		case ok && d == 0 && l.target != nil:
			// The loop writes elsewhere, so this is the same in each round.
			from := l.start(v.Args[0])
			mem := v.Mem
			if !l.outside(mem) {
				if l.state == nil {
					return nil
				}
				mem = l.first(l.state)
			}
			l.cur = l.before
			once := l.load(8, from, v.Imm, mem)
			l.params = append(l.params, once)
			return &Lane{Op: Param, N: len(l.params) - 1}
		default:
			return nil
		}
		at := slices.Index(l.bases, v)
		if at < 0 {
			at = len(l.bases)
			l.bases = append(l.bases, v)
		}
		return &Lane{Op: Load, N: at}
	case FAdd, FSub, FMul, FDiv, FNeg, FAbs, FSqrt, FFloor, FCeil, FMA, FOf:
		return l.lane(v, l.word)
	case Phi:
		// It counts the rounds.
		if d, ok := l.step(v); !ok || d != 1 {
			return nil
		}
		round := l.node(Round, nil, nil)
		if from := l.start(v); !isConst(from, 0) {
			return l.node(Add, l.word(from), round)
		}
		return round
	case Add, Sub, Mul:
		if v.Size == 0 {
			return l.lane(v, l.word)
		}
	case Shl, Shr:
		if by := v.Args[1]; v.Size == 0 && by.Op == Const && by.Imm > 0 && by.Imm < 64 {
			if x := l.word(v.Args[0]); x != nil {
				out := l.node(v.Op, x, nil)
				out.N = int(by.Imm)
				return out
			}
		}
	case Select:
		c := l.test(v.Args[0])
		x, y := l.word(v.Args[1]), l.word(v.Args[2])
		if c == nil || x == nil || y == nil {
			return nil
		}
		out := l.node(Select, c, x)
		out.Z = y
		return out
	}
	return nil
}

// test turns a comparison into a Lane whose words are all ones or zero.
func (l *lanes) test(v *Value) *Lane {
	if l.outside(v) {
		return nil
	}
	switch v.Op {
	case FLt, FLe:
		return l.lane(v, l.word)
	case Eq, Ne:
		x := l.lane(v, l.word)
		if x != nil && v.Op == Ne {
			x.Op = Eq
			return l.node(Xor, x, nil)
		}
		return x
	case And, Or:
		return l.lane(v, l.test)
	case Xor:
		if x := l.test(v.Args[0]); x != nil && isConst(v.Args[1], 1) {
			return l.node(Xor, x, nil)
		}
	}
	return nil
}

func (l *lanes) lane(v *Value, part func(*Value) *Lane) *Lane {
	var parts [3]*Lane
	for i, a := range v.Args {
		if parts[i] = part(a); parts[i] == nil {
			return nil
		}
	}
	out := l.node(v.Op, parts[0], parts[1])
	out.Z = parts[2]
	return out
}

func (l *lanes) roomy(body *Lane) bool {
	return l.size <= 40 && body.Depth()+body.counts()+len(l.bases)+len(l.params) <= l.limits.Words && len(l.bases)+len(l.params) <= 8 && 2+len(l.bases) <= l.limits.General
}

// counts is how many registers it takes to know the number of the round.
func (x *Lane) counts() int {
	n := 0
	x.visit(func(x *Lane) {
		if x.Op == Round {
			n = 2
		}
	})
	return n
}

// Depth is how many registers a Lane over words needs on the way. Its second
// operand is computed after the first, and the third first.
func (x *Lane) Depth() int {
	leaf := func(x *Lane) bool { return x.Op == Load || x.Op == Param || x.Op == Round }
	switch {
	case leaf(x):
		return 0
	case x.Y == nil:
		return max(1, x.X.Depth())
	case x.Z != nil:
		return max(3, x.Z.Depth(), 1+x.X.Depth(), 2+x.Y.Depth())
	}
	least := 1
	if x.Op == Mul {
		least = 3 // it is put together from products of halves
	}
	first := 1
	if leaf(x.X) {
		first = 0
	}
	return max(least, x.X.Depth(), first+x.Y.Depth())
}
