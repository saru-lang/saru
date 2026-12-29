package main

// The nodes of trees stand in one slice, and a child is the place of a node ahead of its own.
// A type switch over an interface is how Go tells kinds of values apart.
type ast any

type (
	number   struct{ value int64 }
	truth    struct{ isTrue bool }
	letter   struct{ value uint8 }
	variable struct{ id uint32 }
	negative struct{ a uint32 }
	not      struct{ a uint32 }
	bitNot   struct{ a uint32 }
	abs      struct{ a uint32 }
	add      struct{ a, b uint32 }
	subtract struct{ a, b uint32 }
	multiply struct{ a, b uint32 }
	xor      struct{ a, b uint32 }
	and      struct{ a, b uint32 }
	or       struct{ a, b uint32 }
	left     struct {
		a     uint32
		shift uint8
	}
	right struct {
		a     uint32
		shift uint8
	}
	equals struct{ a, b uint32 }
	less   struct{ a, b uint32 }
	ifElse struct{ condition, a, b uint32 }
	let    struct {
		id, start, body uint32
		isMutable       bool
	}
)

func evaluateAll(nodes []ast, roots []uint32, rounds int) uint64 {
	sum := uint64(offset)
	for r := range uint64(rounds) {
		values := mix(r + 1)
		for _, root := range roots {
			sum = fold(sum, evaluate(nodes, root, values))
		}
	}
	return fold(sum, countConstants(nodes))
}

func one(isTrue bool) uint64 {
	if isTrue {
		return 1
	}
	return 0
}

func evaluate(nodes []ast, i uint32, values uint64) uint64 {
	of := func(i uint32) uint64 { return evaluate(nodes, i, values) }
	switch n := nodes[i].(type) {
	case number:
		return uint64(n.value)
	case truth:
		return one(n.isTrue)
	case letter:
		return uint64(n.value)
	case variable:
		return (values ^ uint64(n.id)*0x9e3779b97f4a7c15) & 0xffffffff
	case negative:
		return -of(n.a)
	case not:
		return one(of(n.a) == 0)
	case bitNot:
		return ^of(n.a)
	case abs:
		return uint64(max(int64(of(n.a)), -int64(of(n.a))))
	case add:
		return of(n.a) + of(n.b)
	case subtract:
		return of(n.a) - of(n.b)
	case multiply:
		return of(n.a) * (of(n.b) | 1)
	case xor:
		return of(n.a) ^ of(n.b)
	case and:
		return of(n.a) & of(n.b)
	case or:
		return of(n.a) | of(n.b)
	case left:
		return of(n.a) << n.shift
	case right:
		return of(n.a) >> n.shift
	case equals:
		return one(of(n.a) == of(n.b))
	case less:
		return one(int64(of(n.a)) < int64(of(n.b)))
	case ifElse:
		if of(n.condition)&1 != 0 {
			return of(n.a)
		}
		return of(n.b)
	case let:
		more := uint64(n.id) + 3
		if n.isMutable {
			more += 14
		}
		return evaluate(nodes, n.body, values^(of(n.start)+more))
	}
	panic("no such node")
}

func countConstants(nodes []ast) uint64 {
	var sum uint64
	two := func(a, b uint32) (x, y int64, ok bool) {
		m, isFirst := nodes[a].(number)
		n, isSecond := nodes[b].(number)
		return m.value, n.value, isFirst && isSecond
	}
	for _, n := range nodes {
		switch n := n.(type) {
		case add:
			if x, y, ok := two(n.a, n.b); ok {
				sum += uint64(x+y) ^ 1
			}
		case subtract:
			if x, y, ok := two(n.a, n.b); ok {
				sum += uint64(x-y) ^ 2
			}
		case multiply:
			if x, y, ok := two(n.a, n.b); ok {
				sum += uint64(x*y) ^ 3
			}
		case negative:
			if x, ok := nodes[n.a].(number); ok {
				sum += uint64(-x.value) ^ 4
			}
		case ifElse:
			if x, ok := nodes[n.condition].(truth); ok && x.isTrue {
				sum += uint64(n.a) + 5
			} else if ok {
				sum += uint64(n.b) + 6
			}
		case not:
			if x, ok := nodes[n.a].(truth); ok {
				sum += 8 - one(x.isTrue)
			}
		}
	}
	return sum
}

func makeForest(trees int, size uint64) ([]ast, []uint32) {
	g := grower{state: 0x123456789abcdef0}
	roots := make([]uint32, trees)
	for i := range roots {
		roots[i] = g.grow(size)
	}
	return g.nodes, roots
}

type grower struct {
	nodes []ast
	state uint64
}

func (g *grower) next() uint64 {
	g.state = following(g.state)
	return g.state >> 32
}

func (g *grower) grow(size uint64) uint32 {
	r := g.next()
	var n ast
	switch {
	case size == 1:
		n = leaf(r)
	case size == 2:
		n = single(r%6, g.grow(1), uint8(r>>4&7))
	case size == 3:
		a := g.grow(1)
		n = pair(r%8, a, g.grow(1))
	case r%16 < 6:
		n = single(r%16, g.grow(size-1), uint8(r>>5&7))
	case r%16 < 14:
		first := 1 + g.next()%(size-2)
		a := g.grow(first)
		n = pair(r%16-6, a, g.grow(size-1-first))
	default:
		first := 1 + g.next()%(size-3)
		second := 1 + g.next()%(size-first-2)
		a := g.grow(first)
		b := g.grow(second)
		c := g.grow(size - 1 - first - second)
		n = ifElse{a, b, c}
		if r%16 == 15 {
			n = let{uint32(r >> 6 & 63), a, b, r>>12&1 != 0}
		}
	}
	g.nodes = append(g.nodes, n)
	return uint32(len(g.nodes) - 1)
}

func leaf(r uint64) ast {
	switch r & 3 {
	case 0:
		return number{(int64(r)-1<<30)&65535 - 32768}
	case 1:
		return truth{r>>2&1 != 0}
	case 2:
		return letter{uint8(r >> 3)}
	}
	return variable{uint32(r >> 4 & 63)}
}

func single(kind uint64, a uint32, shift uint8) ast {
	return []ast{negative{a}, not{a}, bitNot{a}, abs{a}, left{a, shift}, right{a, shift}}[kind]
}

func pair(kind uint64, a, b uint32) ast {
	return []ast{add{a, b}, subtract{a, b}, multiply{a, b}, xor{a, b}, and{a, b}, or{a, b}, equals{a, b}, less{a, b}}[kind]
}
