package main

type divisionByZero struct{ at uint32 }
type overflow struct{ code uint32 }
type outOfRange struct{ number uint64 }

func (divisionByZero) Error() string { return "division by zero" }
func (overflow) Error() string       { return "overflow" }
func (outOfRange) Error() string     { return "out of range" }

func failing(n int) uint64 {
	sum := uint64(offset)
	for i := range uint64(n) {
		x, err := descend(8, i*0x9e3779b97f4a7c15+17, i%50 == 0, uint32(i))
		switch err := err.(type) {
		case divisionByZero:
			x = uint64(err.at) ^ 0x1111
		case overflow:
			x = uint64(err.code) ^ 0x2222
		case outOfRange:
			x = err.number ^ 0x3333
		}
		sum = fold(sum, x)
	}
	return sum
}

func descend(depth uint32, x uint64, fails bool, tag uint32) (uint64, error) {
	if depth == 0 {
		if !fails {
			return (x ^ 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9, nil
		}
		switch tag % 3 {
		case 0:
			return 0, divisionByZero{tag}
		case 1:
			return 0, overflow{tag + 1}
		}
		return 0, outOfRange{x}
	}
	next := x + uint64(depth)*0x517cc1b7 ^ x>>13
	inner, err := descend(depth-1, next, fails, tag)
	if err != nil {
		return 0, err
	}
	return (inner ^ next) + uint64(depth)*0x100000001b3, nil
}

type scorer interface{ score(sum, x uint64) uint64 }

type mixer struct{ bias uint64 }

func (m mixer) score(sum, x uint64) uint64 { return scored(sum, x, m.bias) }

type other struct{ bias uint64 }

func (o other) score(sum, x uint64) uint64 { return scored(sum, x, o.bias) ^ 0x123456789abcdef0 }

func scored(sum, x, bias uint64) uint64 {
	t := (sum ^ x*bias) + 0x517cc1b727220a95
	return (t ^ t>>27) * 0x94d049bb133111eb
}

func score(n int) uint64 {
	var s scorer = mixer{0x9e3779b97f4a7c15}
	if n%2 == 1 {
		s = other{0xbf58476d1ce4e5b9}
	}
	sum := uint64(offset)
	for i := range uint64(n) {
		sum = s.score(sum, i+sum>>33)
	}
	return sum
}

type slot struct {
	numbers     []uint64
	label       string
	left, right []uint64
}

func churn(steps int) uint64 {
	ring := make([]slot, 256)
	for i := range ring {
		ring[i] = makeSlot(uint64(i))
	}
	sum := uint64(offset)
	for i := range uint64(steps) {
		s := &ring[i%256]
		sum = fold(sum, digest(s))
		*s = makeSlot(i + 256)
	}
	for i := range ring {
		sum = fold(sum, digest(&ring[i]))
	}
	return sum
}

func makeSlot(step uint64) slot {
	h := mix(step + 0x243f6a8885a308d3)
	var size uint64
	switch h & 3 {
	case 0, 1:
		size = 4 + h>>2%29
	case 2:
		size = 33 + h>>2%96
	default:
		size = 129 + h>>2%128
	}
	numbers := make([]uint64, 0, size)
	for k := range size {
		numbers = append(numbers, h^k*0x9e3779b9)
	}
	letters := 8 + h>>12%57
	label := make([]byte, 0, letters)
	for k := range letters {
		label = append(label, 'a'+byte((h+k)&15))
	}
	return slot{numbers, string(label), []uint64{h, h ^ step}, []uint64{h + 1, step}}
}

func digest(s *slot) uint64 {
	n, size := len(s.numbers), len(s.label)
	numbers := s.numbers[0] ^ s.numbers[n/2] ^ s.numbers[n-1] ^ uint64(n)
	letters := uint64(size) ^ uint64(s.label[0])<<8 ^ uint64(s.label[size-1])<<16
	return numbers + letters + (s.left[0] ^ s.left[1] ^ s.right[0] ^ s.right[1])
}
