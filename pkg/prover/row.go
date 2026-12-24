package prover

import "slices"

// row is a sum of multiples of variables, by variable. Nothing in it is 0.
type row struct {
	vars []int32
	by   []num
}

func (r *row) of(v int) (num, bool) {
	i, ok := slices.BinarySearch(r.vars, int32(v))
	if !ok {
		return num{}, false
	}
	return r.by[i], true
}

func (r *row) set(v int, by num) {
	i, _ := slices.BinarySearch(r.vars, int32(v))
	r.vars, r.by = slices.Insert(r.vars, i, int32(v)), slices.Insert(r.by, i, by)
}

// with replaces the variable left out by a sum: it gives r - left out + src*by.
// The result is written to out, whose memory it takes over.
func (r *row) with(out, src *row, by num, leftOut int) *row {
	n := len(r.vars) + len(src.vars)
	out.vars, out.by = slices.Grow(out.vars[:0], n), slices.Grow(out.by[:0], n)
	i, j := 0, 0
	for i < len(r.vars) || j < len(src.vars) {
		switch {
		case j == len(src.vars) || i < len(r.vars) && r.vars[i] < src.vars[j]:
			if int(r.vars[i]) != leftOut {
				out.vars, out.by = append(out.vars, r.vars[i]), append(out.by, r.by[i])
			}
			i++
		case i == len(r.vars) || src.vars[j] < r.vars[i]:
			out.vars, out.by = append(out.vars, src.vars[j]), append(out.by, src.by[j].mul(by))
			j++
		default:
			if sum := src.by[j].mul(by).add(r.by[i]); sum.sign() != 0 {
				out.vars, out.by = append(out.vars, r.vars[i]), append(out.by, sum)
			}
			i, j = i+1, j+1
		}
	}
	return out
}

// large counts the numbers that take memory of their own. Work with them is
// slow, and they grow.
func (r *row) large() int {
	n := 0
	for _, c := range r.by {
		if c.d == 0 {
			n++
		}
	}
	return n
}
