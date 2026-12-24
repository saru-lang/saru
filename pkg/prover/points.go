package prover

import (
	"slices"

	"github.com/saru-lang/saru/pkg/kernel"
)

// maxPoints is how many assignments are remembered.
const maxPoints = 24

// point is an assignment that met all bounds at some time. As long as it meets
// those that came since, and also a fact, the fact is not ruled out, and there
// is no need to look for another assignment.
type point struct {
	val []num
	// met says how many entries of undo are known to be met, and bad is the
	// place of one that is not, or -1.
	met, bad int
}

// remember keeps the current assignment, which meets the first bounds of undo.
func (s *simplex) remember(bounds int) {
	s.work += len(s.val) / 8
	p := &point{met: bounds, bad: -1}
	if len(s.points) == maxPoints {
		p.val = s.points[0].val[:0]
		copy(s.points, s.points[1:])
		s.points = s.points[:maxPoints-1]
	}
	p.val = append(slices.Grow(p.val, len(s.val)), s.val...)
	s.points = append(s.points, p)
}

// meets says whether a remembered assignment meets b and all bounds.
func (s *simplex) meets(b *kernel.Bound) bool {
	for i := len(s.points) - 1; i >= 0; i-- {
		if p := s.points[i]; p.bad < 0 && s.sat(p, b) && s.stands(p) {
			return true
		}
	}
	return false
}

// at gives the value of a variable, which may be younger than the point.
func (s *simplex) at(p *point, v int) num {
	for i := len(p.val); i <= v; i++ {
		sum := s.val[i]
		if s.sums[i] != nil {
			sum = whole(0)
			for _, x := range s.sums[i] {
				sum = sum.add(x.by.mul(p.val[x.v]))
			}
		}
		p.val = append(p.val, sum)
	}
	return p.val[v]
}

func (s *simplex) sat(p *point, b *kernel.Bound) bool {
	s.work += len(b.Parts)
	sum := numOf(b.Const)
	for _, x := range b.Parts {
		v, ok := s.atoms[x.Key]
		if !ok {
			return false
		}
		sum = sum.add(numOfInt(x.By).mul(s.at(p, v)))
	}
	return sum.sign() == 0 || !b.Exact && sum.sign() > 0
}

func (s *simplex) stands(p *point) bool {
	for ; p.met < len(s.undo); p.met++ {
		s.work++
		v := s.undo[p.met].v
		x := s.at(p, v)
		if s.lo[v] != nil && x.cmp(s.lo[v].at) < 0 || s.hi[v] != nil && x.cmp(s.hi[v].at) > 0 {
			p.bad = p.met
			return false
		}
	}
	return true
}

// forget takes back what points were asked about bounds that are gone.
func (s *simplex) forget() {
	for _, p := range s.points {
		p.met = min(p.met, len(s.undo))
		if p.bad >= len(s.undo) {
			p.bad = -1
		}
	}
}
