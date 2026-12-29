package prover

import (
	"fmt"

	"github.com/saru-lang/saru/pkg/kernel"
)

// evenIfs settles an if of which both cases give the same: 0 if n <= 0 else n is n where 0 <= n is
// known, whichever of them it is. The length of a list made with for is written so.
func (s *search) evenIfs() (added bool, end *result) {
	for _, id := range s.ors[:len(s.ors):len(s.ors)] {
		f := s.scope[id]
		if s.closed[id] || !twoValues(f) {
			continue
		}
		is := f.Args[0].Args[1].Args[0]
		c, a, b := is.Args[0], is.Args[1], is.Args[2]
		if is.Sort != kernel.Int || c.Op != kernel.OpLe || s.eq.find(is) == s.eq.find(b) {
			continue
		}
		x, y := c.Args[0], c.Args[1]
		if n := kernel.Constant(simplify(kernel.Sub(kernel.Sub(b, a), kernel.Sub(x, y)))); n == nil || n.Sign() != 0 || !s.atMost(y, x) || !s.once(fmt.Sprintf("even:%d", is.Key())) {
			continue
		}
		ok, end := s.show(kernel.Eq(is, b), s.gens[id], func(first int, not *kernel.Term) *result {
			return s.aside(func() *result {
				if r := s.add(first+1, not, 0); r != nil {
					return r
				}
				return s.split(id)
			})
		})
		if added = added || ok; end != nil {
			return true, end
		}
	}
	return added, nil
}
