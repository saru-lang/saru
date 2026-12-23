package prover

import (
	"fmt"

	"github.com/saltbo/attest/pkg/kernel"
)

// recall adds what the lemmas on a def say of one call of it, going by how the
// list it reads is put together.
func (s *search) recall(k known, try maker) *result {
	t := k.t
	for i, l := range s.env.Defs[t.Name].Lemmas {
		list := t.Args[l.Arg]
		for _, m := range s.eq.group(s.eq.rootOf(list)) {
			if m.Op != l.Form {
				continue
			}
			args := append([]*kernel.Term{}, t.Args...)
			args[l.Arg] = m.Args[0]
			switch {
			case l.Form == kernel.OpSlice:
				if m.Args[1].Op != kernel.OpNum || m.Args[1].Num.Sign() != 0 {
					continue
				}
				args = append(args, m.Args[2])
			default:
				args = append(args, m.Args[1:]...)
			}
			if l.Tail {
				args[0] = simplify(kernel.Sub(t.Args[0], kernel.Len(m.Args[0])))
			}
			name := fmt.Sprintf("known:%d:%d:%d", i, t.Key(), m.Key())
			step := &kernel.Step{Rule: kernel.Known, Terms: append([]*kernel.Term{t, kernel.Num(int64(i))}, args...)}
			if r := try(name, k.gen+1, step); r != nil {
				return r
			}
		}
	}
	return nil
}
