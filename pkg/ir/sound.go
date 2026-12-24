package ir

import "fmt"

// Careful has Optimize look for mistakes in what it made, which takes time. The
// tests want that.
var Careful bool

// sound says what is wrong with the code of a function: it uses a value where
// nothing has made it yet on some way there.
func (f *Func) sound() error {
	made := map[*Block]map[*Value]bool{} // what each block can count on at its end
	all := map[*Value]bool{}
	for _, b := range f.Blocks {
		for _, vs := range [][]*Value{b.Phis, b.Values} {
			for _, v := range vs {
				all[v] = true
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for i, b := range f.Blocks {
			now := map[*Value]bool{}
			if i > 0 {
				first := true
				for _, p := range b.Preds {
					before, seen := made[p]
					switch {
					case !seen: // it is met later, and may still take values away
					case first:
						first = false
						for v := range before {
							now[v] = true
						}
					default:
						for v := range now {
							if !before[v] {
								delete(now, v)
							}
						}
					}
				}
			}
			for _, vs := range [][]*Value{b.Phis, b.Values} {
				for _, v := range vs {
					now[v] = true
				}
			}
			if old, seen := made[b]; !seen || len(old) != len(now) {
				made[b], changed = now, true
			}
		}
	}
	for i, b := range f.Blocks {
		if i > 0 && len(b.Preds) == 0 {
			continue // nothing leads here
		}
		now := map[*Value]bool{}
		if i > 0 {
			for v := range made[b.Preds[0]] {
				if every(b.Preds, func(p *Block) bool { return made[p][v] }) {
					now[v] = true
				}
			}
		}
		lacks := func(v *Value, what func() string) error {
			if v = find(v); now[v] || v.Op == Const {
				return nil
			}
			return fmt.Errorf("%s, block %d: %s needs v%d (%s), which is not there; made elsewhere: %t", f.Name, b.ID, what(), v.ID, v, all[v])
		}
		for _, p := range b.Phis {
			for k, v := range p.Args {
				if v = find(v); !made[b.Preds[k]][v] && v.Op != Const {
					return fmt.Errorf("%s, block %d: phi v%d needs v%d from block %d", f.Name, b.ID, p.ID, v.ID, b.Preds[k].ID)
				}
			}
			now[p] = true
		}
		for _, v := range b.Values {
			for _, x := range v.Args {
				if err := lacks(x, func() string { return fmt.Sprintf("v%d", v.ID) }); err != nil {
					return err
				}
			}
			now[v] = true
		}
		if b.If != nil {
			if err := lacks(b.If, func() string { return "the condition" }); err != nil {
				return err
			}
		}
		for _, v := range b.Out {
			if err := lacks(v, func() string { return "the result" }); err != nil {
				return err
			}
		}
	}
	return nil
}

func every[T any](xs []T, ok func(T) bool) bool {
	for _, x := range xs {
		if !ok(x) {
			return false
		}
	}
	return true
}
