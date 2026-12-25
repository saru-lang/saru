package ir

import "slices"

// chains finds sums and differences of numbers that have several words, where
// each word takes the carry of the one below. Written word by word, such a step
// is a sum of two words, a second one that adds the carry, and two tests of
// whether they went beyond 64 bits. A processor does all that with one
// instruction, if the steps follow each other at once.
func (b *builder) chains() {
	if b.skips("carry") {
		return
	}
	b.sweep()
	for _, x := range b.Blocks {
		if len(x.Values) > 0 && b.steps(x) {
			b.sweep()
			b.gatherChains(x)
		}
	}
	b.sweep()
}

// steps turns the steps in a block into AddWith, SubWith and Over, and says
// whether there are any.
func (b *builder) steps(x *Block) bool {
	here := map[*Value]bool{}
	less := map[[2]*Value]*Value{} // the differences
	over := map[*Value]*Value{}    // the test of a sum, and the sum of a test
	of := map[*Value]*Value{}
	sums := func(v *Value) bool { return v.Size == 0 && here[v] }
	note := func(sum, test *Value) {
		if over[sum] == nil && test != x.If {
			over[sum], of[test] = test, sum
		}
	}
	carry := func(v *Value) bool { return isTruth(v) || of[v] != nil }
	// step reads v = Args[0] op Args[1] op a carry.
	type step struct {
		op       Op
		x, y, in *Value
	}
	steps := map[*Value]step{}
	turned := map[*Value][]*Value{}
	for _, v := range x.Values {
		here[v] = true
		switch {
		case v.Op == Sub && v.Size == 0:
			less[[2]*Value{v.Args[0], v.Args[1]}] = v
		case v.Op == Ult:
			p, q := v.Args[0], v.Args[1]
			if p.Op == Add && sums(p) && q.Op != Const && slices.Contains(p.Args, q) {
				note(p, v)
			} else if d := less[[2]*Value{p, q}]; d != nil {
				note(d, v)
			} else if q.Op == Const {
				// A constant is added that was to be taken away.
				for _, d := range x.Values {
					if d == v {
						break
					}
					if d.Op == Add && d.Size == 0 && d.Args[0] == p && isConst(d.Args[1], -q.Imm) && over[d] == nil {
						turned[d] = d.Args
						d.Op, d.Args = Sub, []*Value{p, q}
						note(d, v)
						break
					}
				}
			}
		case v.Op == Add && v.Size == 0:
			// The two carries of one step are never both there.
			for i, h := range v.Args {
				u := v.Args[1-i]
				a := of[h]
				// Something may have been added to the first one.
				var m, rest *Value
				if h.Op == Add && h.Size == 0 && h.uses == 1 && here[h] {
					for k, c := range h.Args {
						if of[c] != nil && c.Op == Ult {
							m, rest, h, a = h, h.Args[1-k], c, of[c]
							break
						}
					}
				}
				if a == nil || u.Op != Ult || h.uses != 1 || u.uses != 1 || of[u] == nil || steps[a].in != nil {
					continue
				}
				p, q := u.Args[0], u.Args[1]
				d := of[u]
				var in *Value
				if a.Op == Add && d == p {
					if in = other(p, a); in == nil || a.uses != 2+int32(truth(q == a)) {
						continue
					}
				} else if a.Op == Sub && d.Op == Sub && p == a && a.uses == 2 {
					in = q
				}
				if in == nil || !carry(in) {
					continue
				}
				steps[d] = step{map[Op]Op{Add: AddWith, Sub: SubWith}[a.Op], a.Args[0], a.Args[1], in}
				delete(of, u)
				if m != nil {
					over[d], of[m] = m, d
					v.Args = []*Value{rest, m}
				} else {
					over[d], of[v] = v, d
				}
				break
			}
		}
	}
	// The last step may have no carry of its own, and one word may be all.
	for _, v := range x.Values {
		if v.Size != 0 || steps[v].in != nil || of[v] != nil || v.Op != Add && v.Op != Sub {
			continue
		}
		for i, in := range v.Args {
			a := v.Args[1-i]
			if of[in] == nil || v.Op == Sub && i == 0 {
				continue
			}
			op := map[Op]Op{Add: AddWith, Sub: SubWith}[v.Op]
			if a.Op == v.Op && sums(a) && a.uses == 1 && steps[a].in == nil && of[a] == nil {
				steps[v] = step{op, a.Args[0], a.Args[1], in}
			} else if steps[of[in]].in != nil {
				steps[v] = step{op, a, b.zero(), in}
			}
			break
		}
	}
	found := false
	for v, s := range steps {
		if of[s.in] == nil && over[v] == nil {
			continue
		}
		v.Op, v.Args = s.op, []*Value{s.x, s.y, s.in}
		found = true
	}
	for _, v := range x.Values {
		sum := of[v]
		if sum == nil || sum.Op != AddWith && sum.Op != SubWith && !b.goesOn(x, v) {
			continue
		}
		v.Op, v.Args = Over, []*Value{sum}
		sum.Carries = true
	}
	for v, args := range turned {
		if v.Op == Sub && !v.Carries {
			v.Op, v.Args = Add, args
		}
	}
	return found
}

// other gives the word that is added to a in v.
func other(v, a *Value) *Value {
	switch a {
	case v.Args[0]:
		return v.Args[1]
	case v.Args[1]:
		return v.Args[0]
	}
	return nil
}

// goesOn says whether a step takes the carry v.
func (b *builder) goesOn(x *Block, v *Value) bool {
	return slices.ContainsFunc(x.Values, func(w *Value) bool {
		return (w.Op == AddWith || w.Op == SubWith) && w.Args[2] == v
	})
}

// zero gives a 0 that every block can use.
func (b *builder) zero() *Value {
	for _, v := range b.Blocks[0].Values {
		if v.Op == Const && v.Imm == 0 {
			return v
		}
	}
	first := b.Blocks[0]
	v := &Value{ID: b.id(), Op: Const, Block: first}
	at := slices.IndexFunc(first.Values, func(v *Value) bool { return v.Op != Param && v.Op != Start })
	first.Values = slices.Insert(first.Values, max(at, 0), v)
	return v
}

// gatherChains puts each carry behind its sum, and the step that takes it next,
// where the rest of the block allows that.
func (b *builder) gatherChains(x *Block) {
	unit := map[*Value]int{}
	members := map[int][]*Value{}
	at := map[*Value]int{}
	for i, v := range x.Values {
		at[v] = i
		unit[v] = i
		members[i] = []*Value{v}
	}
	// What acts keeps its order.
	before := map[*Value]*Value{}
	var acted *Value
	for _, v := range x.Values {
		if v.ordered() || v.Op == Load {
			if acted != nil {
				before[v] = acted
			}
			acted = v
		}
	}
	needs := func(v *Value, visit func(*Value)) {
		for _, a := range v.Args {
			if _, ok := at[a]; ok && a != v {
				visit(a)
			}
		}
		if v.Mem != nil {
			if _, ok := at[v.Mem]; ok {
				visit(v.Mem)
			}
		}
		if p := before[v]; p != nil {
			visit(p)
		}
	}
	// reaches says whether unit from needs unit to through others.
	reaches := func(from, to int) bool {
		seen := map[int]bool{from: true}
		todo := []int{from}
		for len(todo) > 0 {
			u := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			found := false
			for _, v := range members[u] {
				needs(v, func(a *Value) {
					w := unit[a]
					if w == to && u != from {
						found = true
					}
					if w != to && !seen[w] {
						seen[w] = true
						todo = append(todo, w)
					}
				})
			}
			if found {
				return true
			}
		}
		return false
	}
	join := func(first, next *Value) bool {
		p, q := unit[first], unit[next]
		if p == q || members[p][len(members[p])-1] != first || members[q][0] != next || reaches(q, p) {
			return false
		}
		for _, v := range members[q] {
			unit[v] = p
		}
		members[p] = append(members[p], members[q]...)
		delete(members, q)
		return true
	}
	for _, v := range x.Values {
		if v.Op == Over && !join(v.Args[0], v) {
			panic("a carry cannot follow its sum")
		}
	}
	for _, v := range x.Values {
		if v.Op == AddWith || v.Op == SubWith {
			if in := v.Args[2]; in.Op == Over {
				if _, ok := at[in]; ok {
					join(in, v)
				}
			}
		}
	}
	last := map[int]int{}
	for i, v := range x.Values {
		last[unit[v]] = i
	}
	done := map[int]bool{}
	out := make([]*Value, 0, len(x.Values))
	var put func(u int)
	put = func(u int) {
		if done[u] {
			return
		}
		done[u] = true
		for _, v := range members[u] {
			needs(v, func(a *Value) {
				if unit[a] != u {
					put(unit[a])
				}
			})
		}
		out = append(out, members[u]...)
	}
	for i, v := range x.Values {
		if u := unit[v]; last[u] == i {
			put(u)
		}
	}
	x.Values = out
}

// GoesOn says that v takes the carry in, and makes one of the same kind: that of
// a sum is not what processors keep for a difference.
func (v *Value) GoesOn(in *Value) bool {
	if in.Op != Over || v.Op != AddWith && v.Op != SubWith || v.Args[2] != in {
		return false
	}
	from := in.Args[0].Op
	return (from == Sub || from == SubWith) == (v.Op == SubWith)
}
