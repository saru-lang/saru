package kernel

import "fmt"

// inhabited refuses a data type with no finite value, because the rules
// assume that every sort has one. All claims of a module share an environment, so
// what it knew when none was found is remembered, as wellFormed does for terms.
func (e *Env) inhabited() error {
	stamp := formed{e, 0, len(e.Data), len(e.Opaque)}
	if f := e.finite.Load(); f != nil && *f == stamp {
		return nil
	}
	known := map[Sort]bool{}
	for changed := true; changed; {
		changed = false
		for s, d := range e.Data {
			if known[s] {
				continue
			}
			for _, v := range d.Variants {
				ok := true
				for _, f := range v.Fields {
					ok = ok && (f == Int || f == Bool || f.Elem() != "" || known[f] || e.Opaque[f])
				}
				if ok {
					known[s], changed = true, true
					break
				}
			}
		}
	}
	for s := range e.Data {
		if !known[s] {
			return fmt.Errorf("type %s has no finite value", s)
		}
	}
	e.finite.Store(&stamp)
	return nil
}

func (e *Env) sort(s Sort) bool {
	if in := s.Elem(); in != "" {
		return e.sort(in)
	}
	return s == Int || s == Bool || e.Data[s] != nil || e.Opaque[s]
}

// wellFormed looks once at a part that many terms share: a term remembers the
// environment it has passed in, and how much that environment then knew, since
// a name that was not yet defined passes as any function.
func (e *Env) wellFormed(t *Term) error {
	stamp := formed{e, len(e.Defs), len(e.Data), len(e.Opaque)}
	if f := t.formed.Load(); f != nil && *f == stamp {
		return nil
	}
	bad := func() error { return fmt.Errorf("malformed term with operator %d", t.Op) }
	for _, a := range t.Args {
		if a == nil {
			return bad()
		}
		if err := e.wellFormed(a); err != nil {
			return err
		}
	}
	is := func(result Sort, args ...Sort) bool {
		if t.Sort != result || len(t.Args) != len(args) {
			return false
		}
		for i, s := range args {
			if t.Args[i].Sort != s {
				return false
			}
		}
		return true
	}
	every := func(s Sort) bool {
		for _, a := range t.Args {
			if a.Sort != s {
				return false
			}
		}
		return t.Sort == s
	}
	arg := func(i int) Sort {
		if i < len(t.Args) {
			return t.Args[i].Sort
		}
		return ""
	}
	ok := e.sort(t.Sort)
	switch t.Op {
	case OpVar:
		ok = ok && t.Name != "" && len(t.Args) == 0
	case OpNum:
		ok = t.Num != nil && is(Int)
	case OpAdd:
		ok = every(Int)
	case OpAnd, OpOr:
		ok = every(Bool)
	case OpMul, OpDiv, OpMod:
		ok = is(Int, Int, Int)
	case OpIte:
		ok = ok && is(t.Sort, Bool, t.Sort, t.Sort)
	case OpTrue, OpFalse:
		ok = is(Bool)
	case OpNot:
		ok = is(Bool, Bool)
	case OpLe:
		ok = is(Bool, Int, Int)
	case OpEq:
		ok = arg(0) != Bool && is(Bool, arg(0), arg(0))
	case OpForall:
		ok = is(Bool, arg(0), Bool) && t.Args[0].Op == OpVar && IsBound(t.Args[0].Name)
	case OpLen:
		ok = arg(0).Elem() != "" && is(Int, arg(0))
	case OpAt:
		ok = arg(0).Elem() != "" && is(arg(0).Elem(), arg(0), Int)
	case OpSet:
		ok = arg(0).Elem() != "" && is(arg(0), arg(0), Int, arg(0).Elem())
	case OpEmpty:
		ok = ok && t.Sort.Elem() != "" && is(t.Sort)
	case OpPush:
		ok = arg(0).Elem() != "" && is(arg(0), arg(0), arg(0).Elem())
	case OpConcat:
		ok = arg(0).Elem() != "" && is(arg(0), arg(0), arg(0))
	case OpSlice:
		ok = arg(0).Elem() != "" && is(arg(0), arg(0), Int, Int)
	case OpRank:
		ok = is(Int, arg(0))
	case OpTag:
		ok = e.Data[arg(0)] != nil && is(Int, arg(0))
	case OpCon:
		d := e.Data[t.Sort]
		ok = d != nil && t.Variant >= 0 && t.Variant < len(d.Variants) && is(t.Sort, d.Variants[t.Variant].Fields...)
	case OpField:
		d := e.Data[arg(0)]
		ok = d != nil && t.Variant >= 0 && t.Variant < len(d.Variants) && t.Index >= 0 &&
			t.Index < len(d.Variants[t.Variant].Fields) && is(d.Variants[t.Variant].Fields[t.Index], arg(0))
	case OpApp:
		d := e.Defs[t.Name]
		if d == nil {
			ok = ok && t.Name != ""
			break
		}
		sorts := make([]Sort, len(d.Params))
		for i, p := range d.Params {
			sorts[i] = p.Sort
		}
		ok = is(d.Sort, sorts...)
	default:
		ok = false
	}
	if !ok {
		return bad()
	}
	t.formed.Store(&stamp)
	return nil
}

// formed is an environment and the number of its definitions, data and opaque
// sorts.
type formed struct {
	env                 *Env
	defs, data, opaques int
}
