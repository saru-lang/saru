package kernel

import (
	"errors"
	"maps"
	"math/big"
)

// What computing one term may cost. A proof that needs more has to name steps
// between.
const (
	MaxSteps  = 1 << 22
	maxNested = 20000
	maxBits   = 1 << 16
)

var (
	errOpen = errors.New("the term has no single value")
	// ErrLarge says that more steps would be needed.
	ErrLarge = errors.New("the term takes too long to compute")
)

// record is a value of a data type.
type record struct {
	variant int
	fields  []any
}

// hidden stands for a field of a record or an argument of a call whose value the
// rules leave open, such as a function that is kept. What never looks at it does not
// depend on it, and what does is refused: that is where a variable or a field is
// read, two values are compared, and a value is written as a term.
type hidden struct{}

// part computes a field or an argument, which may be hidden.
func (m *machine) part(t *Term, at *frame) (any, error) {
	v, err := m.value(t, at)
	if err == errOpen {
		return hidden{}, nil
	}
	return v, err
}

// machine computes terms by the definitions of what they are made of. A value
// is a *big.Int, a bool, a []any, a record or a word.
type machine struct {
	env   *Env
	left  int
	depth int
	bits  map[*Def]atOnce // of the definitions that were called
	calls calls
}

// Value computes a term that has no variables, and gives the fact that says
// what it is. It refuses what the rules leave open, such as an element outside
// of a list, and what takes more steps than it is given. It also says how many
// it took.
func Value(env *Env, t *Term, steps int) (*Term, int, error) {
	if len(t.Free()) > 0 {
		return nil, 0, errOpen
	}
	m := &machine{env: env, left: steps, bits: map[*Def]atOnce{}, calls: calls{map[call]any{}, MaxSteps}}
	v, err := m.value(t, &frame{})
	took := steps - m.left
	if err != nil {
		return nil, took, err
	}
	if truth, ok := v.(bool); ok {
		if truth {
			return t, took, nil
		}
		return Not(t), took, nil
	}
	is := (&writer{env, map[*any]*Term{}}).literal(v, t.Sort)
	if is == nil {
		return nil, took, errOpen
	}
	return Eq(t, is), took, nil
}

// writer writes values as terms. It remembers the records it has written, because one may stand
// in many places of another.
type writer struct {
	env     *Env
	written map[*any]*Term // by the first of its fields
}

// literal writes a value as a term, or gives nil if a part of it is hidden.
func (w *writer) literal(v any, s Sort) *Term {
	switch v := v.(type) {
	case *big.Int:
		return BigNum(v)
	case bool:
		if v {
			return True()
		}
		return False()
	case []any:
		list := Empty(s)
		for _, x := range v {
			is := w.literal(x, s.Elem())
			if is == nil {
				return nil
			}
			list = Push(list, is)
		}
		return list
	case hidden:
		return nil
	case word:
		return App(floatWith, s, BigNum(new(big.Int).SetUint64(v.bits)))
	}
	r := v.(record)
	if len(r.fields) == 0 {
		return Con(s, r.variant)
	}
	if old, done := w.written[&r.fields[0]]; done {
		return old
	}
	args := make([]*Term, len(r.fields))
	var out *Term
	for i, f := range r.fields {
		if args[i] = w.literal(f, w.env.Data[s].Variants[r.variant].Fields[i]); args[i] == nil {
			break
		}
	}
	if args[len(args)-1] != nil {
		out = Con(s, r.variant, args...)
	}
	w.written[&r.fields[0]] = out
	return out
}

// frame holds what the variables of a definition stand for in one call, and
// the values found in it: a name for a part stands in every place that uses it.
type frame struct {
	vars  map[string]any
	found map[int]any
}

func (m *machine) spend(steps int) error {
	if m.left -= steps; m.left < 0 || m.depth > maxNested {
		return ErrLarge
	}
	return nil
}

func (m *machine) number(t *Term, at *frame) (*big.Int, error) {
	v, err := m.value(t, at)
	if err != nil {
		return nil, err
	}
	return v.(*big.Int), nil
}

func (m *machine) list(t *Term, at *frame) ([]any, error) {
	v, err := m.value(t, at)
	if err != nil {
		return nil, err
	}
	l := v.([]any)
	return l, m.spend(len(l) / 4)
}

func (m *machine) truth(t *Term, at *frame) (bool, error) {
	v, err := m.value(t, at)
	if err != nil {
		return false, err
	}
	return v.(bool), nil
}

// place gives i as a place in a list of n elements.
func place(i *big.Int, n int) (int, error) {
	if i.Sign() < 0 || i.Cmp(big.NewInt(int64(n))) >= 0 {
		return 0, errOpen
	}
	return int(i.Int64()), nil
}

func (m *machine) value(t *Term, at *frame) (any, error) {
	deep := false
	for _, a := range t.Args {
		deep = deep || len(a.Args) > 0
	}
	if !deep {
		return m.work(t, at)
	}
	key := t.Key()
	if v, ok := at.found[key]; ok {
		return v, nil
	}
	v, err := m.work(t, at)
	if err == nil {
		if at.found == nil {
			at.found = map[int]any{}
		}
		at.found[key] = v
	}
	return v, err
}

func (m *machine) work(t *Term, at *frame) (any, error) {
	m.depth++
	defer func() { m.depth-- }()
	if err := m.spend(1); err != nil {
		return nil, err
	}
	switch t.Op {
	case OpVar:
		if v, ok := at.vars[t.Name]; ok && v != (hidden{}) {
			return v, nil
		}
	case OpNum:
		return t.Num, nil
	case OpTrue, OpFalse:
		return t.Op == OpTrue, nil
	case OpAdd:
		sum := new(big.Int)
		for _, a := range t.Args {
			x, err := m.number(a, at)
			if err != nil {
				return nil, err
			}
			sum.Add(sum, x)
		}
		return sum, m.spend(sum.BitLen() / 64)
	case OpMul, OpDiv, OpMod, OpLe:
		return m.arith(t, at)
	case OpNot:
		x, err := m.truth(t.Args[0], at)
		return !x, err
	case OpAnd, OpOr:
		stop := t.Op == OpOr
		for _, a := range t.Args {
			if x, err := m.truth(a, at); err != nil || x == stop {
				return x, err
			}
		}
		return !stop, nil
	case OpIte:
		yes, err := m.truth(t.Args[0], at)
		if err != nil {
			return nil, err
		}
		if yes {
			return m.value(t.Args[1], at)
		}
		return m.value(t.Args[2], at)
	case OpEq:
		x, err := m.value(t.Args[0], at)
		if err != nil {
			return nil, err
		}
		y, err := m.value(t.Args[1], at)
		if err != nil {
			return nil, err
		}
		return m.alike(x, y)
	case OpForall:
		return m.every(t, at)
	case OpApp:
		return m.call(t, at)
	case OpTag:
		x, err := m.value(t.Args[0], at)
		if err != nil {
			return nil, err
		}
		return big.NewInt(int64(x.(record).variant)), nil
	case OpField:
		x, err := m.value(t.Args[0], at)
		if err != nil {
			return nil, err
		}
		if r := x.(record); r.variant == t.Variant && r.fields[t.Index] != (hidden{}) {
			return r.fields[t.Index], nil
		}
	case OpCon:
		r := record{t.Variant, make([]any, len(t.Args))}
		for i, a := range t.Args {
			x, err := m.part(a, at)
			if err != nil {
				return nil, err
			}
			r.fields[i] = x
		}
		return r, nil
	case OpEmpty:
		return []any(nil), nil
	case OpLen, OpAt, OpSet, OpPush, OpConcat, OpSlice:
		return m.lists(t, at)
	}
	return nil, errOpen
}

func (m *machine) arith(t *Term, at *frame) (any, error) {
	x, err := m.number(t.Args[0], at)
	if err != nil {
		return nil, err
	}
	y, err := m.number(t.Args[1], at)
	if err != nil {
		return nil, err
	}
	switch {
	case t.Op == OpLe:
		return x.Cmp(y) <= 0, nil
	case t.Op == OpMul:
		if x.BitLen()+y.BitLen() > maxBits {
			return nil, ErrLarge
		}
		return new(big.Int).Mul(x, y), m.spend(x.BitLen()/64 + x.BitLen()/64*(y.BitLen()/64)/4)
	case y.Sign() <= 0:
		return nil, errOpen
	case t.Op == OpDiv:
		return new(big.Int).Div(x, y), m.spend(x.BitLen() / 64)
	}
	return new(big.Int).Mod(x, y), m.spend(x.BitLen() / 64)
}

func (m *machine) call(t *Term, at *frame) (any, error) {
	def := m.env.Defs[t.Name]
	if def == nil || def.Body == nil {
		if v, is, err := m.float(t, at); is {
			return v, err
		}
		return nil, errOpen
	}
	in := make(map[string]any, len(t.Args))
	for i, a := range t.Args {
		x, err := m.part(a, at)
		if err != nil {
			return nil, err
		}
		in[def.Params[i].Name] = x
	}
	compute, met := m.bits[def]
	if !met {
		compute = bitwise(def)
		m.bits[def] = compute
	}
	if compute != nil {
		x, known := in[def.Params[0].Name].(*big.Int)
		y, both := in[def.Params[len(in)-1].Name].(*big.Int)
		if known && both {
			if v := compute(x, y); v != nil {
				return v, m.spend((v.BitLen() + x.BitLen() + y.BitLen()) / 64)
			}
		}
	}
	name, known := def.named(in)
	if !known {
		return m.value(def.Body, &frame{vars: in})
	}
	if v, done := m.calls.values[name]; done {
		return v, nil
	}
	v, err := m.value(def.Body, &frame{vars: in})
	if err == nil {
		m.calls.keep(name, v)
	}
	return v, err
}

// pushed gives a list to which elements were added one by one, as those of a
// text are, with one copy for all of them.
func (m *machine) pushed(t *Term, at *frame) (any, error) {
	var last []*Term
	for ; t.Op == OpPush; t = t.Args[0] {
		last = append(last, t.Args[1])
	}
	l, err := m.list(t, at)
	if err != nil {
		return nil, err
	}
	out := append(make([]any, 0, len(l)+len(last)), l...)
	for i := len(last) - 1; i >= 0; i-- {
		x, err := m.value(last[i], at)
		if err != nil {
			return nil, err
		}
		out = append(out, x)
	}
	return out, m.spend(len(last))
}

func (m *machine) lists(t *Term, at *frame) (any, error) {
	if t.Op == OpPush {
		return m.pushed(t, at)
	}
	l, err := m.list(t.Args[0], at)
	if err != nil {
		return nil, err
	}
	n := len(l)
	switch t.Op {
	case OpLen:
		return big.NewInt(int64(n)), nil
	case OpConcat:
		r, err := m.list(t.Args[1], at)
		return append(l[:n:n], r...), err
	}
	i, err := m.number(t.Args[1], at)
	if err != nil {
		return nil, err
	}
	if t.Op == OpSlice {
		j, err := m.number(t.Args[2], at)
		if err != nil {
			return nil, err
		}
		if j.Cmp(i) <= 0 { // ListLen says so, wherever the two are
			return []any{}, nil
		}
		from, err := place(i, n+1)
		if err != nil {
			return nil, err
		}
		to, err := place(j, n+1)
		if err != nil {
			return nil, err
		}
		return l[from:to:to], nil
	}
	k, err := place(i, n)
	if err != nil {
		return nil, err
	}
	if t.Op == OpAt {
		return l[k], nil
	}
	x, err := m.value(t.Args[2], at)
	set := append([]any(nil), l...)
	set[k] = x
	return set, err
}

func (m *machine) alike(x, y any) (bool, error) {
	if err := m.spend(1); err != nil {
		return false, err
	}
	if x == (hidden{}) || y == (hidden{}) {
		return false, errOpen
	}
	var a, b []any
	switch x := x.(type) {
	case *big.Int:
		return x.Cmp(y.(*big.Int)) == 0, nil
	case bool:
		return x == y.(bool), nil
	case word:
		return x == y.(word), nil
	case []any:
		a, b = x, y.([]any)
	case record:
		if x.variant != y.(record).variant {
			return false, nil
		}
		a, b = x.fields, y.(record).fields
	}
	if len(a) != len(b) {
		return false, nil
	}
	for i := range a {
		if same, err := m.alike(a[i], b[i]); err != nil || !same {
			return false, err
		}
	}
	return true, nil
}

// every decides a statement about all numbers that lets go of those below one
// bound and of those from another on: forall k: k < a or b <= k or ….
func (m *machine) every(t *Term, at *frame) (any, error) {
	k, body := t.Args[0], t.Args[1]
	if k.Sort != Int || body.Op != OpOr {
		return nil, errOpen
	}
	var from, to *big.Int
	for _, a := range body.Args {
		// a says that 0 <= b, where b counts k once.
		b := difference(a)
		if b == nil {
			continue
		}
		p := b.Poly()
		c := p.Of(k.Key())
		once := c != nil && c.IsInt64() && (c.Int64() == 1 || c.Int64() == -1)
		for _, x := range p.Parts {
			once = once && (x.Key == k.Key() || !x.Atom.Free()[k.Name])
		}
		if !once {
			continue
		}
		zero := map[string]*Term{k.Name: Num(0)}
		x, err := m.number(b.Subst(zero), at)
		if err != nil {
			continue
		}
		if c.Sign() < 0 && from == nil { // holds up to k == x
			from = new(big.Int).Add(x, big.NewInt(1))
		} else if c.Sign() > 0 && to == nil { // holds from k == -x on
			to = new(big.Int).Neg(x)
		}
	}
	if from == nil || to == nil {
		return nil, errOpen
	}
	in := maps.Clone(at.vars)
	if in == nil {
		in = map[string]any{}
	}
	for i := from; i.Cmp(to) < 0; i = new(big.Int).Add(i, big.NewInt(1)) {
		in[k.Name] = i
		if yes, err := m.truth(body, &frame{vars: in}); err != nil || !yes {
			return false, err
		}
	}
	return true, nil
}
