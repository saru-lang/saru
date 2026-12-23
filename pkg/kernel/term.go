package kernel

import (
	"cmp"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
)

// Sort names the kind of value a term denotes: int, bool, list[S] or a
// declared data type.
type Sort string

const (
	Int  Sort = "int"
	Bool Sort = "bool"
)

func ListOf(elem Sort) Sort { return "list[" + elem + "]" }

// Elem returns the element sort of a list sort, or "".
func (s Sort) Elem() Sort {
	if in, ok := strings.CutPrefix(string(s), "list["); ok {
		return Sort(in[:len(in)-1])
	}
	return ""
}

type Op uint8

const (
	OpVar Op = iota
	OpNum
	OpAdd
	OpMul
	OpDiv
	OpMod
	OpIte
	OpLen
	OpAt
	OpSet
	OpApp
	OpTrue
	OpFalse
	OpLe
	OpEq
	OpNot
	OpAnd
	OpOr
	OpForall
	OpCon
	OpField
	OpTag
	OpEmpty
	OpPush
	OpConcat
	OpSlice
	OpRank
)

type Term struct {
	Op   Op
	Sort Sort
	Name string
	Num  *big.Int
	Args []*Term
	// Variant and Index say which constructor and field OpCon and OpField use.
	Variant, Index int

	key  int
	poly *Poly
	free map[string]bool
	// depth is the number in the name of a quantifier's variable. For another
	// term it is 1 more than the largest one inside, once that is known.
	depth int
	// closed is 1 if no variable of a quantifier is free in the term and -1 if
	// one is, once that is known.
	closed int8

	settled bool
}

func Var(name string, s Sort) *Term { return &Term{Op: OpVar, Sort: s, Name: name} }
func Num(n int64) *Term             { return BigNum(big.NewInt(n)) }
func BigNum(n *big.Int) *Term       { return &Term{Op: OpNum, Sort: Int, Num: n} }
func Add(a ...*Term) *Term          { return &Term{Op: OpAdd, Sort: Int, Args: a} }
func Mul(a, b *Term) *Term          { return &Term{Op: OpMul, Sort: Int, Args: []*Term{a, b}} }
func Sub(a, b *Term) *Term          { return Add(a, Mul(Num(-1), b)) }
func Div(a, b *Term) *Term          { return &Term{Op: OpDiv, Sort: Int, Args: []*Term{a, b}} }
func Mod(a, b *Term) *Term          { return &Term{Op: OpMod, Sort: Int, Args: []*Term{a, b}} }
func Ite(c, a, b *Term) *Term       { return &Term{Op: OpIte, Sort: a.Sort, Args: []*Term{c, a, b}} }
func Len(l *Term) *Term             { return &Term{Op: OpLen, Sort: Int, Args: []*Term{l}} }
func At(l, i *Term) *Term           { return &Term{Op: OpAt, Sort: l.Sort.Elem(), Args: []*Term{l, i}} }
func Set(l, i, v *Term) *Term {
	return &Term{Op: OpSet, Sort: l.Sort, Args: []*Term{l, i, v}}
}
func Empty(s Sort) *Term { return &Term{Op: OpEmpty, Sort: s} }
func Push(l, x *Term) *Term {
	return &Term{Op: OpPush, Sort: l.Sort, Args: []*Term{l, x}}
}
func Concat(a, b *Term) *Term {
	return &Term{Op: OpConcat, Sort: a.Sort, Args: []*Term{a, b}}
}
func Slice(l, from, to *Term) *Term {
	return &Term{Op: OpSlice, Sort: l.Sort, Args: []*Term{l, from, to}}
}
func Con(data Sort, variant int, args ...*Term) *Term {
	return &Term{Op: OpCon, Sort: data, Variant: variant, Args: args}
}
func Field(t *Term, variant, index int, s Sort) *Term {
	return &Term{Op: OpField, Sort: s, Variant: variant, Index: index, Args: []*Term{t}}
}
func Tag(t *Term) *Term { return &Term{Op: OpTag, Sort: Int, Args: []*Term{t}} }

// Rank is a natural number that grows with the size of a value.
func Rank(t *Term) *Term { return &Term{Op: OpRank, Sort: Int, Args: []*Term{t}} }
func App(name string, s Sort, args ...*Term) *Term {
	return &Term{Op: OpApp, Sort: s, Name: name, Args: args}
}
func True() *Term          { return &Term{Op: OpTrue, Sort: Bool} }
func False() *Term         { return &Term{Op: OpFalse, Sort: Bool} }
func Le(a, b *Term) *Term  { return &Term{Op: OpLe, Sort: Bool, Args: []*Term{a, b}} }
func Lt(a, b *Term) *Term  { return Le(Add(a, Num(1)), b) }
func Eq(a, b *Term) *Term  { return &Term{Op: OpEq, Sort: Bool, Args: []*Term{a, b}} }
func And(a ...*Term) *Term { return &Term{Op: OpAnd, Sort: Bool, Args: a} }
func Or(a ...*Term) *Term  { return &Term{Op: OpOr, Sort: Bool, Args: a} }
func Implies(a, b *Term) *Term {
	return Or(Not(a), b)
}
func Iff(a, b *Term) *Term { return Or(And(a, b), And(Not(a), Not(b))) }
func Not(a *Term) *Term {
	switch a.Op {
	case OpNot:
		return a.Args[0]
	case OpTrue:
		return False()
	case OpFalse:
		return True()
	}
	return &Term{Op: OpNot, Sort: Bool, Args: []*Term{a}}
}

// Forall names its variable by how deep the quantifiers inside of it go, so
// that two formulas that differ only in such names are the same.
func Forall(bound, body *Term) *Term {
	depth := body.nested() + 1
	name := fmt.Sprintf("#%d", depth)
	for name != bound.Name && body.Free()[name] {
		depth++ // it belongs to a quantifier around this one
		name = fmt.Sprintf("#%d", depth)
	}
	if name != bound.Name {
		v := Var(name, bound.Sort)
		bound, body = v, body.Subst(map[string]*Term{bound.Name: v})
	}
	return &Term{Op: OpForall, Sort: Bool, Args: []*Term{bound, body}, depth: depth}
}

// nested gives the largest number that names a variable of a quantifier in t.
func (t *Term) nested() int {
	if t.depth == 0 {
		most := 0
		for _, a := range t.Args {
			most = max(most, a.nested())
		}
		t.depth = most + 1
		if t.Op == OpForall { // a proof from a file has it without its number
			n, _ := strconv.Atoi(strings.TrimPrefix(t.Args[0].Name, "#"))
			t.depth = max(most, n, 1)
		}
	}
	if t.Op == OpForall {
		return t.depth
	}
	return t.depth - 1
}

func IsBound(name string) bool { return strings.HasPrefix(name, "#") }

func (t *Term) Free() map[string]bool {
	if t.free != nil {
		return t.free
	}
	free := map[string]bool{}
	if t.Op == OpVar {
		free[t.Name] = true
	}
	for _, a := range t.Args {
		for n := range a.Free() {
			free[n] = true
		}
	}
	if t.Op == OpForall {
		delete(free, t.Args[0].Name)
	}
	t.free = free
	return free
}

func (t *Term) Closed() bool {
	if t.closed == 0 {
		t.closed = 1
		for n := range t.Free() {
			if IsBound(n) {
				t.closed = -1
			}
		}
	}
	return t.closed > 0
}

func (t *Term) Subst(m map[string]*Term) *Term {
	touched := false
	for n := range t.Free() {
		if m[n] != nil {
			touched = true
			break
		}
	}
	if !touched {
		return t
	}
	if t.Op == OpVar {
		return m[t.Name]
	}
	if t.Op == OpForall {
		bound, body := t.Args[0], t.Args[1]
		inner, clash := map[string]*Term{}, false
		for k, v := range m {
			if k != bound.Name && t.Free()[k] {
				inner[k], clash = v, clash || v.Free()[bound.Name]
			}
		}
		if clash {
			// What is put in speaks of another variable of the same name.
			apart := bound
			for clash = true; clash; {
				apart, clash = Var(apart.Name+"'", bound.Sort), body.Free()[apart.Name+"'"]
				for _, v := range inner {
					clash = clash || v.Free()[apart.Name+"'"]
				}
			}
			bound, body = apart, body.Subst(map[string]*Term{bound.Name: apart})
		}
		return Forall(bound, body.Subst(inner))
	}
	args := make([]*Term, len(t.Args))
	for i, a := range t.Args {
		args[i] = a.Subst(m)
	}
	return &Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Args: args, Variant: t.Variant, Index: t.Index}
}

var interned = struct {
	sync.Mutex
	ids map[string]int
	// places holds the place of each number, in blocks that never move, so
	// that reading one needs no lock.
	places [1 << 14]atomic.Pointer[[1 << 14]uint64]
}{ids: map[string]int{}}

// intern gives equal texts one number. Which one depends on what was asked
// for before, maybe by another goroutine. place does not: it is made from
// what the text means alone.
func intern(s string, place uint64) int {
	interned.Lock()
	defer interned.Unlock()
	id, ok := interned.ids[s]
	if !ok {
		id = len(interned.ids) + 1
		interned.ids[s] = id
		block := &interned.places[id>>14]
		if block.Load() == nil {
			block.Store(new([1 << 14]uint64))
		}
		block.Load()[id&(1<<14-1)] = place
	}
	return id
}

func placeOf(key int) uint64 { return interned.places[key>>14].Load()[key&(1<<14-1)] }

// Compare orders the keys of terms in the same way in every run.
func Compare(a, b int) int {
	return cmp.Or(cmp.Compare(placeOf(a), placeOf(b)), cmp.Compare(a, b))
}

func mix(h uint64, x uint64) uint64 {
	h = (h ^ x) * 0x9e3779b97f4a7c15
	return h ^ h>>32
}

func mixText(h uint64, s string) uint64 {
	for i := range len(s) {
		h = (h ^ uint64(s[i])) * 0x100000001b3
	}
	return mix(h, uint64(len(s)))
}

func (t *Term) Key() int {
	if t.key != 0 {
		return t.key
	}
	switch {
	case t.Op == OpLe:
		text, place := polyText(Sub(t.Args[1], t.Args[0]).Poly())
		t.key = intern("le:"+text, mix(place, 1))
	case t.Op == OpEq && t.Args[0].Sort != Int:
		a, b := t.Args[0].Key(), t.Args[1].Key()
		if a > b {
			a, b = b, a
		}
		t.key = intern(fmt.Sprintf("same:%d,%d", a, b), mix(placeOf(a)+placeOf(b), 2))
	case t.Op == OpEq:
		x, p := polyText(Sub(t.Args[1], t.Args[0]).Poly())
		y, q := polyText(Sub(t.Args[0], t.Args[1]).Poly())
		if y < x {
			x = y
		}
		t.key = intern("eq:"+x, mix(p+q, 3))
	case t.Sort == Int:
		p := t.Poly()
		if len(p.Coef) == 1 && p.Const.Sign() == 0 {
			for k, c := range p.Coef {
				if c.Cmp(big.NewInt(1)) == 0 {
					t.key = k
					return k
				}
			}
		}
		text, place := polyText(p)
		t.key = intern("poly:"+text, mix(place, 4))
	default:
		t.key = t.structKey()
	}
	return t.key
}

func (t *Term) structKey() int {
	var b strings.Builder
	fmt.Fprintf(&b, "%d:%s:%s:%d:%d", t.Op, t.Sort, t.Name, t.Variant, t.Index)
	place := mixText(5, b.String())
	for _, a := range t.Args {
		fmt.Fprintf(&b, ",%d", a.Key())
		place = mix(place, placeOf(a.Key()))
	}
	return intern(b.String(), place)
}

type Poly struct {
	Const *big.Int
	Coef  map[int]*big.Int
	Atoms map[int]*Term
}

func (p *Poly) add(q *Poly, scale *big.Int) {
	p.Const.Add(p.Const, new(big.Int).Mul(q.Const, scale))
	for k, c := range q.Coef {
		sum := new(big.Int).Mul(c, scale)
		if old := p.Coef[k]; old != nil {
			sum.Add(sum, old)
		}
		if sum.Sign() == 0 {
			delete(p.Coef, k)
			delete(p.Atoms, k)
			continue
		}
		p.Coef[k] = sum
		p.Atoms[k] = q.Atoms[k]
	}
}

func (p *Poly) Keys() []int {
	keys := make([]int, 0, len(p.Coef))
	for k := range p.Coef {
		keys = append(keys, k)
	}
	slices.SortFunc(keys, Compare)
	return keys
}

func polyText(p *Poly) (string, uint64) {
	var b strings.Builder
	b.WriteString(p.Const.String())
	place := mixText(6, b.String())
	for _, k := range p.Keys() {
		c := p.Coef[k].String()
		fmt.Fprintf(&b, "+%s*%d", c, k)
		place = mix(mixText(place, c), placeOf(k))
	}
	return b.String(), place
}

func newPoly() *Poly {
	return &Poly{Const: new(big.Int), Coef: map[int]*big.Int{}, Atoms: map[int]*Term{}}
}

func atomPoly(t *Term, key int) *Poly {
	p := newPoly()
	p.Coef[key] = big.NewInt(1)
	p.Atoms[key] = t
	return p
}

// Factors lists what a product multiplies. A term that is no product is its
// own only factor.
func (t *Term) Factors() []*Term {
	if t.Op != OpMul {
		return []*Term{t}
	}
	return append(t.Args[0].Factors(), t.Args[1].Factors()...)
}

func product(x, y *Poly) *Poly {
	out := newPoly()
	out.add(y, x.Const)
	rest := newPoly()
	rest.add(x, y.Const)
	rest.Const.SetInt64(0)
	out.add(rest, big.NewInt(1))
	for _, i := range x.Keys() {
		for _, j := range y.Keys() {
			fs := append(x.Atoms[i].Factors(), y.Atoms[j].Factors()...)
			slices.SortFunc(fs, func(a, b *Term) int { return Compare(a.Key(), b.Key()) })
			t, name, place := fs[0], fmt.Sprintf("mul:%d", fs[0].Key()), mix(7, placeOf(fs[0].Key()))
			for _, f := range fs[1:] {
				t, name, place = Mul(t, f), name+fmt.Sprintf(",%d", f.Key()), mix(place, placeOf(f.Key()))
			}
			key := intern(name, place)
			t.key = key
			out.add(atomPoly(t, key), new(big.Int).Mul(x.Coef[i], y.Coef[j]))
		}
	}
	return out
}

func (t *Term) Poly() *Poly {
	if t.poly != nil {
		return t.poly
	}
	p := newPoly()
	switch t.Op {
	case OpNum:
		p.Const.Set(t.Num)
	case OpAdd:
		for _, a := range t.Args {
			p.add(a.Poly(), big.NewInt(1))
		}
	case OpMul:
		p = product(t.Args[0].Poly(), t.Args[1].Poly())
	default:
		p = atomPoly(t, t.structKey())
	}
	t.poly = p
	return p
}

func (t *Term) String() string {
	arg := func(i int) string { return t.Args[i].String() }
	join := func(sep string) string {
		parts := make([]string, len(t.Args))
		for i := range t.Args {
			parts[i] = arg(i)
		}
		return strings.Join(parts, sep)
	}
	switch t.Op {
	case OpVar:
		return t.Name
	case OpNum:
		return t.Num.String()
	case OpAdd:
		return "(" + strings.ReplaceAll(join(" + "), "+ -", "- ") + ")"
	case OpMul:
		if t.Args[0].Op == OpNum && t.Args[0].Num.Cmp(big.NewInt(-1)) == 0 {
			return "-" + arg(1)
		}
		return join(" * ")
	case OpDiv:
		return "(" + join(" / ") + ")"
	case OpMod:
		return "(" + join(" % ") + ")"
	case OpIte:
		return "(" + arg(1) + " if " + arg(0) + " else " + arg(2) + ")"
	case OpLen:
		return "len(" + arg(0) + ")"
	case OpAt:
		return arg(0) + "[" + arg(1) + "]"
	case OpSet:
		return "set(" + join(", ") + ")"
	case OpApp:
		return t.Name + "(" + join(", ") + ")"
	case OpTrue:
		return "True"
	case OpFalse:
		return "False"
	case OpLe:
		return join(" <= ")
	case OpEq:
		return join(" == ")
	case OpNot:
		return "not (" + arg(0) + ")"
	case OpAnd:
		return "(" + join(" and ") + ")"
	case OpOr:
		return "(" + join(" or ") + ")"
	}
	switch t.Op {
	case OpCon:
		return fmt.Sprintf("%s.%d(%s)", t.Sort, t.Variant, join(", "))
	case OpField:
		return fmt.Sprintf("%s.%d.%d", arg(0), t.Variant, t.Index)
	case OpTag:
		return "tag(" + arg(0) + ")"
	case OpRank:
		return "size(" + arg(0) + ")"
	case OpEmpty:
		return "[]"
	case OpPush:
		return "(" + arg(0) + " + [" + arg(1) + "])"
	case OpConcat:
		return "(" + join(" + ") + ")"
	case OpSlice:
		return arg(0) + "[" + arg(1) + ":" + arg(2) + "]"
	}
	return "all(" + arg(1) + " for " + arg(0) + ")"
}

// Settle computes everything a term caches about itself, so that several
// goroutines may then read it.
func (t *Term) Settle() {
	if t.settled {
		return
	}
	for _, a := range t.Args {
		a.Settle()
	}
	t.Closed()
	t.nested()
	t.Key()
	if t.Sort == Int {
		t.Poly()
	}
	t.settled = true
}
