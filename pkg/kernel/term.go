package kernel

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"sync"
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
func Forall(bound, body *Term) *Term {
	return &Term{Op: OpForall, Sort: Bool, Args: []*Term{bound, body}}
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
	for n := range t.Free() {
		if IsBound(n) {
			return false
		}
	}
	return true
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
	if t.Op == OpForall && m[t.Args[0].Name] != nil {
		inner := map[string]*Term{}
		for k, v := range m {
			if k != t.Args[0].Name {
				inner[k] = v
			}
		}
		return Forall(t.Args[0], t.Args[1].Subst(inner))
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
}{ids: map[string]int{}}

func intern(s string) int {
	interned.Lock()
	defer interned.Unlock()
	id, ok := interned.ids[s]
	if !ok {
		id = len(interned.ids) + 1
		interned.ids[s] = id
	}
	return id
}

func (t *Term) Key() int {
	if t.key != 0 {
		return t.key
	}
	switch {
	case t.Op == OpLe:
		t.key = intern("le:" + polyText(Sub(t.Args[1], t.Args[0]).Poly()))
	case t.Op == OpEq && t.Args[0].Sort != Int:
		a, b := t.Args[0].Key(), t.Args[1].Key()
		if a > b {
			a, b = b, a
		}
		t.key = intern(fmt.Sprintf("same:%d,%d", a, b))
	case t.Op == OpEq:
		x := polyText(Sub(t.Args[1], t.Args[0]).Poly())
		y := polyText(Sub(t.Args[0], t.Args[1]).Poly())
		if y < x {
			x = y
		}
		t.key = intern("eq:" + x)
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
		t.key = intern("poly:" + polyText(p))
	default:
		t.key = t.structKey()
	}
	return t.key
}

func (t *Term) structKey() int {
	var b strings.Builder
	fmt.Fprintf(&b, "%d:%s:%s:%d:%d", t.Op, t.Sort, t.Name, t.Variant, t.Index)
	for _, a := range t.Args {
		fmt.Fprintf(&b, ",%d", a.Key())
	}
	return intern(b.String())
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
	sort.Ints(keys)
	return keys
}

func polyText(p *Poly) string {
	var b strings.Builder
	b.WriteString(p.Const.String())
	for _, k := range p.Keys() {
		fmt.Fprintf(&b, "+%s*%d", p.Coef[k], k)
	}
	return b.String()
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
			sort.Slice(fs, func(a, b int) bool { return fs[a].Key() < fs[b].Key() })
			t, name := fs[0], fmt.Sprintf("mul:%d", fs[0].Key())
			for _, f := range fs[1:] {
				t, name = Mul(t, f), name+fmt.Sprintf(",%d", f.Key())
			}
			key := intern(name)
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
	t.Free()
	t.Key()
	if t.Sort == Int {
		t.Poly()
	}
	t.settled = true
}
