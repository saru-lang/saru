package kernel

import (
	"cmp"
	"crypto/sha256"
	"fmt"
	"maps"
	"math"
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
	print   [sha256.Size]byte
	// formed tells the environment in which the term was last found well formed.
	formed atomic.Pointer[formed]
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

var none = map[string]bool{}

// Calls gives the name of each def that t applies, some more than once.
func (t *Term) Calls(visit func(name string)) {
	seen := map[*Term]bool{}
	var in func(t *Term)
	in = func(t *Term) {
		if t == nil || seen[t] {
			return
		}
		seen[t] = true
		if t.Op == OpApp {
			visit(t.Name)
		}
		for _, a := range t.Args {
			in(a)
		}
	}
	in(t)
}

// Free gives the variables of a term. Terms share these sets.
func (t *Term) Free() map[string]bool {
	if t.free != nil {
		return t.free
	}
	free := none
	for _, a := range t.Args {
		more := a.Free()
		if len(free) < len(more) {
			free, more = more, free
		}
		for n := range more {
			if !free[n] {
				free = maps.Clone(free)
				maps.Copy(free, more)
				break
			}
		}
	}
	switch {
	case t.Op == OpVar:
		free = map[string]bool{t.Name: true}
	case t.Op == OpForall && free[t.Args[0].Name]:
		free = maps.Clone(free)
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

// Subst puts terms in the place of variables. A part that stands in several places is done
// once, and stands in as many afterwards.
func (t *Term) Subst(m map[string]*Term) *Term { return t.subst(m, map[*Term]*Term{}) }

func (t *Term) subst(m map[string]*Term, done map[*Term]*Term) *Term {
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
	if old := done[t]; old != nil {
		return old
	}
	out := t.replaced(m, done)
	done[t] = out
	return out
}

func (t *Term) replaced(m map[string]*Term, done map[*Term]*Term) *Term {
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
		args[i] = a.subst(m, done)
	}
	return &Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Args: args, Variant: t.Variant, Index: t.Index}
}

// interned numbers texts. It has many parts, so that goroutines seldom wait for
// each other.
var interned [1 << partBits]struct {
	sync.Mutex
	ids map[string]int
	_   [48]byte // keeps the locks of two parts out of one cache line
}

const (
	partBits = 6
	// The low bits of a number tell apart what the others do not.
	countBits = 23
)

// intern gives equal texts one number. place is a hash of what the text means,
// and the number starts with it. So the order of numbers does not depend on
// what was asked for before, maybe by another goroutine, and a search takes
// the same course in every run.
func intern(s string, place uint64) int { return internBytes([]byte(s), place) }

func internBytes(s []byte, place uint64) int {
	part := &interned[place>>(64-partBits)]
	part.Lock()
	defer part.Unlock()
	id, ok := part.ids[string(s)]
	if !ok {
		if part.ids == nil {
			part.ids = map[string]int{}
		}
		count := len(part.ids) + 1
		if count >= 1<<countBits {
			panic("too many terms")
		}
		id = int(place>>(countBits+1)<<countBits) | count
		part.ids[string(s)] = id
	}
	return id
}

func placeOf(key int) uint64 { return uint64(key >> countBits) }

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
		t.key = polyKey("le:", less(t.Args[1], t.Args[0]), 1, false)
	case t.Op == OpEq && t.Args[0].Sort != Int:
		a, b := t.Args[0].Key(), t.Args[1].Key()
		if a > b {
			a, b = b, a
		}
		var room [48]byte
		text := strconv.AppendInt(append(strconv.AppendInt(append(room[:0], "same:"...), int64(a), 10), ','), int64(b), 10)
		t.key = internBytes(text, mix(placeOf(a)+placeOf(b), 2))
	case t.Op == OpEq:
		t.key = polyKey("eq:", less(t.Args[1], t.Args[0]), 3, true)
	case t.Sort == Int:
		p := t.Poly()
		if len(p.Parts) == 1 && p.Const.Sign() == 0 && p.Parts[0].By.Cmp(unit) == 0 {
			t.key = p.Parts[0].Key
			return t.key
		}
		t.key = polyKey("poly:", p, 4, false)
	default:
		t.key = t.structKey()
	}
	return t.key
}

func (t *Term) structKey() int {
	var room [256]byte
	b := strconv.AppendInt(room[:0], int64(t.Op), 10)
	b = append(append(b, ':'), t.Sort...)
	b = append(append(b, ':'), t.Name...)
	b = strconv.AppendInt(append(b, ':'), int64(t.Variant), 10)
	b = strconv.AppendInt(append(b, ':'), int64(t.Index), 10)
	place := uint64(5)
	for _, c := range b {
		place = (place ^ uint64(c)) * 0x100000001b3
	}
	place = mix(place, uint64(len(b)))
	for _, a := range t.Args {
		b = strconv.AppendInt(append(b, ','), int64(a.Key()), 10)
		place = mix(place, placeOf(a.Key()))
	}
	return internBytes(b, place)
}

// Poly is a number plus multiples of terms that are no sums. Its parts are in
// the order of their keys, none is 0, and neither they nor their numbers are
// ever changed: other sums share them.
type Poly struct {
	Const *big.Int
	Parts []Part
}

type Part struct {
	Key  int
	By   *big.Int
	Atom *Term
}

var unit, minus = big.NewInt(1), big.NewInt(-1)

// Of gives the number of times that a term is in the sum, or nil.
func (p *Poly) Of(key int) *big.Int {
	i, ok := slices.BinarySearchFunc(p.Parts, key, func(x Part, k int) int { return x.Key - k })
	if !ok {
		return nil
	}
	return p.Parts[i].By
}

func times(a, by *big.Int) *big.Int {
	switch {
	case by == unit:
		return a
	case a == unit:
		return by
	case a == minus && by == minus:
		return unit
	}
	return new(big.Int).Mul(a, by)
}

// plus gives p + q*by.
func (p *Poly) plus(q *Poly, by *big.Int) *Poly {
	out := &Poly{Const: p.Const}
	if q.Const.Sign() != 0 {
		out.Const = new(big.Int).Add(p.Const, times(q.Const, by))
	}
	if by.Sign() == 0 || len(q.Parts) == 0 {
		out.Parts = p.Parts
		return out
	}
	if by == unit && len(p.Parts) == 0 {
		out.Parts = q.Parts
		return out
	}
	out.Parts = make([]Part, 0, len(p.Parts)+len(q.Parts))
	i := 0
	for _, x := range q.Parts {
		for i < len(p.Parts) && p.Parts[i].Key < x.Key {
			out.Parts = append(out.Parts, p.Parts[i])
			i++
		}
		if i < len(p.Parts) && p.Parts[i].Key == x.Key {
			if sum := new(big.Int).Add(p.Parts[i].By, times(x.By, by)); sum.Sign() != 0 {
				out.Parts = append(out.Parts, Part{x.Key, sum, x.Atom})
			}
			i++
			continue
		}
		out.Parts = append(out.Parts, Part{x.Key, times(x.By, by), x.Atom})
	}
	out.Parts = append(out.Parts, p.Parts[i:]...)
	return out
}

// less gives the sum b - a.
func less(b, a *Term) *Poly { return b.Poly().plus(a.Poly(), minus) }

// polyKey gives equal sums one number. If either is set, so have two of which
// one is the negative of the other.
func polyKey(name string, p *Poly, kind uint64, either bool) int {
	flip := either && (len(p.Parts) > 0 && p.Parts[0].By.Sign() < 0 || len(p.Parts) == 0 && p.Const.Sign() < 0)
	var room [256]byte
	b := append(room[:0], name...)
	var one, other uint64
	number := func(n *big.Int) {
		from := len(b)
		if n.IsInt64() && n.Int64() != math.MinInt64 {
			x := n.Int64()
			if flip {
				x = -x
			}
			b = strconv.AppendInt(b, x, 10)
		} else if flip {
			b = new(big.Int).Neg(n).Append(b, 10)
		} else {
			b = n.Append(b, 10)
		}
		text := b[from:]
		turned := 0
		if text[0] == '-' {
			text, turned = text[1:], 1
		}
		h := uint64(7)
		for _, c := range text {
			h = (h ^ uint64(c)) * 0x100000001b3
		}
		if n.Sign() == 0 {
			one, other = h, h
			return
		}
		one, other = mix(h, uint64(turned)), mix(h, uint64(1-turned))
	}
	number(p.Const)
	x, y := one, other
	for _, q := range p.Parts {
		b = append(b, '+')
		number(q.By)
		b = append(b, '*')
		b = strconv.AppendInt(b, int64(q.Key), 10)
		x, y = x+mix(one, placeOf(q.Key)), y+mix(other, placeOf(q.Key))
	}
	if either {
		x += y // a sum is 0 whenever its negative is
	}
	return internBytes(b, mix(x, kind))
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
	switch {
	case len(x.Parts) == 0:
		return (&Poly{Const: new(big.Int)}).plus(y, x.Const)
	case len(y.Parts) == 0:
		return (&Poly{Const: new(big.Int)}).plus(x, y.Const)
	}
	out := (&Poly{Const: new(big.Int)}).plus(y, x.Const).plus(&Poly{new(big.Int), x.Parts}, y.Const)
	// The products of the parts are gathered first and summed up once, as a
	// sum of n parts would otherwise be written out n times.
	var parts []Part
	at := map[int]int{}
	factors := make([][]*Term, len(y.Parts))
	for j, b := range y.Parts {
		factors[j] = b.Atom.Factors()
	}
	var name []byte
	for _, a := range x.Parts {
		left := a.Atom.Factors()
		for j, b := range y.Parts {
			fs := append(append(make([]*Term, 0, len(left)+len(factors[j])), left...), factors[j]...)
			slices.SortFunc(fs, func(a, b *Term) int { return cmp.Compare(a.Key(), b.Key()) })
			name = strconv.AppendInt(append(name[:0], "mul:"...), int64(fs[0].Key()), 10)
			place := mix(7, placeOf(fs[0].Key()))
			for _, f := range fs[1:] {
				name = strconv.AppendInt(append(name, ','), int64(f.Key()), 10)
				place = mix(place, placeOf(f.Key()))
			}
			key := internBytes(name, place)
			by := times(a.By, b.By)
			if k, ok := at[key]; ok {
				parts[k].By = new(big.Int).Add(parts[k].By, by)
				continue
			}
			t := fs[0]
			for _, f := range fs[1:] {
				t = Mul(t, f)
			}
			t.key = key
			at[key] = len(parts)
			parts = append(parts, Part{key, by, t})
		}
	}
	slices.SortFunc(parts, func(a, b Part) int { return cmp.Compare(a.Key, b.Key) })
	parts = slices.DeleteFunc(parts, func(p Part) bool { return p.By.Sign() == 0 })
	return out.plus(&Poly{new(big.Int), parts}, unit)
}

// summed adds polynomials up.
func summed(ps []*Poly) *Poly {
	if len(ps) == 1 {
		return ps[0]
	}
	out := &Poly{Const: new(big.Int)}
	n := 0
	for _, q := range ps {
		out.Const.Add(out.Const, q.Const)
		n += len(q.Parts)
	}
	parts := make([]Part, 0, n)
	for _, q := range ps {
		parts = append(parts, q.Parts...)
	}
	slices.SortStableFunc(parts, func(a, b Part) int { return cmp.Compare(a.Key, b.Key) })
	for _, x := range parts {
		if k := len(out.Parts) - 1; k >= 0 && out.Parts[k].Key == x.Key {
			out.Parts[k].By = new(big.Int).Add(out.Parts[k].By, x.By)
			continue
		}
		out.Parts = append(out.Parts, x)
	}
	out.Parts = slices.DeleteFunc(out.Parts, func(x Part) bool { return x.By.Sign() == 0 })
	return out
}

func (t *Term) Poly() *Poly {
	if t.poly != nil {
		return t.poly
	}
	var p *Poly
	switch t.Op {
	case OpNum:
		p = &Poly{Const: t.Num}
	case OpAdd:
		// A long sum is a tree of sums. Their parts are summed up once, and
		// the sums inside keep no sum of their own, but for one that stands there twice.
		var addends []*Poly
		seen := map[*Term]bool{}
		var gather func(u *Term)
		gather = func(u *Term) {
			if u.Op != OpAdd || u.poly != nil || seen[u] {
				addends = append(addends, u.Poly())
				return
			}
			seen[u] = true
			for _, a := range u.Args {
				gather(a)
			}
		}
		for _, a := range t.Args {
			gather(a)
		}
		p = summed(addends)
	case OpMul:
		p = product(t.Args[0].Poly(), t.Args[1].Poly())
	default:
		p = &Poly{new(big.Int), []Part{{t.structKey(), unit, t}}}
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
	t.print = t.digest()
	t.settled = true
}

// Print tells the term from every other one that is written in another way.
// Settling computes it once for all who ask.
func (t *Term) Print() [sha256.Size]byte {
	if t.settled {
		return t.print
	}
	return t.digest()
}

func (t *Term) digest() [sha256.Size]byte {
	var room [512]byte
	b := append(room[:0], byte(t.Op))
	b = strconv.AppendInt(b, int64(t.Variant), 10)
	b = strconv.AppendInt(append(b, ' '), int64(t.Index), 10)
	b = append(append(b, ' '), t.Sort...)
	b = append(append(b, 0), t.Name...)
	b = append(b, 0)
	if t.Num != nil {
		b = t.Num.Append(b, 16)
	}
	b = append(b, 0)
	b = strconv.AppendInt(b, int64(len(t.Args)), 10)
	for _, a := range t.Args {
		print := a.Print()
		b = append(append(b, 0), print[:]...)
	}
	return sha256.Sum256(b)
}
