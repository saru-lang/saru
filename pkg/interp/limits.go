package interp

import (
	"math"
	"math/big"
	"math/bits"
	"slices"

	"github.com/saru-lang/saru/pkg/core"
)

// extent is the numbers from low to high, and any if one is nil.
type extent struct{ low, high *big.Int }

var (
	leastInt = big.NewInt(math.MinInt64)
	mostInt  = big.NewInt(math.MaxInt64)
	// mostLen is more than any list in memory has.
	mostLen = new(big.Int).Lsh(big.NewInt(1), 60)
	zero    = new(big.Int)
	one     = big.NewInt(1)
)

func (x extent) open() bool { return x.low == nil || x.high == nil }

func (x extent) fits() bool {
	return !x.open() && x.low.Cmp(leastInt) >= 0 && x.high.Cmp(mostInt) <= 0
}

// over gives the least and the most of some numbers.
func over(ns ...*big.Int) extent {
	return extent{slices.MinFunc(ns, (*big.Int).Cmp), slices.MaxFunc(ns, (*big.Int).Cmp)}
}

// limits has what is known of the numbers that an expression is made of. Each of these goes
// by its text.
type limits struct {
	home  string
	prog  *core.Program
	known map[string]extent
	// atoms has these numbers in the order in which they were met.
	atoms map[string]*core.Expr
	order []string
	// under has, for a number, others that it is not above, with what to add to them.
	under map[string][]offset
}

type offset struct {
	of  string
	add *big.Int
}

func (l *limits) atom(e *core.Expr) string {
	text := inWords(e, l.home)
	if text == "" {
		return ""
	}
	if l.atoms[text] == nil {
		l.atoms[text] = e
		l.order = append(l.order, text)
		l.known[text] = l.natural(e)
	}
	return text
}

// natural gives what a number always is.
func (l *limits) natural(e *core.Expr) extent {
	x := extent{leastInt, mostInt}
	switch {
	case e.Kind == core.Len:
		return extent{zero, mostLen}
	case e.Type != nil && e.Type.Octet:
		return extent{zero, mostByte}
	case e.Kind == core.Call:
		s := l.prog.Spec(e.Name)
		if s == nil {
			return x
		}
		of := &limits{home: l.home, prog: l.prog, known: map[string]extent{s.Result.Name: x}, atoms: map[string]*core.Expr{s.Result.Name: {}}, under: map[string][]offset{}}
		for _, c := range s.Checks {
			of.learn(c)
		}
		return of.known[s.Result.Name]
	}
	return x
}

// straight takes a number apart into an atom, or "" for none, and what is added to it.
func (l *limits) straight(e *core.Expr) (atom string, add *big.Int, ok bool) {
	switch e.Kind {
	case core.Num:
		return "", e.Num, true
	case core.Neg:
		if e.Args[0].Kind == core.Num {
			return "", new(big.Int).Neg(e.Args[0].Num), true
		}
		return "", nil, false
	case core.Add, core.Sub:
		a, x, ok := l.straight(e.Args[0])
		b, y, also := l.straight(e.Args[1])
		if !ok || !also || b != "" && (a != "" || e.Kind == core.Sub) {
			return "", nil, false
		}
		if e.Kind == core.Sub {
			return a, new(big.Int).Sub(x, y), true
		}
		return a + b, new(big.Int).Add(x, y), true
	case core.Mul, core.Div, core.Mod, core.Cond:
		return "", nil, false
	}
	a := l.atom(e)
	return a, zero, a != ""
}

// learn takes in what a condition says of single numbers.
func (l *limits) learn(e *core.Expr) {
	no := e.Kind == core.Not
	of := e
	if no {
		of = e.Args[0]
	}
	switch {
	case !no && of.Kind == core.And, no && of.Kind == core.Or:
		for _, a := range of.Args {
			if no {
				a = not(a)
			}
			l.learn(a)
		}
		return
	case !no && of.Kind == core.Eq && of.Args[0].Type != nil && of.Args[0].Type.IsInt():
		l.atMost(of.Args[0], of.Args[1], zero)
		l.atMost(of.Args[1], of.Args[0], zero)
	case of.Kind == core.Lt && !no:
		l.atMost(of.Args[0], of.Args[1], one)
	case of.Kind == core.Le && !no:
		l.atMost(of.Args[0], of.Args[1], zero)
	case of.Kind == core.Lt:
		l.atMost(of.Args[1], of.Args[0], zero)
	case of.Kind == core.Le:
		l.atMost(of.Args[1], of.Args[0], one)
	}
}

// atMost takes in that a + by is not above b.
func (l *limits) atMost(a, b *core.Expr, by *big.Int) {
	x, p, ok := l.straight(a)
	y, q, also := l.straight(b)
	if !ok || !also {
		return
	}
	add := new(big.Int).Sub(q, p)
	add.Sub(add, by) // x <= y + add
	switch {
	case x != "" && y != "":
		l.under[x] = append(l.under[x], offset{y, add})
	case x != "":
		k := l.known[x]
		if k.high == nil || add.Cmp(k.high) < 0 {
			k.high = add
		}
		l.known[x] = k
	case y != "":
		k, low := l.known[y], new(big.Int).Neg(add)
		if k.low == nil || low.Cmp(k.low) > 0 {
			k.low = low
		}
		l.known[y] = k
	}
}

// of gives what a number may be, if at is what may be of its atoms.
func (l *limits) of(e *core.Expr, at map[string]extent) extent {
	arg := func(i int) extent { return l.of(e.Args[i], at) }
	two := func(op func(z, x, y *big.Int) *big.Int) extent {
		a, b := arg(0), arg(1)
		if a.open() || b.open() {
			return extent{}
		}
		do := func(x, y *big.Int) *big.Int { return op(new(big.Int), x, y) }
		return over(do(a.low, b.low), do(a.low, b.high), do(a.high, b.low), do(a.high, b.high))
	}
	switch e.Kind {
	case core.Num:
		return extent{e.Num, e.Num}
	case core.Neg:
		a := arg(0)
		if a.open() {
			return extent{}
		}
		return extent{new(big.Int).Neg(a.high), new(big.Int).Neg(a.low)}
	case core.Add:
		return two((*big.Int).Add)
	case core.Sub:
		return two((*big.Int).Sub)
	case core.Mul:
		return two((*big.Int).Mul)
	case core.Div:
		if b := arg(1); b.open() || b.low.Sign() <= 0 {
			return extent{}
		}
		return two((*big.Int).Div)
	case core.Mod:
		b := arg(1)
		if b.open() || b.low.Sign() <= 0 {
			return extent{}
		}
		return extent{zero, new(big.Int).Sub(b.high, one)}
	case core.Cond:
		a, b := arg(1), arg(2)
		if a.open() || b.open() {
			return extent{}
		}
		if c := e.Args[0]; ordered(c) { // min and max
			x, y, yes, no := inWords(c.Args[0], l.home), inWords(c.Args[1], l.home), inWords(e.Args[1], l.home), inWords(e.Args[2], l.home)
			switch {
			case x == "" || y == "":
			case x == yes && y == no:
				return extent{over(a.low, b.low).low, over(a.high, b.high).low}
			case x == no && y == yes:
				return extent{over(a.low, b.low).high, over(a.high, b.high).high}
			}
		}
		return over(a.low, a.high, b.low, b.high)
	}
	a := l.atom(e)
	if a == "" {
		return extent{}
	}
	x, ok := at[a]
	if !ok {
		x = l.known[a]
	}
	for _, u := range l.under[a] {
		up, ok := at[u.of]
		if !ok {
			up = l.known[u.of]
		}
		if up.high != nil {
			if high := new(big.Int).Add(up.high, u.add); x.high == nil || high.Cmp(x.high) < 0 {
				x.high = high
			}
		}
	}
	return x
}

// side is one end of what a number may be.
type side struct {
	atom string
	up   bool
}

const (
	// mostSides is how many ends are looked at together.
	mostSides = 10
	// roundest is the largest number that is proposed as a limit.
	roundest = 1_000_000_000
)

// fitting gives the ways to limit a number with the fewest ends such that it fits in 64 bits.
// may says which numbers can have a limit.
func (l *limits) fitting(e *core.Expr, may func(*core.Expr) bool) (ways [][]*core.Expr) {
	l.of(e, nil)
	var sides []side
	for i := 0; i < len(l.order); i++ {
		if a := l.order[i]; l.atoms[a].Kind != core.Len && may(l.atoms[a]) {
			sides = append(sides, side{a, true}, side{a, false})
		}
	}
	if len(sides) > mostSides {
		sides = sides[:mostSides]
	}
	for most := int64(roundest); most >= 1000; most /= 1000 {
		n := big.NewInt(most)
		fewest := len(sides) + 1
		for set := 1; set < 1<<len(sides); set++ {
			if bits.OnesCount(uint(set)) > fewest {
				continue
			}
			at := map[string]extent{}
			for i, s := range sides {
				if set&(1<<i) == 0 {
					continue
				}
				x, ok := at[s.atom]
				if !ok {
					x = l.known[s.atom]
				}
				if s.up && (x.high == nil || x.high.Cmp(n) > 0) {
					x.high = n
				} else if low := new(big.Int).Neg(n); !s.up && (x.low == nil || x.low.Cmp(low) < 0) {
					x.low = low
				}
				at[s.atom] = x
			}
			if !l.of(e, at).fits() {
				continue
			}
			if c := bits.OnesCount(uint(set)); c < fewest {
				fewest, ways = c, nil
			}
			var way []*core.Expr
			for i, s := range sides {
				if set&(1<<i) != 0 {
					end := n
					if !s.up {
						end = new(big.Int).Neg(n)
					}
					way = append(way, limit(l.atoms[s.atom], end, s.up))
				}
			}
			ways = append(ways, way)
		}
		if len(ways) > 0 {
			return ways
		}
	}
	return nil
}

// limit says that a number is at most n, or at least.
func limit(e *core.Expr, n *big.Int, up bool) *core.Expr {
	if up {
		return truth(core.Le, e, count(n))
	}
	return truth(core.Le, count(n), e)
}

func count(n *big.Int) *core.Expr {
	return &core.Expr{Kind: core.Num, Type: &core.Type{Kind: core.Int}, Num: n}
}

func truth(k core.Kind, args ...*core.Expr) *core.Expr {
	return &core.Expr{Kind: k, Pos: args[0].Pos, Type: &core.Type{Kind: core.Bool}, Args: args}
}

// together joins what is asked of the same number, so that it reads as one line.
func together(conds []*core.Expr, prog *core.Program, home string) (out []*core.Expr) {
	// What is said of each of the same many, or for the same case, is said at once.
	each, over := map[string]int{}, []*core.Expr{}
	for _, c := range conds {
		if c.Kind == core.All || c.Kind == core.Or {
			bare := *c
			bare.Args = append(slices.Clone(c.Args[:len(c.Args)-1]), &core.Expr{Kind: core.Truth, Name: "True"})
			key := inWords(&bare, home)
			if i, ok := each[key]; ok {
				all := *over[i]
				all.Args = slices.Clone(all.Args)
				n := len(all.Args) - 1
				all.Args[n] = truth(core.And, all.Args[n], c.Args[n])
				over[i] = &all
				continue
			}
			each[key] = len(over)
		}
		over = append(over, c)
	}
	for _, i := range each {
		all := *over[i]
		all.Args = slices.Clone(all.Args)
		n := len(all.Args) - 1
		var body *core.Expr
		for _, c := range together(parts(all.Args[n]), prog, home) {
			if body == nil {
				body = c
			} else {
				body = truth(core.And, body, c)
			}
		}
		all.Args[n] = body
		over[i] = &all
	}
	conds = over
	l := &limits{home: home, prog: prog, known: map[string]extent{}, atoms: map[string]*core.Expr{}, under: map[string][]offset{}}
	var rest []*core.Expr
	var order []string
	bare := map[string]extent{}
	seen := map[string]bool{}
	for _, c := range conds {
		if ordered(c) {
			x, p, ok := l.straight(c.Args[0])
			y, q, also := l.straight(c.Args[1])
			if ok && also && (x == "") != (y == "") {
				by := new(big.Int)
				if c.Kind == core.Lt {
					by.SetInt64(1)
				}
				if !slices.Contains(order, x+y) {
					order = append(order, x+y)
				}
				d := new(big.Int).Sub(q, p)
				d.Sub(d, by)
				if k := bare[x+y]; x != "" {
					if k.high == nil || d.Cmp(k.high) < 0 {
						k.high = d
					}
					bare[x] = k
				} else {
					if d.Neg(d); k.low == nil || d.Cmp(k.low) > 0 {
						k.low = d
					}
					bare[y] = k
				}
				continue
			}
		}
		if text := inWords(c, home); !seen[text] {
			seen[text] = true
			rest = append(rest, c)
		}
	}
	for _, a := range order {
		k, e := bare[a], l.atoms[a]
		var is *core.Expr
		if k.low != nil {
			is = truth(core.Le, count(k.low), e)
			if k.low.Cmp(one) == 0 {
				is = truth(core.Lt, count(zero), e)
			}
			if k.high == nil { // such as 0 <= i < len(xs)
				for end := a; end != ""; {
					i := slices.IndexFunc(rest, func(c *core.Expr) bool { return ordered(c) && inWords(c.Args[0], home) == end })
					if end = ""; i >= 0 {
						is, end = truth(core.And, is, rest[i]), inWords(rest[i].Args[1], home)
						rest = slices.Delete(rest, i, i+1)
					}
				}
			}
		}
		if k.high != nil {
			up := truth(core.Le, e, count(k.high))
			if is != nil {
				if k.low.Cmp(one) == 0 {
					is = truth(core.Le, count(one), e)
				}
				up = truth(core.And, is, up)
			}
			is = up
		}
		out = append(out, is)
	}
	return append(out, rest...)
}

// parts gives the claims that an and joins.
func parts(e *core.Expr) []*core.Expr {
	if e.Kind != core.And {
		return []*core.Expr{e}
	}
	return append(parts(e.Args[0]), parts(e.Args[1])...)
}
