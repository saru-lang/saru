package toolchain

import (
	"fmt"
	"math/rand"
	"regexp"
	"strings"
)

// rowsProgram writes loops within loops that go over the same elements in each round, as those
// that add up rows do. Four rounds of the outer one may run together only if none needs what
// another one leaves elsewhere, so some of these read what they change, by every way there is.
func rowsProgram(r *rand.Rand) string {
	g := &rowsWriter{loopWriter: loopWriter{Rand: r}}
	const loops = 2
	g.line(0, "impl f(xs: List[int]) -> List[int]:")
	g.line(1, "mut out: List[int] = []")
	g.line(1, "wide = at(xs, 0) & 23")
	g.line(1, "high = at(xs, 1) & 11")
	for i := range loops {
		g.line(1, fmt.Sprintf("rows%[1]d(filled(wide, high, at(xs, %[1]d)), wide, high, at(xs, %[2]d) & 7, mut out)", i, i+2))
	}
	g.line(1, "return out")
	g.WriteString(`
fn at(xs: List[int], k: int) -> int:
    return xs[k] if k < len(xs) else k * 37

type All(a: List[u64], b: List[u64], c: List[u64], p: List[f64], q: List[f64], rows: List[List[u64]], many: List[List[f64]])

fn filled(wide: int, high: int, salt: int) -> All:
    size = (wide + 1) * (high + 2) + 40
    mut rows: List[List[u64]] = []
    mut many: List[List[f64]] = []
    for k in range(high + 2):
        rows.push([word(j * 3 + k * 7, salt) for j in range(wide + 17)])
        many.push([f64((j * 5 + k * 11 + salt) & 255) / 7.0 for j in range(wide + 17)])
    a: List[u64] = [word(j, salt) for j in range(size)]
    b: List[u64] = [word(j * 5, salt + 1) for j in range(size)]
    c: List[u64] = [word(j * 9, salt + 2) for j in range(size)]
    p = [f64((j * 7 + salt) & 63) - 20.5 for j in range(size)]
    q = [f64((j * 13 + salt) & 31) / 3.0 for j in range(size)]
    return All(a, b, c, p, q, rows, many)

fn word(x: int, salt: int) -> u64:
    n = (x * 77 + salt) & 0xffff
    return 0xffffffffffffffff if n & 31 == 3 else n * 0x9e3779b97f4a7c15 % 0x10000000000000000

fn show(x: u64, mut out: List[int]):
    out.push(x >> 32)
    out.push(x & 0xffffffff)
`)
	for i := range loops {
		g.WriteString("\n")
		g.rows(fmt.Sprintf("rows%d", i))
	}
	return g.String()
}

type rowsWriter struct {
	loopWriter
	floats bool
}

func (g *rowsWriter) rows(name string) {
	g.floats = g.Intn(2) == 0
	kind, target := "u64", pickOf(g, "a", "a", "a", "rows[t]", "rows[k]")
	if g.floats {
		kind, target = "f64", pickOf(g, "p", "p", "p", "many[t]", "many[k]")
	}
	g.line(0, fmt.Sprintf("fn %s(move given: All, wide: int, high: int, t: int, mut out: List[int]):", name))
	for _, n := range []string{"mut a", "b", "c", "mut p", "q", "mut rows", "mut many"} {
		g.line(1, fmt.Sprintf("%s = given.%s", n, strings.TrimPrefix(n, "mut ")))
	}
	g.line(1, "mut n = len(b) + len(c) + len(q)") // so that something reads each
	for _, first := range []string{"a[0] = 5", "p[0] = 0.5", "rows[0][0] = 9", "many[0][0] = 1.5"} {
		g.line(1, first)
	}
	start := pickOf(g, "0", "0", "1", "t")
	before := g.String()
	g.Reset()
	at := pickOf(g, "j", "j", "j", "t + j", "k + j")
	value := g.value(3, target+"["+at+"]")
	for _, n := range []string{"x", "y"} {
		if regexp.MustCompile(`\b` + n + `\b`).MatchString(value) {
			g.line(2, fmt.Sprintf("%s: %s = %s", n, kind, g.leaf(false)))
		}
	}
	if g.Intn(4) == 0 {
		g.line(2, "n += k & 3")
	}
	depth := 2
	if g.Intn(3) == 0 {
		g.line(2, "if "+pickOf(g, "k & 1 == 0", "k != t", "b[k] > c[k]", "q[k] < 4.0")+":")
		depth = 3
	}
	g.line(depth, fmt.Sprintf("for j in range(%s, %s):", pickOf(g, "0", "0", "1"), pickOf(g, "wide", "wide", "9", "min(wide, 14)")))
	g.line(depth+1, fmt.Sprintf("%s[%s] = %s", target, at, value))
	inside, each := g.String(), "k"
	if !regexp.MustCompile(`\bk\b`).MatchString(inside) {
		each = "_"
	}
	g.Reset()
	g.WriteString(before)
	g.line(1, fmt.Sprintf("for %s in range(%s, high + 1):", each, start))
	g.WriteString(inside)
	g.line(1, "out.push(n)")
	g.line(1, "mut h: u64 = 7")
	add := func(depth int, x string) {
		g.line(depth, fmt.Sprintf("h = (h * 1099511628211 + %s) %% %s", x, loopWord))
	}
	g.line(1, "for v in a:")
	add(2, "v")
	g.line(1, "for v in p:")
	add(2, "f64.bits(v)")
	g.line(1, "for row in rows:")
	g.line(2, "for v in row:")
	add(3, "v")
	g.line(1, "for row in many:")
	g.line(2, "for v in row:")
	add(3, "f64.bits(v)")
	g.line(1, "show(h, mut out)")
}

// leaf gives a number of the kind at hand, of the element j if inner and otherwise of a round.
func (g *rowsWriter) leaf(inner bool) string {
	switch {
	case inner && g.floats:
		return pickOf(g, "q[j]", "q[k + j]", "q[k * wide + j]", "many[k][j]", "x", "y", "1.5", "f64(k)", "f64(j)", "p[k + j]", "p[j + 1]")
	case inner:
		return pickOf(g, "b[j]", "b[k + j]", "b[k * wide + j]", "c[j]", "rows[k][j]", "x", "y", "3", "k", "j", "a[k + j]", "a[j + 1]")
	case g.floats:
		return pickOf(g, "q[k]", "q[k]", "f64(k)", "2.5", "many[k][0]", "many[0][k & 3]", "p[k]", "p[t]")
	}
	return pickOf(g, "c[k]", "c[k]", "b[t]", "k", "7", "rows[k][0]", "rows[0][k & 3]", "a[k]", "a[t]")
}

// value computes the new element of the old one, which it reads once as often as not.
func (g *rowsWriter) value(depth int, old string) string {
	other := func() string { return g.side(depth - 1) }
	x := old
	for range 1 + g.Intn(3) {
		y := other()
		if g.Intn(6) == 0 {
			y = old
		}
		switch op := g.Intn(6); {
		case g.floats && op < 4:
			x = fmt.Sprintf("(%s %s %s)", x, pickOf(g, "+", "-", "*", "+"), y)
		case g.floats && op == 4:
			x = fmt.Sprintf("f64.fma(%s, %s, %s)", y, other(), x)
		case g.floats:
			x = fmt.Sprintf("(%s if %s < %s else %s)", x, g.leaf(true), y, other())
		case op < 3:
			x = fmt.Sprintf("((%s %s %s) %% %s)", x, pickOf(g, "+", "-", "*"), y, loopWord)
		case op < 5:
			x = fmt.Sprintf("(%s %s %s)", x, pickOf(g, "^", "&", "|"), y)
		default:
			x = fmt.Sprintf("(%s if %s < %s else %s)", x, g.leaf(true), y, other())
		}
	}
	return x
}

func (g *rowsWriter) side(depth int) string {
	if depth == 0 || g.Intn(2) == 0 {
		return g.leaf(true)
	}
	if g.floats {
		return fmt.Sprintf("(%s %s %s)", g.side(depth-1), pickOf(g, "+", "*", "-", "/"), g.side(depth-1))
	}
	return fmt.Sprintf("((%s %s %s) %% %s)", g.side(depth-1), pickOf(g, "+", "*", "-"), g.side(depth-1), loopWord)
}
