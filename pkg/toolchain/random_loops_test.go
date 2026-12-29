package toolchain

import (
	"fmt"
	"math/rand"
	"regexp"
	"strings"
)

// Random loops over lists of numbers and floats, which run several rounds in one register.
// The numbers are often at the limits of their types, and among the floats are NaN,
// infinities and both zeros.

// wideProgram writes functions with one loop each. All lists are as long as xs, and what a
// loop leaves is in what f gives.
func wideProgram(r *rand.Rand) string {
	g := &loopWriter{Rand: r}
	const loops = 3
	g.line(0, "use std::math::bits")
	g.line(0, "")
	g.line(0, "impl f(xs: List[int]) -> List[int]:")
	g.line(1, "mut out: List[int] = []")
	for i := range loops {
		g.line(1, fmt.Sprintf("mut a%d = [wordOf(x, %d) for x in xs]", i, g.Intn(90)))
		g.line(1, fmt.Sprintf("b%d = [wordOf(x, %d) for x in xs]", i, g.Intn(90)))
		g.line(1, fmt.Sprintf("mut c%d = [halfOf(x, %d) for x in xs]", i, g.Intn(90)))
		g.line(1, fmt.Sprintf("d%d = [halfOf(x, %d) for x in xs]", i, g.Intn(90)))
		g.line(1, fmt.Sprintf("i%d = [numberOf(x, %d) for x in xs]", i, g.Intn(90)))
		g.line(1, fmt.Sprintf("mut p%d = [floatOf(x, %d) for x in xs]", i, g.Intn(90)))
		g.line(1, fmt.Sprintf("q%d = [floatOf(x, %d) for x in xs]", i, g.Intn(90)))
		b, d := fmt.Sprintf("b%d", i), fmt.Sprintf("d%d", i)
		e := fmt.Sprintf("b%d", i)
		if g.Intn(3) == 0 { // two names for one list
			e = b
		} else if i > 0 {
			e = fmt.Sprintf("b%d", i-1)
		}
		g.line(1, fmt.Sprintf("loop%[1]d(mut a%[1]d, %[2]s, %[4]s, mut c%[1]d, %[3]s, i%[1]d, mut p%[1]d, q%[1]d, mut out)", i, b, d, e))
		g.line(1, fmt.Sprintf("tell(a%[1]d, c%[1]d, p%[1]d, mut out)", i))
	}
	g.line(1, "return out")
	g.WriteString(`
fn tell(a: List[u64], c: List[u32], p: List[f64], mut out: List[int]):
    mut sum: u64 = 7
    for i in range(len(a)):
        sum = (sum * 1099511628211 + a[i]) % 0x10000000000000000
        sum = (sum * 1099511628211 + c[i]) % 0x10000000000000000
        sum = (sum * 1099511628211 + f64.bits(p[i])) % 0x10000000000000000
    show(sum, mut out)

fn show(x: u64, mut out: List[int]):
    out.push(x >> 32)
    out.push(x & 0xffffffff)

fn wordOf(x: int, salt: int) -> u64:
    n = (x + salt) & 0xffff
    if n % 11 == 0:
        return 0
    if n % 11 == 1:
        return 0xffffffffffffffff
    if n % 11 == 2:
        return 0x8000000000000000
    if n % 11 == 3:
        return 0x7fffffffffffffff
    if n % 11 == 4:
        return 0xffffffff
    if n % 11 == 5:
        return 0x100000000
    if n % 11 == 6:
        return n % 5
    return n * 0x9e3779b97f4a7c15 % 0x10000000000000000

fn halfOf(x: int, salt: int) -> u32:
    return wordOf(x, salt) & 0xffffffff

fn numberOf(x: int, salt: int) -> int:
    n = wordOf(x, salt)
    if n >= 0x8000000000000000:
        return below(n - 0x8000000000000000)
    return n

fn below(n: int) -> int:
    return -1 - n

fn floatOf(x: int, salt: int) -> f64:
    n = (x + salt) & 0xffff
    if n % 13 == 0:
        return 0.0
    if n % 13 == 1:
        return -0.0
    if n % 13 == 2:
        return f64.ofBits(0x7ff0000000000000)
    if n % 13 == 3:
        return f64.ofBits(0xfff0000000000000)
    if n % 13 == 4:
        return f64.ofBits(0x7ff8000000000000)
    if n % 13 == 5:
        return f64.ofBits(0xfff8000000000123)
    if n % 13 == 6:
        return f64.ofBits(1)
    if n % 13 == 7:
        return f64.ofBits(0x7fefffffffffffff)
    return f64(n - 30000) / 7.0
`)
	for i := range loops {
		g.line(0, "")
		one := &loopWriter{Rand: r}
		for text := ""; !reading.MatchString(text); text = one.String() { // a loop has to use its number
			one.Reset()
			one.loop(fmt.Sprintf("loop%d", i))
		}
		g.WriteString(one.String())
	}
	return g.String()
}

var reading = regexp.MustCompile(`len\(a\)\):\n(.*\n)*?        .*\bi\b`)

type loopWriter struct {
	*rand.Rand
	strings.Builder
}

func (g *loopWriter) line(depth int, s string) {
	g.WriteString(strings.Repeat("    ", depth) + s + "\n")
}

func (g *loopWriter) loop(name string) {
	g.line(0, fmt.Sprintf("fn %s(mut a: List[u64], b: List[u64], e: List[u64], mut c: List[u32], d: List[u32], n: List[int], mut p: List[f64], q: List[f64], mut out: List[int]):", name))
	from := pickOf(g, "0", "0", "0", "1", "2", "3")
	g.line(1, "m = e[0] if len(e) > 0 else 5")
	g.line(1, "out.push(m & 1)")
	loop := func() { g.line(1, fmt.Sprintf("for i in range(%s, len(a)):", from)) }
	g.line(1, "if len(b) != len(a) or len(c) != len(a) or len(d) != len(a) or len(n) != len(a) or len(e) != len(a):")
	g.line(2, "return")
	g.line(1, "if len(p) != len(a) or len(q) != len(a):")
	g.line(2, "return")
	store := func() {
		switch g.Intn(4) {
		case 0:
			g.line(2, "c[i] = "+g.half(3))
		case 1:
			g.line(2, "p[i] = "+g.float(3))
		default:
			g.line(2, "a[i] = "+g.word(3))
		}
	}
	switch g.Intn(6) {
	case 0, 1:
		loop()
		store()
	case 2: // several lists, perhaps with what was just written
		loop()
		g.line(2, "a[i] = "+g.word(2))
		g.line(2, "p[i] = "+g.float(2))
		if g.Intn(2) == 0 {
			g.line(2, "c[i] = "+g.half(2))
		}
	case 3: // a new list
		of, value := "u64", g.word(3)
		if g.Intn(2) == 0 {
			of, value = "u32", g.half(3)
		}
		g.line(1, fmt.Sprintf("made: List[%s] = [%s for i in range(%s, len(a))]", of, value, from))
		g.line(1, "mut sum: u64 = 1")
		g.line(1, "for x in made:")
		g.line(2, "sum = (sum * 1099511628211 + x) % "+loopWord)
		g.line(1, "show(sum, mut out)")
	default:
		sums := 1 + g.Intn(3)
		var shown []string
		kinds := make([]int, sums)
		for k := range sums {
			kinds[k] = g.Intn(9)
			name := fmt.Sprintf("s%d", k)
			switch kinds[k] {
			case 7:
				g.line(1, "mut "+name+": int = "+pickOf(g, "0", "-5", "9223372036854775807", "-9223372036854775808"))
				shown = append(shown, "f64.bits(f64("+name+"))")
			case 8:
				g.line(1, "mut "+name+" = "+pickOf(g, "0.0", "-0.0", "1.5"))
				shown = append(shown, "f64.bits("+name+")")
			default:
				g.line(1, "mut "+name+": u64 = "+pickOf(g, "0", "3", "0xffffffffffffffff", "m"))
				shown = append(shown, name)
			}
		}
		loop()
		if g.Intn(4) == 0 {
			store()
		}
		for k := range sums {
			name := fmt.Sprintf("s%d", k)
			switch kinds[k] {
			case 0:
				g.line(2, fmt.Sprintf("%s = (%[1]s + %s) %% %s", name, g.word(2), pickOf(g, loopWord, loopWord, loopWord+" & 0xffffffff", loopWord+" & 0xffff")))
			case 1:
				g.line(2, fmt.Sprintf("%s = %[1]s %s %s", name, pickOf(g, "^", "&", "|"), g.word(2)))
			case 2:
				g.line(2, "if "+g.truth(2)+":")
				g.line(3, fmt.Sprintf("%s = (%[1]s + %s) %% %s", name, pickOf(g, "1", "1", "a[i]", "b[i]"), loopWord))
			case 3:
				g.line(2, fmt.Sprintf("%s = (%[1]s + %s + %s) %% %s", name, g.word(1), g.word(1), loopWord))
			case 4:
				g.line(2, fmt.Sprintf("%s = (%[1]s - %s) %% %s", name, g.word(2), loopWord))
			case 5, 6:
				g.line(2, "x"+name+": u64 = "+g.word(1))
				g.line(2, fmt.Sprintf("if x%s %s %[1]s:", name, pickOf(g, "<", ">", "<=", ">=")))
				g.line(3, fmt.Sprintf("%s = x%[1]s", name))
			case 7:
				g.line(2, fmt.Sprintf("if n[i] %s %s:", pickOf(g, "<", ">", "<=", ">="), name))
				g.line(3, name+" = n[i]")
			case 8:
				g.line(2, fmt.Sprintf("%s %s= %s", name, pickOf(g, "+", "-"), g.float(2)))
			}
		}
		for _, s := range shown {
			g.line(1, "show("+s+", mut out)")
		}
	}
}

func (g *loopWriter) word(depth int) string {
	if depth == 2 && g.Intn(6) == 0 {
		return pickOf(g, "i", "i", "m", "b[i]", "d[i]", "3") // alone
	}
	if depth == 0 || g.Intn(5) == 0 {
		return pickOf(g, "a[i]", "a[i]", "b[i]", "b[i]", "e[i]", "c[i]", "d[i]", "m", "7", "0xffffffffffffffff", "0x123456789", "i")
	}
	x, y := g.word(depth-1), g.word(depth-1)
	switch g.Intn(12) {
	case 0, 1:
		return fmt.Sprintf("((%s + %s) %% %s)", x, y, loopWord)
	case 2:
		return fmt.Sprintf("((%s - %s) %% %s)", x, y, loopWord)
	case 3:
		return fmt.Sprintf("((%s * %s) %% %s)", x, y, loopWord)
	case 4, 5:
		return fmt.Sprintf("(%s %s %s)", x, pickOf(g, "&", "|", "^"), y)
	case 6:
		return fmt.Sprintf("(%s >> %d)", x, g.Intn(63))
	case 7:
		return fmt.Sprintf("((%s << %d) %% %s)", x, g.Intn(63), loopWord)
	case 8:
		return fmt.Sprintf("(%s if %s else %s)", x, g.truth(depth-1), y)
	case 9:
		return "bits.countOnes64(" + x + ")"
	case 10:
		return "f64.bits(" + g.float(depth-1) + ")"
	}
	return fmt.Sprintf("((%s & 0xffffffff) * (%s >> 32) %% %s)", x, y, loopWord)
}

func (g *loopWriter) half(depth int) string {
	const all = "0x100000000"
	if depth == 0 || g.Intn(5) == 0 {
		return pickOf(g, "c[i]", "c[i]", "d[i]", "d[i]", "7", "0xffffffff", "(m & 0xffffffff)")
	}
	x, y := g.half(depth-1), g.half(depth-1)
	switch g.Intn(9) {
	case 0, 1, 2:
		return fmt.Sprintf("((%s %s %s) %% %s & 0xffffffff)", x, pickOf(g, "+", "*"), y, loopWord)
	case 3, 4:
		return fmt.Sprintf("(%s %s %s)", x, pickOf(g, "&", "|", "^"), y)
	case 5:
		return fmt.Sprintf("(%s >> %d)", x, g.Intn(32))
	case 6:
		return fmt.Sprintf("((%s << %d) %% %s)", x, g.Intn(32), all)
	case 7:
		return fmt.Sprintf("(%s if %s %s %s else %s)", x, g.half(depth-1), pickOf(g, "<", "<=", "==", "!="), g.half(depth-1), y)
	}
	return "(" + g.word(depth-1) + " & 0xffffffff)"
}

func (g *loopWriter) float(depth int) string {
	if depth == 0 || g.Intn(5) == 0 {
		return pickOf(g, "p[i]", "p[i]", "q[i]", "q[i]", "1.5", "0.0", "f64(i)", "f64(n[i])")
	}
	x, y := g.float(depth-1), g.float(depth-1)
	switch g.Intn(9) {
	case 0, 1, 2, 3:
		return fmt.Sprintf("(%s %s %s)", x, pickOf(g, "+", "-", "*", "/"), y)
	case 4:
		return fmt.Sprintf("f64.%s(%s)", pickOf(g, "sqrt", "abs", "floor", "ceil"), x)
	case 5:
		return "(-" + x + ")"
	case 6:
		return fmt.Sprintf("f64.fma(%s, %s, %s)", x, y, g.float(depth-1))
	}
	return fmt.Sprintf("(%s if %s else %s)", x, g.truth(depth-1), y)
}

func (g *loopWriter) truth(depth int) string {
	less := pickOf(g, "<", "<=", ">", ">=", "==", "!=")
	if depth > 0 && g.Intn(4) == 0 {
		return fmt.Sprintf("(%s %s %s)", g.truth(depth-1), pickOf(g, "and", "or"), g.truth(depth-1))
	}
	switch g.Intn(5) {
	case 0:
		return fmt.Sprintf("n[i] %s %s", less, pickOf(g, "0", "5", "-1"))
	case 1:
		return fmt.Sprintf("%s %s %s", g.float(0), pickOf(g, "<", "<=", ">", ">="), g.float(0))
	case 2:
		return "not (" + g.float(0) + " < " + g.float(0) + ")"
	}
	return fmt.Sprintf("%s %s %s", g.word(0), less, g.word(0))
}
