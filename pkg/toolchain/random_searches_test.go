package toolchain

import (
	"fmt"
	"math/rand"
	"strings"
)

// Random searches: loops that go on, end or do something by conditions of every shape about
// the bytes and numbers at hand and about how far they may go. What the vector code takes for
// the end of a loop, or for a round in which nothing happens, has to be that.

// limitedProgram writes functions with one such loop each. The texts are mostly of one letter,
// so that searches get far, and the limits are small, near the length, or at the ends of int.
func limitedProgram(r *rand.Rand) string {
	g := &searchWriter{loopWriter: loopWriter{Rand: r}}
	const loops = 5
	g.line(0, "impl f(xs: List[int]) -> List[int]:")
	g.line(1, "mut out: List[int] = []")
	g.line(1, "size = at(xs, 0) & 127")
	for i := range loops {
		g.line(1, fmt.Sprintf("s%d = text(size, at(xs, %d), at(xs, %d))", i, i+1, i+2))
		g.line(1, fmt.Sprintf("t%d = text(size + %s, at(xs, %d), at(xs, %d))", i, pickOf(g, "0", "0", "0", "3", "40"), i+3, i+4))
		g.line(1, fmt.Sprintf("ns%d = numbers(size, at(xs, %d))", i, i+2))
		g.line(1, fmt.Sprintf("seek%[1]d(s%[1]d, t%[1]d, ns%[1]d, limit(at(xs, %[2]d), size), limit(at(xs, %[3]d), size), mut out)", i, i+5, i+7))
	}
	g.line(1, "return out")
	g.WriteString(`
fn at(xs: List[int], k: int) -> int:
    return xs[k] if k < len(xs) else k * 37

fn limit(x: int, size: int) -> int:
    kind = x & 15
    if kind == 0:
        return 9223372036854775807
    if kind == 1:
        return -9223372036854775807 - 1
    if kind == 2:
        return 9223372036854775800
    if kind < 6:
        return size + kind - 4
    if kind < 8:
        return kind - 7
    return (x >> 4) & 127

fn text(size: int, a: int, b: int) -> bytes:
    mut out: bytes = []
    for i in range(size):
        if i == a & 127 or (a & 7 == 0 and i % 9 == 4):
            out.push('b')
        elif i == b & 127:
            out.push(',')
        elif i == (a + b) & 127:
            out.push(200)
        else:
            out.push('a')
    return out

fn numbers(size: int, a: int) -> List[int]:
    mut out: List[int] = []
    for i in range(size):
        out.push((i * a) & 31 if a & 3 > 0 else 7)
    return out
`)
	for i := range loops {
		g.WriteString("\n")
		g.seek(fmt.Sprintf("seek%d", i))
	}
	return g.String()
}

type searchWriter struct {
	loopWriter
	first int // what the loop counts from
	loop  bool
	whole bool // tests read only s and t, as a search by many bytes at once has to
}

func (g *searchWriter) seek(name string) {
	g.first = pickOf(g, 0, 0, 0, 1, 2, -3)
	g.whole = g.Intn(4) > 0
	g.line(0, fmt.Sprintf("fn %s(s: bytes, t: bytes, ns: List[int], m: int, k: int, mut out: List[int]):", name))
	g.line(1, "mut n = 1")
	g.line(1, "mut last = -1")
	g.line(1, "mut made: bytes = []")
	g.line(1, "mut long: List[int] = []")
	there := fmt.Sprintf("i < len(s)%+d", min(g.first, 0))
	if g.first >= 0 {
		there = pickOf(g, "i < len(s)", "i + 1 < len(s)", "len(s) > i")
	}
	from := fmt.Sprint(g.first)
	if g.Intn(4) == 0 && g.first >= 0 {
		from = fmt.Sprintf("(k & 3) + %d", g.first)
	}
	switch g.Intn(4) {
	case 0: // the condition says all
		g.line(1, "mut i = "+from)
		g.line(1, "while "+there+" and "+g.search()+":")
		g.line(2, "decreases len(s) - i")
		if g.Intn(3) == 0 {
			g.line(2, "n += 2")
		}
		g.line(2, "i += 1")
		g.line(1, "last = i")
	case 1:
		g.line(1, "mut i = "+from)
		if g.Intn(3) > 0 {
			there += " and " + g.bound()
		}
		g.line(1, "while "+there+":")
		g.line(2, "decreases len(s) - i")
		g.body(2)
		g.line(2, "i += 1")
		g.line(1, "last = i")
	case 2:
		g.loop = true
		end := pickOf(g, "len(s)", "min(m, len(s))", "min(len(s), m)", "len(s) - 1")
		if g.first < 0 {
			end = pickOf(g, "len(s) - 3", "min(m, len(s) - 3)")
		}
		g.line(1, fmt.Sprintf("for i in range(%s, %s):", from, end))
		g.body(2)
		g.loop = false
	default: // it goes on for as long as a limit says, and what is there ends it
		g.line(1, "mut i = "+from)
		g.line(1, "while "+g.bound()+":")
		g.line(2, "decreases len(s) - i")
		g.line(2, "if not ("+there+"):")
		g.line(3, "break")
		g.body(2)
		g.line(2, "i += 1")
		g.line(1, "last = i")
	}
	g.line(1, "out.push(n)")
	g.line(1, "out.push(last)")
	g.line(1, "out.push(len(made))")
	g.line(1, "for j, x in made:")
	g.line(2, "n = (n * 31 + x + j) % 1000003")
	g.line(1, "for j, x in long:")
	g.line(2, "n = (n * 31 + (x & 0xffff) + j) % 1000003")
	g.line(1, "out.push(n)")
}

// body writes what a round does, which may be to end the loop.
func (g *searchWriter) body(depth int) {
	for range 1 + g.Intn(3) {
		switch g.Intn(8) {
		case 0:
			g.line(depth, "made.push("+g.byte()+")")
		case 1:
			g.line(depth, "long.push("+pickOf(g, "i", g.number(), "i * i")+")")
		case 2:
			g.line(depth, "n += "+pickOf(g, g.byte(), g.number()+" & 255", "i & 7"))
		case 3:
			g.line(depth, "last = "+pickOf(g, "i", g.number())+" if "+g.condition(1)+" else last")
		default:
			g.line(depth, "if "+g.condition(2)+":")
			g.does(depth + 1)
			if g.Intn(4) == 0 { // one side goes on, or nothing behind this would run
				g.line(depth, "else:")
				g.line(depth+1, "n += "+pickOf(g, "1", g.byte(), "i & 7"))
			}
		}
	}
}

func (g *searchWriter) does(depth int) {
	switch g.Intn(8) {
	case 0, 1:
		g.line(depth, "break")
	case 2:
		if g.loop {
			g.line(depth, "continue")
			return
		}
		g.line(depth, "last = i")
	case 3:
		g.line(depth, "out.push(i)")
	case 4:
		g.line(depth, "n += "+pickOf(g, "1", g.byte(), "i & 7"))
	case 5:
		g.line(depth, "made.push("+g.byte()+")")
	case 6:
		g.line(depth, "last = i")
	default:
		g.line(depth, "n = (n * 7 + i) % 1009")
		if g.Intn(2) == 0 {
			g.line(depth, "if "+g.condition(1)+":")
			g.line(depth+1, "break")
		}
	}
}

// here gives the place of the round in a list.
func (g *searchWriter) here() string {
	if g.first < 0 {
		return "i + 3"
	}
	return "i"
}

func (g *searchWriter) byte() string {
	return pickOf(g, "s", "s", "t") + "[" + g.here() + "]"
}

func (g *searchWriter) number() string { return "ns[" + g.here() + "]" }

// search gives a condition that holds for most of a text, so that the loop gets far. Its parts
// ask for letters, for limits, or for one of the two behind the other.
func (g *searchWriter) search() string {
	var parts []string
	for range 1 + g.Intn(3) {
		common := g.common()
		switch g.Intn(6) {
		case 0, 1:
			parts = append(parts, g.bound())
		case 2:
			parts = append(parts, fmt.Sprintf("(%s or %s and %s)", common, g.bound(), g.condition(0)))
		case 3:
			parts = append(parts, fmt.Sprintf("(%s or %s)", g.condition(1), common))
		case 4:
			parts = append(parts, fmt.Sprintf("not (%s and %s)", g.condition(0), g.condition(0)))
		default:
			parts = append(parts, common)
		}
	}
	return strings.Join(parts, " and ")
}

func (g *searchWriter) common() string {
	x := g.byte()
	return pickOf(g, x+" == 'a'", x+" != 'b'", x+" != ','", x+" < 200", x+" >= 'a'", "("+x+" >= 'a' and "+x+" <= 'z')", "s["+g.here()+"] == t["+g.here()+"]")
}

func (g *searchWriter) bound() string {
	return pickOf(g, "i < m", "i <= m", "i < k", "k > i", "i + 2 < k", "i < min(m, k)", "i <= max(m, 5)", "i < 9")
}

func (g *searchWriter) condition(depth int) string {
	if depth > 0 && g.Intn(3) > 0 {
		x, y := g.condition(depth-1), g.condition(depth-1)
		return "(" + x + pickOf(g, " and ", " or ", " or ") + y + ")"
	}
	letter := func() string { return pickOf(g, "'a'", "'a'", "'b'", "','", "200", "0") }
	kinds := 9
	if g.whole {
		kinds = 8
	}
	switch g.Intn(kinds) {
	case 0, 1, 2:
		return g.bound()
	case 3:
		return g.byte() + pickOf(g, " == ", " != ") + g.byte()
	case 4:
		return fmt.Sprintf("(%s >= 'a' and %s <= 'z')", g.byte(), g.byte())
	case 5:
		return g.byte() + pickOf(g, " < ", " >= ", " > ", " <= ") + letter()
	case 6:
		return "not (" + g.byte() + " == " + letter() + ")"
	case 8:
		return g.number() + pickOf(g, " < ", " == ", " != ", " >= ") + pickOf(g, "7", "m", "20")
	}
	return g.byte() + pickOf(g, " == ", " == ", " != ") + letter()
}
