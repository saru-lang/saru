package toolchain

import (
	"fmt"
	"math/rand"
	"strings"
)

// livesProgram writes a long function in which far more values are alive than a processor has
// registers, in loops within loops, with calls that take as many arguments as there can be and
// records that are passed, given back and changed in parts.
func livesProgram(r *rand.Rand) string {
	g := &livesWriter{loopWriter: loopWriter{Rand: r}, numbers: 20 + r.Intn(60), floats: 1 + r.Intn(24), lists: 1 + r.Intn(8), records: 1 + r.Intn(3)}
	kinds := []string{"int", "int", "u8", "u32", "f64", "bool", "u16"}
	for range 4 + r.Intn(24) {
		g.fields = append(g.fields, pickOf(r, kinds...))
	}
	var fields []string
	for i, k := range g.fields {
		fields = append(fields, fmt.Sprintf("f%d: %s", i, k))
	}
	g.line(0, "type Big("+strings.Join(fields, ", ")+", xs: List[int]) implements Clone")
	g.WriteString(`
fn at(xs: List[int], k: int) -> int:
    return xs[k % len(xs)] & 0xfffffff if len(xs) > 0 else k * 7

fn mix(a: int, b: int) -> int:
    return (a * 31 + b) % 1000003

fn many(a: int, b: f64, c: int, d: f64, e: u8, f: int, g: f64, h: u32, i: int, j: bool, k: int, l: f64, deep: int) -> int:
    decreases deep
    if deep > 0:
        return many(k, l, i, g, e ^ 1, c, d, h ^ 9, f, not j, a, b, deep - 1)
    n = (a * 3 + c * 5 + e * 7 + f * 11 + h % 1009 * 13 + i * 17 + k * 19) % 1000003
    return n + (1 if b < d else 2) + (4 if g < l else 8) + (16 if j else 32)

`)
	g.line(0, "fn made(x: int) -> Big:")
	var values []string
	for i, k := range g.fields {
		x := fmt.Sprintf("(x + %d)", i*7)
		values = append(values, map[string]string{"int": x, "u8": x + " & 255", "u32": x + " * 77 & 0xffffffff", "u16": x + " & 0xffff", "f64": "f64(" + x + " & 1023) / 8.0", "bool": x + " & 1 == 0"}[k])
	}
	g.line(1, "return Big("+strings.Join(values, ", ")+", [x, x + 1])")
	g.line(0, "")
	g.line(0, "fn turned(move b: Big, n: int) -> Big:")
	g.line(1, "mut out = b")
	for i, k := range g.fields {
		if k == "int" && r.Intn(2) == 0 {
			g.line(1, fmt.Sprintf("out.f%d = (out.f%d + n) %% 1000003", i, i))
		}
	}
	g.line(1, "out.xs.push(n)")
	g.line(1, "return out")
	g.line(0, "")
	g.line(0, "fn seen(b: Big) -> int:")
	g.line(1, "mut n = len(b.xs)")
	for i, k := range g.fields {
		f := fmt.Sprintf("b.f%d", i)
		g.line(1, "n = mix(n, "+map[string]string{"int": f, "u8": f, "u16": f, "u32": f + " % 1009", "f64": "1 if " + f + " < 60.0 else 2", "bool": "3 if " + f + " else 4"}[k]+")")
	}
	g.line(1, "return n")
	g.line(0, "")
	g.line(0, "impl f(xs: List[int]) -> List[int]:")
	g.line(1, "mut out: List[int] = []")
	for i := range g.numbers {
		g.line(1, fmt.Sprintf("mut v%d = at(xs, %d)", i, i))
	}
	for i := range g.floats {
		g.line(1, fmt.Sprintf("mut r%d = f64(v%d & 255) / %d.0", i, i%g.numbers, i+1))
	}
	for i := range g.lists {
		g.line(1, fmt.Sprintf("mut l%d = [(x & 0xffff) + %d for x in xs]", i, i))
	}
	for i := range g.records {
		g.line(1, fmt.Sprintf("mut b%d = made(v%d)", i, i))
	}
	depth := 1
	for range r.Intn(4) {
		g.steps(depth, 1+r.Intn(5))
		g.line(depth, fmt.Sprintf("for i%d in range(%d):", depth+900, 1+r.Intn(4)))
		depth++
		g.line(depth, fmt.Sprintf("%s = mix(%s, i%d)", g.number(), g.number(), depth-1+900))
	}
	g.steps(depth, 10+r.Intn(60))
	for i := range g.numbers {
		g.line(1, fmt.Sprintf("out.push(v%d)", i))
	}
	for i := range g.floats {
		g.line(1, fmt.Sprintf("out.push(1 if r%d < 9.0 else 2 if r%d < 90.0 else 3)", i, i))
	}
	for i := range g.lists {
		g.line(1, fmt.Sprintf("out.push(len(l%d))", i))
	}
	for i := range g.records {
		g.line(1, fmt.Sprintf("n%d = seen(b%d)", i, i))
		g.line(1, fmt.Sprintf("out.push(n%d)", i))
	}
	g.line(1, "return out")
	return g.String()
}

type livesWriter struct {
	loopWriter
	fields                          []string
	numbers, floats, lists, records int
}

func (g *livesWriter) number() string { return fmt.Sprintf("v%d", g.Intn(g.numbers)) }
func (g *livesWriter) float() string  { return fmt.Sprintf("r%d", g.Intn(g.floats)) }
func (g *livesWriter) record() string { return fmt.Sprintf("b%d", g.Intn(g.records)) }

func (g *livesWriter) steps(depth, n int) {
	for range n {
		a, b, c, x, y := g.number(), g.number(), g.number(), g.float(), g.float()
		switch g.Intn(10) {
		case 0, 1, 2:
			g.line(depth, fmt.Sprintf("%s = (%s * %d + %s) %% 1000003", a, b, 1+g.Intn(9), c))
		case 3:
			g.line(depth, fmt.Sprintf("%s = mix(%s, %s)", a, b, c))
		case 4:
			g.line(depth, fmt.Sprintf("if %s & 3 == %d:", b, g.Intn(4)))
			g.line(depth+1, fmt.Sprintf("%s = %s ^ %s", a, b, c))
		case 5:
			g.line(depth, fmt.Sprintf("%s = %s * 0.5 + f64(%s & 15)", x, y, a))
		case 6:
			g.line(depth, fmt.Sprintf("l%d.push(%s)", g.Intn(g.lists), a))
		case 7:
			g.line(depth, fmt.Sprintf("%s = many(%s, %s, %s, %s, %s & 255, %s, %s, %s & 0xffffffff, %s, %s < %s, %s, %s, %d)",
				a, b, x, c, y, a, g.number(), g.float(), b, g.number(), x, y, c, g.float(), g.Intn(3)))
		case 8:
			b := g.record()
			g.line(depth, fmt.Sprintf("%s = turned(%s, %s)", b, b, a))
		default:
			b := g.record()
			i := g.Intn(len(g.fields))
			if g.fields[i] == "int" {
				g.line(depth, fmt.Sprintf("%s.f%d = %s", b, i, a))
			} else {
				g.line(depth, fmt.Sprintf("%s = %s.clone()", b, g.record()))
			}
		}
	}
}
