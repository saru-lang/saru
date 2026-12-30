package toolchain

import (
	"fmt"
	"math/rand"
	"regexp"
	"strings"
)

// casesProgram writes a type whose cases hold lists, numbers, floats and other types, so that a
// word is the length of a list in one case, a number in the next and a place in memory in a third.
// Its functions ask several times which case it is, with loops over what is there. What is true
// of a word in one case must not be taken for true in another.
func casesProgram(r *rand.Rand) string {
	g := &casesWriter{loopWriter: loopWriter{Rand: r}}
	for range 3 + r.Intn(3) {
		var fields []string
		for range 1 + r.Intn(4) {
			fields = append(fields, pickOf(r, "int", "int", "int", "List[u8]", "List[u8]", "List[int]", "f64", "bool", "u32", "Inner", "Other"))
		}
		g.cases = append(g.cases, fields)
	}
	g.line(0, "type Inner(n: int, s: List[u8]) implements Clone")
	g.line(0, "type Other = Long(m: int, s: List[u8]) | Few(s: List[u8], m: int) | Nothing implements Clone")
	var shown []string
	for i, fields := range g.cases {
		var parts []string
		for k, t := range fields {
			parts = append(parts, fmt.Sprintf("f%d: %s", k, t))
		}
		shown = append(shown, fmt.Sprintf("C%d(%s)", i, strings.Join(parts, ", ")))
	}
	g.line(0, "type T = "+strings.Join(shown, " | ")+" implements Clone")
	const works = 2
	g.line(0, "")
	g.line(0, "impl f(xs: List[int]) -> List[int]:")
	g.line(1, "mut out: List[int] = []")
	g.line(1, "mut ts: List[T] = []")
	g.line(1, "s = text(at(xs, 0) & 63, 3)")
	g.line(1, fmt.Sprintf("for k in range(%d):", len(g.cases)+3))
	g.line(2, "ts.push(made(at(xs, k), xs, k))")
	g.line(1, "for t in ts:")
	for i := range works {
		g.line(2, fmt.Sprintf("work%d(t, s, at(xs, %d), 1, mut out)", i, i+1))
	}
	g.line(1, "return out")
	g.WriteString(`
fn at(xs: List[int], k: int) -> int:
    return xs[k] if k < len(xs) else k * 37 - 60

fn text(size: int, salt: int) -> List[u8]:
    return [(98 if i == salt & 31 else 44 if (i + salt) % 13 == 5 else 97) for i in range(size)]

fn number(x: int) -> int:
    kind = x & 15
    if kind == 0:
        return 9223372036854775807
    if kind == 1:
        return -9223372036854775807 - 1
    if kind == 2:
        return 4611686018427387905
    if kind == 3:
        return -4611686018427387905
    if kind < 8:
        return -((x >> 4) & 63)
    return (x >> 4) & 127

`)
	g.line(0, "fn made(x: int, xs: List[int], k: int) -> T:")
	for i, fields := range g.cases {
		var parts []string
		for k, t := range fields {
			x := fmt.Sprintf("at(xs, k + %d)", 1+k+r.Intn(3))
			parts = append(parts, map[string]string{
				"int": "number(" + x + ")", "List[u8]": "text(" + x + " & 63, k)", "List[int]": "[number(j * 5 + k) & 0xffff for j in range(" + x + " & 31)]",
				"f64": "f64(" + x + " & 255) / 8.0", "bool": x + " & 1 == 0", "u32": x + " & 0xffffffff",
				"Inner": "Inner(number(" + x + "), text(" + x + " & 31, k))", "Other": "other(" + x + ")",
			}[t])
		}
		made := fmt.Sprintf("return C%d(%s)", i, strings.Join(parts, ", "))
		if i == len(g.cases)-1 {
			g.line(1, made)
			break
		}
		g.line(1, fmt.Sprintf("if (x & 1023) %% %d == %d:", len(g.cases), i))
		g.line(2, made)
	}
	g.WriteString(`
fn other(x: int) -> Other:
    if x & 3 == 0:
        return Nothing
    if x & 3 == 1:
        return Long(number(x >> 2), text(x & 31, 7))
    return Few(text(x & 63, 9), number(x >> 2))
`)
	for i := range works {
		g.work(fmt.Sprintf("work%d", i))
	}
	// A name that nothing reads is no name.
	read := map[string]int{}
	for _, x := range caseNames.FindAllString(g.String(), -1) {
		read[x]++
	}
	return caseNames.ReplaceAllStringFunc(g.String(), func(x string) string {
		if read[x] == 1 {
			return "_"
		}
		return x
	})
}

var caseNames = regexp.MustCompile(`\bx[0-9]+[a-d]?\b`)

type casesWriter struct {
	loopWriter
	cases [][]string
	names int
}

func (g *casesWriter) work(name string) {
	g.line(0, "")
	g.line(0, fmt.Sprintf("fn %s(t: T, s: bytes, m: int, deep: int, mut out: List[int]):", name))
	g.line(1, "decreases deep")
	g.line(1, "if deep > 0:") // so that it stays a function
	g.line(2, name+"(t, s, m, deep - 1, mut out)")
	g.line(2, "return")
	g.line(1, "mut n = 1")
	g.line(1, "mut last = -1")
	for range 1 + g.Intn(3) {
		if g.Intn(4) == 0 {
			g.line(1, "for round in range(3):")
			g.match(2)
			g.line(2, "n = (n * 7 + round) % 1000003")
		} else {
			g.match(1)
		}
		g.line(1, "out.push(n)")
		g.line(1, "out.push(last)")
	}
}

func (g *casesWriter) match(depth int) {
	g.line(depth, "match t:")
	rest := g.Intn(3) == 0
	for i, fields := range g.cases {
		if rest && i == len(g.cases)-1 {
			g.line(depth+1, "case _:")
			g.line(depth+2, "n += 3")
			break
		}
		numbers, texts, lists := []string{"m"}, []string{"s"}, []string(nil)
		var names []string
		var uses []func()
		for _, t := range fields {
			g.names++
			x := fmt.Sprintf("x%d", g.names)
			names = append(names, x)
			switch t {
			case "int", "u32":
				numbers = append(numbers, x, x)
			case "List[u8]":
				texts = append(texts, x, x)
			case "List[int]":
				lists = append(lists, x)
			case "Inner":
				numbers, texts = append(numbers, x+".n"), append(texts, x+".s")
			case "bool":
				uses = append(uses, func() { g.line(depth+2, "n += 5 if "+x+" else 9") })
			case "f64":
				uses = append(uses, func() { g.line(depth+2, "n += 1 if "+x+" < 7.5 else 2") })
			case "Other":
				uses = append(uses, func() {
					a, b, c, d := x+"a", x+"b", x+"c", x+"d"
					g.line(depth+2, "match "+x+":")
					g.line(depth+3, fmt.Sprintf("case Long(%s, %s):", a, b))
					g.use(depth+4, append(numbers, a, a), append(texts, b), lists)
					g.line(depth+3, fmt.Sprintf("case Few(%s, %s):", c, d))
					g.use(depth+4, append(numbers, d, d), append(texts, c), lists)
					g.line(depth+3, "case Nothing:")
					g.line(depth+4, "n += 11")
				})
			}
		}
		g.line(depth+1, fmt.Sprintf("case C%d(%s):", i, strings.Join(names, ", ")))
		for range 1 + g.Intn(2) {
			g.use(depth+2, numbers, texts, lists)
		}
		for _, use := range uses {
			use()
		}
	}
}

// use writes something that a case does with the numbers and the lists it has.
func (g *casesWriter) use(depth int, numbers, texts, lists []string) {
	g.names++
	a, b, s, i := pickOf(g, numbers...), pickOf(g, numbers...), pickOf(g, texts...), fmt.Sprintf("p%d", g.names)
	small := fmt.Sprintf("if %s %s %d:", a, pickOf(g, "<", "<="), pickOf(g, 100, 1000))
	switch g.Intn(9) {
	case 0: // a search that ends at a number
		j := "j" + i[1:]
		g.line(depth, "mut "+i+" = 0")
		g.line(depth, "mut "+j+" = "+pickOf(g, a, "0"))
		g.line(depth, fmt.Sprintf("while %s %s %s and %s < len(%s) and %s[%s] != %s:", j, pickOf(g, "<", "<="), b, i, s, s, i, pickOf(g, "'b'", "','")))
		g.line(depth+1, fmt.Sprintf("decreases len(%s) - %s", s, i))
		g.line(depth+1, i+" += 1")
		g.line(depth+1, j+" += 1")
		g.line(depth, "last = "+i)
	case 1: // a sum of products
		g.line(depth, small)
		g.line(depth+1, fmt.Sprintf("if %s > -1000:", a))
		g.line(depth+2, fmt.Sprintf("for %s in range(0, len(%s)):", i, s))
		g.line(depth+3, fmt.Sprintf("n += %s[%s] * %s", s, i, a))
	case 2:
		g.line(depth, fmt.Sprintf("if len(%s) > 0 and %s[0] == 'a':", s, s))
		g.line(depth+1, "n += 1")
	case 3: // what is found, one by one
		g.line(depth, fmt.Sprintf("for %s in range(0, len(%s)):", i, s))
		g.line(depth+1, fmt.Sprintf("if %s[%s] == ',':", s, i))
		g.line(depth+2, fmt.Sprintf("n = (n * 3 + %s) %% 1009", i))
		if g.Intn(2) == 0 {
			g.line(depth+1, fmt.Sprintf("if %s >= %s:", i, a))
			g.line(depth+2, "break")
		}
	case 4:
		g.line(depth, fmt.Sprintf("last = %s if %s < %s else %s", pickOf(g, "last", "n"), a, b, pickOf(g, "3", "-7")))
	case 5: // from one number to another
		g.line(depth, fmt.Sprintf("for %s in range(max(%s, 0), min(%s, len(%s))):", i, a, b, s))
		g.line(depth+1, fmt.Sprintf("n += %s[%s] & 15", s, i))
	case 6:
		if len(lists) == 0 {
			g.line(depth, fmt.Sprintf("n = (n + (%s & 0xff)) %% 1000003", a))
			return
		}
		xs := pickOf(g, lists...)
		g.line(depth, small)
		g.line(depth+1, fmt.Sprintf("if %s > -1000:", a))
		g.line(depth+2, fmt.Sprintf("for %s in range(0, len(%s)):", i, xs))
		g.line(depth+3, fmt.Sprintf("n += %s[%s] * %s", xs, i, a))
	case 7:
		g.line(depth, "mut made"+i+": bytes = []")
		g.line(depth, fmt.Sprintf("for %s in range(0, len(%s)):", i, s))
		g.line(depth+1, fmt.Sprintf("made%s.push(%s[%s] ^ 32)", i, s, i))
		g.line(depth, fmt.Sprintf("n += len(made%s) + (made%s[0] if len(made%s) > 0 else 0)", i, i, i))
	default:
		g.line(depth, fmt.Sprintf("n += (%s & 7) + len(%s)", a, s))
	}
}
