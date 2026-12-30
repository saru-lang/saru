package toolchain

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// guardTypes are types within each other, whose parts lie in the words of a value, in memory of their
// own, in a list or in a Shared.
const guardTypes = `type T = A(n: int) | B(l: T, r: T) | C(o: Option[T], k: int) | D(xs: List[T], s: string) | E(p: Rec, f: f64) | F(sh: Shared[Rec]) | G(u: u8, q: Result[T, Rec]) implements Clone

type Rec(m: int, t: Option[T], next: Option[Rec], ns: List[int]) implements Clone
`

// guards writes programs with conditions that ask first which case a value is, and then for a part
// that only this case has.
type guards struct {
	r     *rand.Rand
	names int
}

// tFields has the fields of the cases of T and their types, by a letter for each kind of a type.
var tFields = map[string][][2]string{
	"A": {{"n", "int"}}, "B": {{"l", "T"}, {"r", "T"}}, "C": {{"o", "OT"}, {"k", "int"}}, "D": {{"xs", "LT"}, {"s", "string"}},
	"E": {{"p", "Rec"}, {"f", "f64"}}, "F": {{"sh", "SR"}}, "G": {{"u", "int"}, {"q", "RT"}},
}

func (g *guards) pick(xs ...string) string { return xs[g.r.Intn(len(xs))] }

// test asks something of the value p of the type t, and gives a part that is there if it is so. A
// record is not asked for anything.
func (g *guards) test(p, t string) (is string, field, ft string) {
	switch t {
	case "T":
		c := g.pick("A", "B", "C", "D", "E", "F", "G", "B", "C")
		f := tFields[c][g.r.Intn(len(tFields[c]))]
		return p + " is " + c, p + "." + f[0], f[1]
	case "OT":
		return p + " is Some", p + ".value", "T"
	case "OR":
		return p + " is Some", p + ".value", "Rec"
	case "RT":
		if g.r.Intn(2) == 0 {
			return p + " is Ok", p + ".value", "T"
		}
		return p + " is Err", p + ".why", "Rec"
	case "LT":
		k := g.r.Intn(3)
		return fmt.Sprintf("len(%s) > %d", p, k), fmt.Sprintf("%s[%d]", p, g.r.Intn(k+1)), "T"
	case "LI":
		k := g.r.Intn(3)
		return fmt.Sprintf("len(%s) > %d", p, k), fmt.Sprintf("%s[%d]", p, g.r.Intn(k+1)), "int"
	case "int":
		return fmt.Sprintf("%s %s %d", p, g.pick("<", ">", "==", "!=", ">=", "<="), g.r.Intn(9)), p, "int"
	case "string":
		return fmt.Sprintf("%s == \"%s\"", p, g.pick("", "a", "ab")), p, "string"
	case "f64":
		return fmt.Sprintf("%s %s %d.5", p, g.pick("<", ">", "=="), g.r.Intn(5)), p, "f64"
	case "SR":
		p += ".value"
		fallthrough
	case "Rec":
		f := [][2]string{{"m", "int"}, {"t", "OT"}, {"next", "OR"}, {"ns", "LI"}}[g.r.Intn(4)]
		return "", p + "." + f[0], f[1]
	}
	panic(t)
}

func leafType(t string) bool { return t == "int" || t == "string" || t == "f64" }

// cond gives a condition about p, with others about its parts within it.
func (g *guards) cond(p, t string, deep int) string {
	is, f, ft := g.test(p, t)
	if is == "" {
		return g.cond(f, ft, deep)
	}
	if deep <= 0 || leafType(t) {
		return is
	}
	in := g.cond(f, ft, deep-1)
	switch g.r.Intn(8) {
	case 0, 1, 2:
		return "(" + is + " and " + in + ")"
	case 3:
		return "(not (" + is + ") or " + in + ")"
	case 4:
		return "(" + is + " implies " + in + ")"
	case 5:
		return "(" + in + " if " + is + " else " + g.cond(p, t, deep-1) + ")"
	case 6:
		return "(" + is + " and " + in + " and " + g.cond(f, ft, deep-1) + ")"
	}
	return "(" + g.cond(p, t, deep-1) + " and " + is + " and " + in + ")"
}

// match gives the lines of a match over p whose cases ask for the case of a part and end the function.
func (g *guards) match(p string, deep int) []string {
	at := func(n int) string { return fmt.Sprintf("m%d", n) }
	g.names += 4
	a, b, c, d := at(g.names), at(g.names+1), at(g.names+2), at(g.names+3)
	arm := func(pattern, part, of string) []string {
		if deep > 0 && of == "T" && g.r.Intn(2) == 0 {
			return append([]string{"    case " + pattern + ":"}, indented(g.match(part, deep-1))...)
		}
		return []string{"    case " + pattern + ": return " + g.cond(part, of, 2)}
	}
	arms := [][]string{
		arm("B(A("+a+"), _) if "+a+" > 2", a, "int"),
		arm("C(Some("+b+"), "+c+") if "+c+" > 1", b, "T"),
		arm("C(Some(B("+b+", C(None, _))), 1 | 3)", b, "T"),
		arm("E(Rec("+c+", Some("+d+"), _, _), _) if "+c+" > 0", d, "T"),
		arm("G(_, Ok(A(3)))", p, "T"),
		arm("G(_, Err(Rec(_, None, Some("+b+"), _)))", b, "Rec"),
	}
	g.r.Shuffle(len(arms), func(i, j int) { arms[i], arms[j] = arms[j], arms[i] })
	out := []string{"match " + p + ":"}
	for _, a := range arms[:2+g.r.Intn(4)] {
		out = append(out, a...)
	}
	return append(out, "    case _: return "+g.cond(p, "T", 1)) // which is there for each case that is left
}

func indented(lines []string) (out []string) {
	for _, l := range lines {
		out = append(out, "        "+l)
	}
	return out
}

// num gives a number that is made of p.
func (g *guards) num(p, t string, deep int) string {
	is, f, ft := g.test(p, t)
	if is == "" {
		return g.num(f, ft, deep)
	}
	if t == "int" {
		switch g.r.Intn(4) {
		case 0:
			return "(" + p + " // 3 if " + p + " > 2 else 5)"
		case 1:
			return "(1000 // " + p + " if " + p + " > 0 else 7)"
		}
		return p
	}
	if t == "string" {
		return p + ".countBytes()"
	}
	if t == "f64" {
		return "f64.trunc(" + p + ")"
	}
	if deep <= 0 {
		return g.pick("1", "2")
	}
	return "(" + g.num(f, ft, deep-1) + " if " + is + " else " + g.num(p, t, deep-1) + ")"
}

// val gives a value of the type t.
func (g *guards) val(t string, deep int) string {
	switch t {
	case "T":
		if deep <= 0 {
			return fmt.Sprintf("A(%s)", g.val("int", 0))
		}
		c := g.pick("A", "B", "C", "D", "E", "F", "G", "B", "C")
		var in []string
		for _, f := range tFields[c] {
			in = append(in, g.val(f[1], deep-1))
		}
		return c + "(" + strings.Join(in, ", ") + ")"
	case "OT", "OR":
		if g.r.Intn(3) == 0 || deep <= 0 {
			return "None"
		}
		return "Some(" + g.val(map[string]string{"OT": "T", "OR": "Rec"}[t], deep-1) + ")"
	case "RT":
		if g.r.Intn(2) == 0 {
			return "Ok(" + g.val("T", deep-1) + ")"
		}
		return "Err(" + g.val("Rec", deep-1) + ")"
	case "LT", "LI":
		var in []string
		for range g.r.Intn(4) {
			in = append(in, g.val(map[string]string{"LT": "T", "LI": "int"}[t], deep-1))
		}
		return "[" + strings.Join(in, ", ") + "]"
	case "int":
		return g.pick("n", "1", "3", "8", "n + 2", "0")
	case "string":
		return g.pick(`""`, `"a"`, `"ab"`)
	case "f64":
		return g.pick("0.5", "1.5", "4.0", "-2.5")
	case "SR":
		return "Shared.new(" + g.val("Rec", deep) + ")"
	case "Rec":
		return "Rec(" + g.val("int", 0) + ", " + g.val("OT", deep-1) + ", " + g.val("OR", deep-1) + ", " + g.val("LI", 0) + ")"
	}
	panic(t)
}

func (g *guards) program() string {
	var b strings.Builder
	b.WriteString(guardTypes)
	k := 6
	for i := range k {
		switch g.r.Intn(6) {
		case 0, 1:
			fmt.Fprintf(&b, "fn c%d(t: T) -> bool:\n    return %s\n", i, g.cond("t", "T", 3))
		case 2:
			fmt.Fprintf(&b, "fn c%d(t: T) -> bool:\n    return %s > 2\n", i, g.num("t", "T", 3))
		case 3:
			fmt.Fprintf(&b, "fn c%d(t: T) -> bool:\n    mut k = 0\n    for i in range(3):\n        if %s:\n            k += %s\n        if %s:\n            k += i\n    return k %% 2 == 0\n", i, g.cond("t", "T", 3), g.num("t", "T", 2), g.cond("t", "T", 2))
		case 4:
			fmt.Fprintf(&b, "fn c%d(t: T) -> bool:\n    %s\n", i, strings.Join(g.match("t", 1), "\n    "))
		case 5:
			most := g.r.Intn(4) + 1
			fmt.Fprintf(&b, "fn c%d(t: T) -> bool:\n    k = %s\n    mut sum = 0\n    ns = [k, %s, 0]\n    for i in range(%d):\n        if i < len(ns) and ns[i] > 0:\n            sum += 100 // ns[i] + (%s)\n        if k > 0:\n            sum += 1000 // k\n    return sum %% 3 == 1\n",
				i, g.num("t", "T", 3), g.num("t", "T", 2), most, g.num("t", "T", 2))
		}
	}
	b.WriteString("fn made(n: int) -> List[T]:\n    return [\n")
	for range 14 {
		b.WriteString("        " + g.val("T", 3) + ",\n")
	}
	b.WriteString("    ]\nimpl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n    n = len(xs)\n    for t in made(n):\n        mut sum = 0\n")
	for i := range k {
		fmt.Fprintf(&b, "        if c%d(t):\n            sum += %d\n", i, 1<<i)
	}
	b.WriteString("        out.push(sum)\n    return out\n")
	return b.String()
}

// TestRandomConditions compares programs that read a part of a value behind the question whether it is
// there with what the interpreter gives. PROGRAMS and SEED are as for TestRandomPrograms.
func TestRandomConditions(t *testing.T) {
	t.Parallel()
	count, first := 30, 0
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	target, long := tested(t), allowTooLong(t, count)
	for i := range count {
		seed := int64(first + i)
		t.Run(strconv.FormatInt(seed, 10), func(t *testing.T) {
			t.Parallel()
			g := &guards{r: rand.New(rand.NewSource(seed))}
			code := g.program()
			var without []string
			for _, p := range ir.Passes {
				if g.r.Intn(4) == 0 {
					without = append(without, p)
				}
			}
			says, ran := unlike(t, filepath.Join(t.TempDir(), "f"), code, []int64{1, 2, 3}, false, native.Options{Target: target, Without: without, Spills: spilled(seed)})
			if !long.is(says, ran) && (!ran || says != "") {
				t.Errorf("without %v: %s\n%s", without, says, code)
			}
		})
	}
}
