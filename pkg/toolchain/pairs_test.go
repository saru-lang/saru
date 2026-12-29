package toolchain

import (
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// Every operation of the language on two numbers gives in machine code what the
// interpreter gives, for each pair of types and at the limits of all of them. Each runs
// four times: with numbers that come from lists, so that nothing is known of them when the
// program is made, with one that is written in the program, on either side, and with both.
// What the operation allows is worked out here, so the test also knows the results. Floats
// are alive beside it, which it must not touch.
//
// [spec: building/optimizations-keep-the-meaning]
func TestNumbersOfAllTypes(t *testing.T) {
	t.Parallel()
	target := tested(t)
	for i, a := range numberTypes {
		for k, b := range numberTypes {
			for known := range 4 {
				t.Run(fmt.Sprintf("%s %s %s", a, b, []string{"unknown", "left known", "right known", "known"}[known]), func(t *testing.T) {
					t.Parallel()
					of := &numberPairs{a: a, b: b, known: known, r: rand.New(rand.NewSource(int64(i*100 + k*10 + known)))}
					code, want, groups := of.program()
					sameNumbers(t, code, want, groups, i+k+known, target)
				})
			}
		}
	}
}

// sameNumbers compares what a program writes with what is wanted and what the interpreter
// gives, as it is made for use, with no value in a register, and in one of three other ways:
// without the passes, or with some values in registers and others not.
func sameNumbers(t *testing.T, code string, want []string, groups, way int, target string) {
	c, err := compared(code, nil)
	if err != nil {
		t.Fatalf("%v\n%s", err, code)
	}
	var parts []string
	for i := range groups {
		v, err := interp.Run(c.prog, c.f, []*interp.Value{interp.ListValue(int64(i))})
		if err != nil {
			t.Fatalf("the interpreter: %v\n%s", err, code)
		}
		for _, p := range v.Parts {
			parts = append(parts, p.String())
		}
	}
	names := strings.Split(code, "\n")
	differ := func(who string, got []string) {
		for i := range max(len(got), len(want)) {
			g, w := "nothing", "nothing"
			if i < len(got) {
				g = got[i]
			}
			if i < len(want) {
				w, _, _ = strings.Cut(want[i], " ")
			}
			if g != w {
				of := ""
				if i < len(want) {
					of = want[i]
				}
				t.Fatalf("%s gives %s and not %s\n%s", who, g, of, strings.Join(names[:min(len(names), 12)], "\n"))
			}
		}
	}
	differ("the interpreter", parts)
	more := []native.Options{{Without: ir.Passes}, {Spills: 2}, {Spills: 3, Without: ir.Passes}}
	for _, o := range []native.Options{{}, {Spills: 1}, more[way%len(more)]} {
		o.CheckMemory, o.Target = true, target
		made, err := executable(c.prog, c.f, o)
		if err != nil {
			t.Fatal(err)
		}
		exe := t.TempDir() + "/f"
		if err := install(exe, made); err != nil {
			t.Fatal(err)
		}
		out, err := starting.run(false, exe, "-1")
		if err != nil {
			t.Fatalf("the machine code (spills %d, without %v): %v, after %d of %d numbers", o.Spills, o.Without, err, len(strings.Fields(out)), len(want))
		}
		differ(fmt.Sprintf("the machine code (spills %d, without %v)", o.Spills, o.Without), strings.Fields(out))
	}
}

var numberTypes = []string{"int", "u8", "u16", "u32", "u64"}

func typeOf(name string) *core.Type {
	return &core.Type{Kind: map[string]core.TypeKind{"int": core.I64, "u8": core.U8, "u16": core.U16, "u32": core.U32, "u64": core.U64}[name]}
}

// limitsOf gives the numbers of a type that tests take: those where a type ends or a bit
// more is needed, and the ones beside them.
func limitsOf(name string) (out []*big.Int) {
	of := typeOf(name)
	add := func(n *big.Int) {
		if of.Has(n) && !slices.ContainsFunc(out, func(m *big.Int) bool { return m.Cmp(n) == 0 }) {
			out = append(out, n)
		}
	}
	for _, by := range []uint{0, 7, 8, 15, 16, 31, 32, 63, 64} {
		for _, beside := range []int64{-1, 0, 1} {
			n := new(big.Int).Lsh(big.NewInt(1), by)
			n.Add(n, big.NewInt(beside))
			add(n)
			add(new(big.Int).Neg(n))
		}
	}
	for _, n := range []int64{3, 7, 10, 62} {
		add(big.NewInt(n))
	}
	return out
}

// spelled gives a number as a program says it. The smallest int is no literal, since what
// stands behind the sign would be too large.
func spelled(n *big.Int) string {
	if n.IsInt64() && n.Int64() == math.MinInt64 {
		return "-9223372036854775807 - 1"
	}
	return n.String()
}

var word64s = new(big.Int).Lsh(big.NewInt(1), 64)

// An operation is written with x and y. It gives a number of the type gives, or of the one
// that arithmetic has if that is "", or a truth. The result is nil where it is not allowed.
type operation struct {
	text  string
	gives string
	of    func(x, y *big.Int) *big.Int
}

func truthOf(is func(c int) bool) func(x, y *big.Int) *big.Int {
	return func(x, y *big.Int) *big.Int {
		if is(x.Cmp(y)) {
			return big.NewInt(1)
		}
		return new(big.Int)
	}
}

func natural(ns ...*big.Int) bool {
	return !slices.ContainsFunc(ns, func(n *big.Int) bool { return n.Sign() < 0 })
}

// onBits is for operations on bits, which want numbers that are not negative.
func onBits(op func(z, x, y *big.Int) *big.Int) func(x, y *big.Int) *big.Int {
	return func(x, y *big.Int) *big.Int {
		if !natural(x, y) {
			return nil
		}
		return op(new(big.Int), x, y)
	}
}

func wrapped(op func(z, x, y *big.Int) *big.Int) func(x, y *big.Int) *big.Int {
	return func(x, y *big.Int) *big.Int {
		if !natural(x, y) {
			return nil
		}
		return new(big.Int).Mod(op(new(big.Int), x, y), word64s)
	}
}

// fitting is for a function of std::math::bits on the first number, which has so many bits.
func fitting(size int, of func(n uint64) uint64) func(x, y *big.Int) *big.Int {
	return func(x, y *big.Int) *big.Int {
		if !natural(x) || x.BitLen() > size {
			return nil
		}
		return new(big.Int).SetUint64(of(x.Uint64()))
	}
}

func reversedBy(size, piece int) func(n uint64) uint64 {
	return func(n uint64) (out uint64) {
		for i := 0; i < size; i += piece {
			out |= n >> i & (1<<piece - 1) << (size - piece - i)
		}
		return out
	}
}

func zerosBelow(size int) func(n uint64) uint64 {
	return func(n uint64) (count uint64) {
		for int(count) < size && n>>count&1 == 0 {
			count++
		}
		return count
	}
}

func shiftBy(x, y *big.Int, op func(z, x *big.Int, n uint) *big.Int) *big.Int {
	if !natural(x, y) || y.Cmp(big.NewInt(62)) > 0 {
		return nil
	}
	return op(new(big.Int), x, uint(y.Int64()))
}

func turnedBy(size int) func(x, y *big.Int) *big.Int {
	return func(x, y *big.Int) *big.Int {
		if !natural(x, y) || x.BitLen() > size || y.Cmp(big.NewInt(64)) > 0 {
			return nil
		}
		n, all := uint(y.Uint64())%uint(size), new(big.Int).Lsh(big.NewInt(1), uint(size))
		up := new(big.Int).Lsh(x, n)
		return up.Add(up.Mod(up, all), new(big.Int).Rsh(x, uint(size)-n))
	}
}

var operations = func() []operation {
	quotient := func(rest bool) func(x, y *big.Int) *big.Int {
		return func(x, y *big.Int) *big.Int {
			if y.Sign() <= 0 {
				return nil
			}
			q, r := new(big.Int).DivMod(x, y, new(big.Int))
			if rest {
				return r
			}
			return q
		}
	}
	all := []operation{
		{"x + y", "", func(x, y *big.Int) *big.Int { return new(big.Int).Add(x, y) }},
		{"x - y", "", func(x, y *big.Int) *big.Int { return new(big.Int).Sub(x, y) }},
		{"x * y", "", func(x, y *big.Int) *big.Int { return new(big.Int).Mul(x, y) }},
		{"x // y", "", quotient(false)},
		{"x % y", "", quotient(true)},
		{"x & y", "", onBits((*big.Int).And)},
		{"x | y", "", onBits((*big.Int).Or)},
		{"x ^ y", "", onBits((*big.Int).Xor)},
		{"x << y", "left", func(x, y *big.Int) *big.Int { return shiftBy(x, y, (*big.Int).Lsh) }},
		{"x >> y", "left", func(x, y *big.Int) *big.Int { return shiftBy(x, y, (*big.Int).Rsh) }},
		{"x < y", "bool", truthOf(func(c int) bool { return c < 0 })},
		{"x <= y", "bool", truthOf(func(c int) bool { return c <= 0 })},
		{"x > y", "bool", truthOf(func(c int) bool { return c > 0 })},
		{"x >= y", "bool", truthOf(func(c int) bool { return c >= 0 })},
		{"x == y", "bool", truthOf(func(c int) bool { return c == 0 })},
		{"x != y", "bool", truthOf(func(c int) bool { return c != 0 })},
		{"not x < y", "bool", truthOf(func(c int) bool { return c >= 0 })},
		{"x < y or x == y", "bool", truthOf(func(c int) bool { return c <= 0 })},
		{"x <= y and y <= x", "bool", truthOf(func(c int) bool { return c == 0 })},
		{"(x + y) % WORD", "u64", wrapped((*big.Int).Add)},
		{"(x - y) % WORD", "u64", wrapped((*big.Int).Sub)},
		{"(x * y) % WORD", "u64", wrapped((*big.Int).Mul)},
		{"(x * y + x) % WORD", "u64", wrapped(func(z, x, y *big.Int) *big.Int { return z.Add(z.Mul(x, y), x) })},
		{"(x * y + 1442695040888963407) % WORD", "u64", wrapped(func(z, x, y *big.Int) *big.Int { return z.Add(z.Mul(x, y), big.NewInt(1442695040888963407)) })},
		{"(x - x * y) % WORD", "u64", wrapped(func(z, x, y *big.Int) *big.Int { return z.Sub(x, z.Mul(x, y)) })},
		{"((x << 5) % WORD + y) % WORD", "u64", wrapped(func(z, x, y *big.Int) *big.Int { return z.Add(z.Lsh(x, 5), y) })},
		{"(x * y + x) % WORD % 0x100000000", "u64", onBits(func(z, x, y *big.Int) *big.Int { return z.Mod(z.Add(z.Mul(x, y), x), big.NewInt(1<<32)) })},
		{"(x - y) % WORD % 0x100000000", "u64", onBits(func(z, x, y *big.Int) *big.Int { return z.Mod(z.Sub(x, y), big.NewInt(1<<32)) })},
		{"x & (0xffffffffffffffff ^ y)", "u64", onBits((*big.Int).AndNot)},
		{"bits.rotateLeft64(x, 13) ^ y", "u64", onBits(func(z, x, y *big.Int) *big.Int { return z.Xor(turnedBy(64)(x, big.NewInt(13)), y) })},
		{"x * y >> 64", "u64", onBits(func(z, x, y *big.Int) *big.Int { return z.Rsh(z.Mul(x, y), 64) })},
		{"x if x < y else y", "", func(x, y *big.Int) *big.Int {
			if x.Cmp(y) < 0 {
				return x
			}
			return y
		}},
		{"y if x <= y else x", "", func(x, y *big.Int) *big.Int {
			if x.Cmp(y) <= 0 {
				return y
			}
			return x
		}},
		{"-x", "alone", func(x, y *big.Int) *big.Int { return new(big.Int).Neg(x) }},
		{"f64.trunc(f64(x) / 4096.0)", "int", func(x, y *big.Int) *big.Int {
			if x.BitLen() > 52 {
				return nil // it would have to be rounded here too
			}
			return new(big.Int).Quo(x, big.NewInt(4096))
		}},
		{"f64.bits(f64(x)) ^ f64.bits(f64(x))", "u64", func(x, y *big.Int) *big.Int {
			if !typeOf("int").Has(x) {
				return nil
			}
			return new(big.Int)
		}},
		{"rounds(x, y)", "int", func(x, y *big.Int) *big.Int {
			n := new(big.Int).Sub(y, x)
			if !typeOf("int").Has(x) || !typeOf("int").Has(y) || n.Cmp(big.NewInt(4)) > 0 {
				return nil
			}
			if n.Sign() < 0 {
				return n.SetInt64(0)
			}
			return n
		}},
		{"places[x] + places[y]", "int", func(x, y *big.Int) *big.Int {
			if !natural(x, y) || x.Cmp(big.NewInt(9)) >= 0 || y.Cmp(big.NewInt(9)) >= 0 {
				return nil
			}
			n := new(big.Int).Add(x, y)
			return n.Mul(n, big.NewInt(100))
		}},
		{"len(places[x:y])", "int", func(x, y *big.Int) *big.Int {
			if !natural(x, y) || x.Cmp(y) > 0 || y.Cmp(big.NewInt(9)) > 0 {
				return nil
			}
			return new(big.Int).Sub(y, x)
		}},
	}
	for _, by := range []struct {
		name string
		of   func(x, y *big.Int) *big.Int
	}{{"plus", all[0].of}, {"minus", all[1].of}, {"times", all[2].of}, {"over", all[3].of}, {"rest", all[4].of}} {
		all = append(all, operation{by.name + "(x, y)", "", by.of})
	}
	for _, to := range numberTypes {
		all = append(all, operation{"x", to, func(x, y *big.Int) *big.Int { return new(big.Int).Set(x) }})
	}
	sum := func(x, y *big.Int, sign int64) (*big.Int, *big.Int) {
		n := new(big.Int).Add(x, new(big.Int).Mul(big.NewInt(sign), new(big.Int).Add(y, big.NewInt(1))))
		carry, low := new(big.Int).DivMod(n, word64s, new(big.Int))
		return low, carry.Abs(carry)
	}
	inWord := func(of func(x, y *big.Int) *big.Int) func(x, y *big.Int) *big.Int {
		return func(x, y *big.Int) *big.Int {
			if !natural(x, y) {
				return nil
			}
			return of(x, y)
		}
	}
	divided := func(rest bool) func(x, y *big.Int) *big.Int {
		return inWord(func(x, y *big.Int) *big.Int {
			if y.Cmp(big.NewInt(2)) < 0 {
				return nil
			}
			return quotient(rest)(new(big.Int).Add(x, word64s), y)
		})
	}
	all = append(all,
		operation{"bits.add64(x, y, 1).low", "u64", inWord(func(x, y *big.Int) *big.Int { low, _ := sum(x, y, 1); return low })},
		operation{"bits.add64(x, y, 1).carry", "int", inWord(func(x, y *big.Int) *big.Int { _, carry := sum(x, y, 1); return carry })},
		operation{"bits.sub64(x, y, 1).low", "u64", inWord(func(x, y *big.Int) *big.Int { low, _ := sum(x, y, -1); return low })},
		operation{"bits.sub64(x, y, 1).borrow", "int", inWord(func(x, y *big.Int) *big.Int { _, carry := sum(x, y, -1); return carry })},
		operation{"bits.mul64(x, y).high", "u64", onBits(func(z, x, y *big.Int) *big.Int { return z.Rsh(z.Mul(x, y), 64) })},
		operation{"bits.mul64(x, y).low", "u64", wrapped((*big.Int).Mul)},
		operation{"bits.div64(1, x, y).quotient", "u64", divided(false)},
		operation{"bits.div64(1, x, y).rest", "u64", divided(true)},
		// These two have the type of the first number, which the other then has to fit.
		operation{"min(x, y)", "first", func(x, y *big.Int) *big.Int {
			if x.Cmp(y) < 0 {
				return x
			}
			return y
		}},
		operation{"max(x, y)", "first", func(x, y *big.Int) *big.Int {
			if x.Cmp(y) > 0 {
				return x
			}
			return y
		}},
		operation{"3 <= x < y", "bool", func(x, y *big.Int) *big.Int {
			return truthOf(func(c int) bool { return c < 0 && x.Cmp(big.NewInt(3)) >= 0 })(x, y)
		}},
		operation{"x < 9223372036854775807", "bool", func(x, y *big.Int) *big.Int {
			return truthOf(func(c int) bool { return c < 0 })(x, big.NewInt(math.MaxInt64))
		}},
		operation{"x in [y, 7]", "bool", func(x, y *big.Int) *big.Int {
			return truthOf(func(c int) bool { return c == 0 || x.Cmp(big.NewInt(7)) == 0 })(x, y)
		}},
		operation{"Both(x, y) == Both(7, y)", "bool", func(x, y *big.Int) *big.Int {
			return truthOf(func(c int) bool { return c == 0 })(x, big.NewInt(7))
		}},
		operation{"sorted(x, y)", "", func(x, y *big.Int) *big.Int {
			if x.Cmp(y) < 0 {
				return x
			}
			return y
		}},
		operation{"matched(x)", "int", func(x, y *big.Int) *big.Int {
			return big.NewInt(int64(slices.IndexFunc(matchedNumbers, func(n string) bool { return n == x.String() }) + 1))
		}},
		operation{"len(f\"{x}\")", "int", func(x, y *big.Int) *big.Int {
			if !typeOf("int").Has(x) {
				return nil
			}
			return big.NewInt(int64(len(x.String())))
		}})
	for _, size := range []int{8, 16, 32, 64} {
		name := func(s string) string { return fmt.Sprintf("bits.%s%d(x)", s, size) }
		all = append(all,
			operation{name("leadingZeros"), "int", fitting(size, func(n uint64) uint64 { return uint64(size - new(big.Int).SetUint64(n).BitLen()) })},
			operation{name("trailingZeros"), "int", fitting(size, zerosBelow(size))},
			operation{name("reverse"), "u64", fitting(size, reversedBy(size, 1))},
			operation{fmt.Sprintf("bits.rotateLeft%d(x, y)", size), "u64", turnedBy(size)})
		if size > 8 {
			all = append(all, operation{name("reverseBytes"), "u64", fitting(size, reversedBy(size, 8))})
		}
	}
	return append(all, operation{"bits.countOnes64(x)", "int", fitting(64, func(n uint64) uint64 {
		count := uint64(0)
		for ; n > 0; n >>= 1 {
			count += n & 1
		}
		return count
	})})
}()

var matchedNumbers = []string{"0", "1", "127", "128", "255", "256", "65535", "2147483647", "2147483648", "4294967295", "4294967296", "9223372036854775807", "9223372036854775808", "18446744073709551615"}

// helpers are what the operations call. A is the type of x, B that of y and R that of a
// sum of both.
func (p *numberPairs) helpers() string {
	text := `
type Both(x: A, y: B) implements Clone

fn rounds(from: int, to: int) -> int:
    mut n = 0
    for _ in range(from, to):
        n += 1
    return n

fn sorted(x: A, y: B) -> R:
    mut both: List[R] = [x, y]
    both.sort()
    return both[0]
`
	for _, by := range [][2]string{{"plus", "+="}, {"minus", "-="}, {"times", "*="}, {"over", "//="}, {"rest", "%="}} {
		text += fmt.Sprintf("\nfn %s(x: A, y: B) -> R:\n    mut out: R = 0\n    out += x\n    out %s y\n    return out\n", by[0], by[1])
	}
	text += "\nfn matched(x: A) -> int:\n    match x:\n"
	for i, n := range matchedNumbers {
		if m, _ := new(big.Int).SetString(n, 10); typeOf(p.a).Has(m) {
			text += fmt.Sprintf("        case %s: return %d\n", n, i+1)
		}
	}
	text += "        case _: return 0\n"
	return regexp.MustCompile(`\b[ABR]\b`).ReplaceAllStringFunc(text, func(s string) string {
		return map[string]string{"A": p.a, "B": p.b, "R": arithmetic(p.a, p.b)}[s]
	})
}

// numberPairs writes the program for two types.
type numberPairs struct {
	a, b  string
	known int // 1 for the left number and 2 for the right one
	r     *rand.Rand
	text  strings.Builder
	want  []string
	names int
	// The interpreter runs one group of the parts at a time, as it takes only so many steps.
	// The machine code gets -1 and runs all. begun is how many there are.
	groups, begun int
}

func (p *numberPairs) line(depth int, format string, args ...any) {
	p.text.WriteString(strings.Repeat("    ", depth) + fmt.Sprintf(format, args...) + "\n")
}

// arithmetic gives the type that a sum of two numbers has.
func arithmetic(a, b string) string {
	if a == "u64" || b == "u64" {
		return "u64"
	}
	return "int"
}

// allowed gives the result of an operation, or nil if the numbers cannot have it. An int
// becomes a u64 beside one, so there it cannot be negative.
func (p *numberPairs) allowed(o operation, x, y *big.Int) *big.Int {
	if strings.Contains(strings.ReplaceAll(o.text, "Bytes", ""), "y") && arithmetic(p.a, p.b) == "u64" && !natural(x, y) {
		return nil
	}
	if o.gives == "first" && !typeOf(p.a).Has(y) {
		return nil
	}
	n := o.of(x, y)
	of := p.gives(o)
	if n == nil || of != "bool" && !typeOf(of).Has(n) {
		return nil
	}
	return n
}

func (p *numberPairs) gives(o operation) string {
	switch o.gives {
	case "":
		return arithmetic(p.a, p.b)
	case "left":
		return arithmetic(p.a, "int")
	case "first":
		return p.a
	case "alone":
		return arithmetic(p.a, "int")
	}
	return o.gives
}

func (p *numberPairs) show(depth int, o operation, beside bool) {
	text, of := strings.ReplaceAll(o.text, "WORD", loopWord), p.gives(o)
	p.line(depth, "r: %s = %s", of, text)
	if beside {
		p.line(depth, "more += half")
		p.line(depth, "less -= quarter")
	}
	if of == "bool" {
		p.line(depth, "out.push(1 if r else 0)")
		return
	}
	p.line(depth, "out.push(r >> 32)")
	p.line(depth, "out.push(r & 0xffffffff)")
}

const loopWord = "0x10000000000000000"

func (p *numberPairs) wants(o operation, x, y, n *big.Int) {
	say := func(n *big.Int) {
		p.want = append(p.want, fmt.Sprintf("%s for %s with x = %s, a %s, and y = %s, a %s", n, o.text, x, p.a, y, p.b))
	}
	if p.gives(o) == "bool" {
		say(n)
		return
	}
	say(new(big.Int).Rsh(n, 32))
	say(new(big.Int).And(n, big.NewInt(1<<32-1)))
}

func (p *numberPairs) program() (code string, want []string, groups int) {
	xs, ys := limitsOf(p.a), limitsOf(p.b)
	var calls, body strings.Builder
	uses := func(o operation, name string) bool { return regexp.MustCompile(`\b` + name + `\b`).MatchString(o.text) }
	// function writes a part of the program. It gets a list for each number that is not
	// written in it.
	function := func(o operation, left, right string, write func(depth int)) {
		p.names++
		p.text.Reset()
		var takes, given []string
		if uses(o, "x") && strings.HasPrefix(left, "xs") {
			takes, given = append(takes, "xs: List["+p.a+"], "), append(given, "xs, ")
		}
		if uses(o, "y") && strings.HasPrefix(right, "ys") {
			takes, given = append(takes, "ys: List["+p.b+"], "), append(given, "ys, ")
		}
		if p.begun > p.groups && len(p.want) > 400*p.begun {
			p.groups++
		}
		if p.groups == p.begun {
			fmt.Fprintf(&calls, "    if group[0] in [%d, -1]:\n", p.groups)
			p.begun++
		}
		fmt.Fprintf(&calls, "        part%d(%smut out)\n", p.names, strings.Join(given, ""))
		p.line(0, "\nfn part%d(%smut out: List[int]):", p.names, strings.Join(takes, ""))
		if uses(o, "places") {
			p.line(1, "places = [0, 100, 200, 300, 400, 500, 600, 700, 800]")
		}
		depth := 1
		if write != nil {
			// Two floats are alive wherever the operation runs, and no call is among
			// what runs before they are needed, so they stay in their registers.
			p.line(1, "mut more = 0.0")
			p.line(1, "mut less = 0.0")
			write(1)
			depth = 2
			p.line(2, "half = f64(at) * 0.5")
			p.line(2, "quarter = f64(at) * 0.25")
		}
		if uses(o, "x") {
			p.line(depth, "x: %s = %s", p.a, left)
		}
		if uses(o, "y") {
			p.line(depth, "y: %s = %s", p.b, right)
		}
		p.show(depth, o, write != nil)
		if write != nil {
			p.line(1, "out.push(f64.trunc(more * 2.0))")
			p.line(1, "out.push(f64.trunc(less * 4.0))")
		}
		body.WriteString(p.text.String())
	}
	// rounds writes a loop over the pairs that an operation allows.
	rounds := func(o operation, xs, ys []*big.Int, left, right string) {
		var at []string
		write := func() {
			switch {
			case len(at) == 0:
				return
			case !strings.Contains(left, "at") && !uses(o, "y"):
				function(o, left, right, nil)
			default:
				function(o, left, right, func(depth int) { p.line(depth, "for at in [%s]:", strings.Join(at, ", ")) })
				sum := 0
				for _, n := range at {
					n, _ := strconv.Atoi(n)
					sum += n
				}
				for _, n := range []int{sum, -sum} {
					p.want = append(p.want, fmt.Sprintf("%d for the float beside %s", n, o.text))
				}
			}
			at = nil
		}
		for i, x := range xs {
			for k, y := range ys {
				if n := p.allowed(o, x, y); n != nil {
					at = append(at, fmt.Sprint(i*100+k))
					p.wants(o, x, y, n)
				}
				if !uses(o, "y") {
					break
				}
			}
			if len(at) > 300 {
				write()
			}
		}
		write()
	}
	for _, o := range operations {
		if !uses(o, "y") && (p.b != "int" || p.known > 1) {
			continue // the other type makes no difference
		}
		switch p.known {
		case 0:
			rounds(o, xs, ys, "xs[at // 100]", "ys[at % 100]")
		case 1:
			for _, i := range p.r.Perm(len(xs))[:min(len(xs), 2)] {
				rounds(o, xs[i:i+1], ys, spelled(xs[i]), "ys[at]")
			}
		case 2:
			for _, k := range p.r.Perm(len(ys))[:min(len(ys), 2)] {
				rounds(o, xs, ys[k:k+1], "xs[at // 100]", spelled(ys[k]))
			}
		case 3:
			for range 4 {
				x, y := xs[p.r.Intn(len(xs))], ys[p.r.Intn(len(ys))]
				if n := p.allowed(o, x, y); n != nil {
					p.wants(o, x, y, n)
					function(o, spelled(x), spelled(y), nil)
				}
			}
		}
	}
	list := func(ns []*big.Int) string {
		var parts []string
		for _, n := range ns {
			parts = append(parts, spelled(n))
		}
		return strings.Join(parts, ", ")
	}
	return "use std::math::bits\n\nimpl f(group: List[int]) -> List[int]:\n    mut out: List[int] = []\n" +
		fmt.Sprintf("    xs: List[%s] = [%s]\n    ys: List[%s] = [%s]\n", p.a, list(xs), p.b, list(ys)) +
		calls.String() + "    return out if len(xs) + len(ys) > 0 else []\n" + body.String() + p.helpers(), p.want, p.begun
}
