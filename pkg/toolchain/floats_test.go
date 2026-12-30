package toolchain

import (
	"fmt"
	"math"
	"math/rand"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// floats uses every operation on floats, more of them at once than there are
// registers, in memory, across calls and in recursion.
const floats = `
fn signed(x: f64) -> int:
    word = f64.bits(x)
    low: int = word % 0x8000000000000000
    return low if word < 0x8000000000000000 else low - 0x7fffffffffffffff - 1
type Pair(x: f64, tag: u8, y: f64) implements Clone
type Shape = Dot | Line(length: f64) | Box(w: f64, h: f64)
fn less(a: f64, b: f64) -> bool:
    return a < b
fn area(s: Shape) -> f64:
    match s:
        case Dot:
            return 0.0
        case Line(l):
            return -l
        case Box(w, h):
            return w * h
fn deep(n: int, x: f64) -> f64:
    decreases n
    if n <= 0:
        return x
    y = deep(n - 1, x * 0.75 + 1.0)
    return y / 3.0 + x
fn many(s: f64, t: f64) -> f64:
    aa = s * 1.0 + t / 2.5
    bb = s * 2.0 + t / 3.5
    cc = s * 3.0 + t / 4.5
    dd = s * 4.0 + t / 5.5
    ee = s * 5.0 + t / 6.5
    ff = s * 6.0 + t / 7.5
    gg = s * 7.0 + t / 8.5
    hh = s * 8.0 + t / 9.5
    ii = s * 9.0 + t / 10.5
    jj = s * 10.0 + t / 11.5
    kk = s * 11.0 + t / 12.5
    ll = s * 12.0 + t / 13.5
    mm = s * 13.0 + t / 14.5
    nn = s * 14.0 + t / 15.5
    oo = s * 15.0 + t / 16.5
    pp = s * 16.0 + t / 17.5
    qq = s * 17.0 + t / 18.5
    rr = s * 18.0 + t / 19.5
    ss = s * 19.0 + t / 20.5
    tt = s * 20.0 + t / 21.5
    mut n = 0.0
    for i in range(6):
        n = n * 0.5 + aa * bb + bb * cc + cc * dd + dd * ee + ee * ff + ff * gg + gg * hh + hh * ii + ii * jj + jj * kk + kk * ll + ll * mm + mm * nn + nn * oo + oo * pp + pp * qq + qq * rr + rr * ss + ss * tt - deep(i, n)
    return n + aa - bb - cc - dd - ee - ff - gg - hh - ii - jj - kk - ll - mm - nn - oo - pp - qq - rr - ss - tt

fn across(xs: List[f64], k: f64) -> List[f64]:
    mut a = xs.clone()
    mut b: List[f64] = []
    mut rows: List[List[f64]] = []
    for i in range(len(xs)):
        b.push(xs[i] / 3.0 + k)
    for i in range(len(a)):
        a[i] = a[i] * k + f64.sqrt(f64.abs(b[i])) - f64.floor(xs[i] * b[0])
    for i in range(1, len(a)):
        a[i] = f64.fma(xs[i - 1], -k, b[i]) / (a[i] + 2.0) + f64.ceil(b[i])
    for i in range(len(a)):
        mut x = k - b[i]
        if a[i] < b[i] and not (b[i] <= k):
            x = a[i]
        b[i] = x
    rows.push(a)
    rows.push(b)
    for r in range(2):
        for i in range(1, len(rows[r])):
            rows[r][i] = rows[1][i - 1] + rows[0][i]
    for i in range(1, len(xs)):
        rows[0][i] = rows[0][i - 1] * 0.5 + rows[0][i]
    last = rows[1].clone()
    mut out = rows[0].clone()
    out.append(last)
    return out
fn passes(xs: view List[f64], wide: int) -> List[f64]:
    mut line: List[f64] = []
    mut most: List[f64] = []
    for _ in range(wide):
        line.push(0.0)
        most.push(1.0)
    high = len(xs) // wide
    for k in range(high):
        f = xs[k] - 0.5
        for j in range(wide):
            line[j] = line[j] / 1.5 + f * xs[k * wide + j]
    for k in range(1, high):
        for j in range(wide):
            mut x = most[j]
            if x < xs[k * wide + j] - xs[j]:
                x = xs[k * wide + j] - xs[j]
            most[j] = x
    line.append(most)
    return line
impl floats(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut pairs: List[Pair] = []
    mut every: List[f64] = []
    mut sum = 0.0
    mut low = 1.5e300
    mut nans = 0
    for i in range(len(xs)):
        mut x = f64(xs[i])
        if xs[i] > 5000 or xs[i] < -5000:
            x = f64.ofBits(xs[i])
        y = ifSmall(x)
        every.push(x)
        pairs.push(Pair(x, 7, y))
        sum += x * 0.1
        if x < low:
            low = x
        if f64.isNan(x) or x <= 3.0:
            nans += 1
        mut shape = Dot
        if x > 0.0:
            shape = Box(x, 2.5)
        if x > 100.0:
            shape = Line(y)
        out.push(signed(area(shape)))
        out.push(signed(f64.sqrt(x)))
        out.push(signed(f64.floor(y)))
        out.push(signed(f64.ceil(y)))
        out.push(signed(f64.abs(-x)))
        out.push(signed(f64.fma(x, y, sum)))
        out.push(f64.trunc(x))
        out.push(f64.trunc(-y))
        if less(y, x):
            out.push(1)
        if not (y <= x) and not f64.isNan(y - x):
            out.push(2)
        if x == y or x != low:
            out.push(3)
    other = every.clone()
    for i in range(len(pairs)):
        p = pairs[i].clone()
        pairs[i].y = p.x - p.y
        every[i] = pairs[i].y
        out.push(signed(many(p.x, pairs[i].y)))
    mut long = every.clone()
    long.append(every)
    long.append(every)
    mut wide = across(long, 1.25)
    for n in range(1, 12):
        wide.append(passes(long, n))
    mut words: List[u64] = []
    for i in range(len(wide)):
        words.push(f64.bits(wide[i]))
    for i in range(len(words)):
        out.push(signed(f64.ofBits(words[i])))
    if every == other:
        out.push(4)
    out.push(nans)
    out.push(signed(sum))
    out.push(signed(low))
    out.push(signed(-0.0))
    out.push(signed(-31.0 + 0.1328125 - 1.0e-9))
    return out
fn ifSmall(x: f64) -> f64:
    mut y = x / 7.0
    if y < 1.0:
        y = x + 0.3
    return y
`

// odds takes the bits of floats and gives those of what each operation makes of
// them, alone, through a choice, a loop, a field and memory, and in vectors.
const odds = `
fn signed(x: f64) -> int:
    word = f64.bits(x)
    low: int = word % 0x8000000000000000
    return low if word < 0x8000000000000000 else low - 0x7fffffffffffffff - 1
type Kept(x: f64, y: f64)
fn chosen(a: f64, b: f64, c: f64) -> f64:
    mut out = a * b
    if a < c:
        out = b
    elif c < b:
        out = c - a
    return out
impl odds(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut fs: List[f64] = []
    for i in range(len(xs)):
        fs.push(f64.ofBits(xs[i]))
    for i in range(len(fs)):
        x = fs[i]
        out.push(signed(x))
        out.push(signed(-x))
        out.push(signed(f64.abs(x)))
        out.push(signed(f64.sqrt(x)))
        out.push(signed(f64.floor(x)))
        out.push(signed(f64.ceil(x)))
        out.push(signed(-(x + 1.0)))
        out.push(signed(f64.abs(x * 0.5)))
        out.push(f64.trunc(x))
        mut run = x
        for j in range(len(fs)):
            y = fs[j]
            out.push(signed(x + y))
            out.push(signed(x - y))
            out.push(signed(x * y))
            out.push(signed(x / y))
            out.push(signed(f64.fma(x, y, fs[(i + j) % len(fs)])))
            out.push(signed(f64.fma(1.5, x, y)))
            out.push(signed(chosen(x, y, 2.0)))
            out.push(signed(chosen(1.0, x, y)))
            mut kept = Kept(x, x - y)
            if y < x:
                kept.x = y / x
            out.push(signed(kept.x))
            out.push(signed(kept.y))
            out.push((1 if x < y else 0) + (2 if x <= y else 0) + (4 if x == y else 0) + (8 if f64.isNan(x + y) else 0))
            if j % 3 == 1:
                run = run + y
            elif j % 3 == 2:
                run = -run
            out.push(signed(run))
    for shift in range(0 if len(fs) == 0 else len(fs)):
        mut a: List[f64] = []
        for i in range(len(fs)):
            a.push(fs[(i + shift) % len(fs)])
        mut b = a.clone()
        for i in range(len(b)):
            b[i] = a[i] * fs[i] + 1.0
        for i in range(len(b)):
            out.push(signed(b[i]))
        for i in range(len(b)):
            b[i] = a[i]
        for i in range(len(b)):
            b[i] = -(a[i] - fs[i])
        for i in range(len(b)):
            out.push(signed(b[i]))
        for i in range(len(b)):
            b[i] = f64.fma(a[i], fs[i], b[i])
        for i in range(len(b)):
            out.push(signed(b[i]))
        for i in range(len(b)):
            mut z = fs[i]
            if a[i] < fs[i]:
                z = f64.sqrt(a[i])
            b[i] = z
        for i in range(len(b)):
            out.push(signed(b[i]))
        for i in range(len(b)):
            b[i] = f64.abs(f64.floor(a[i] / 3.0))
        for i in range(len(b)):
            out.push(signed(b[i]))
    return out
`

// A NaN that an operation gives has the same bits everywhere, and one that is
// only passed on keeps its own.
func TestBitsOfFloats(t *testing.T) {
	target := tested(t)
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": odds, "spec.sa": "fn odds(xs: List[int]) -> out: List[int]:\n    ensure len(out) >= 0\n"}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	defer func(n int) { interp.Budget = n }(interp.Budget)
	interp.Budget *= 100
	least := math.MinInt64
	var given []int64
	var args []string
	for _, n := range []int{
		0, least, // the two zeros
		0x3FF0000000000000, 0x4004000000000000, -0x3FFC000000000000,
		1, least + 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000, // the smallest
		0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, least + 0x7FF0000000000000, // the largest, and more
		0x7FF8000000000000, least + 0x7FF8000000000000, 0x7FF8000000000123, 0x7FF0000000000001, -1, // none
		0x43DFFFFFFFFFFFFF, 0x43E0000000000000, least + 0x43E0000000000000, // around the largest int
		0x3FDFFFFFFFFFFFFF, 0x3FE0000000000000, 0x4330000000000001,
	} {
		given = append(given, int64(n))
		args = append(args, strconv.Itoa(n))
	}
	want, err := interp.Run(prog, prog.Fn("odds"), []*interp.Value{interp.ListValue(given...)})
	if err != nil {
		t.Fatal(err)
	}
	for _, o := range []native.Options{{CheckMemory: true, Target: target}, bare(target)} {
		code, err := executable(prog, prog.Fn("odds"), o)
		if err != nil {
			t.Fatal(err)
		}
		exe := filepath.Join(t.TempDir(), "odds")
		if err := writeProgram(exe, code); err != nil {
			t.Fatal(err)
		}
		out, err := output(t, exe, args...)
		if err != nil {
			t.Fatal(err)
		}
		got := strings.Fields(out)
		if len(got) != len(want.Parts) {
			t.Fatalf("%d numbers, not %d", len(got), len(want.Parts))
		}
		for i, w := range want.Parts {
			if n, _ := strconv.ParseInt(got[i], 10, 64); got[i] != w.String() {
				m, _ := strconv.ParseInt(w.String(), 10, 64)
				t.Errorf("bare %v: number %d is %x, not %x", o.Trial.Bare, i, uint64(n), uint64(m))
			}
		}
	}
}

// What a proof takes for granted of f64(n) and f64.trunc(x) is what std says of them. The laws
// are computed as they stand there, and a program has to give the same on the processor.
func TestWholeNumbersAndFloats(t *testing.T) {
	t.Parallel()
	target := tested(t)
	r := rand.New(rand.NewSource(471))
	var whole, codes []int64
	near := func(to *[]int64, n int64) {
		for d := int64(-2); d <= 2; d++ {
			*to = append(*to, n+d)
		}
	}
	near(&whole, 0)
	near(&whole, math.MinInt64) // around the smallest and the largest
	for p := 1; p < 63; p++ {
		near(&whole, 1<<p)
		near(&whole, -1<<p)
		if p > 53 { // the ties, below an even number and below an odd one
			unit := int64(1) << (p - 52)
			for _, m := range []int64{0, 1, 2, r.Int63n(1 << 51), 1<<52 - 1} {
				near(&whole, 1<<p+m*unit+unit/2)
				near(&whole, -(1<<p + m*unit + unit/2))
			}
		}
	}
	for range 4000 {
		whole = append(whole, int64(r.Uint64())>>r.Intn(64))
	}
	for _, f := range []float64{0, 0.5, 1, 1.5, 1 << 52, 1 << 53, 1 << 62, 1 << 63, 1 << 64, math.MaxFloat64, math.SmallestNonzeroFloat64, 0x1p-1022, math.Inf(1), math.NaN()} {
		near(&codes, int64(math.Float64bits(f)))
		near(&codes, int64(math.Float64bits(f)|1<<63))
	}
	for e := int64(0); e < 2048; e++ { // each power of two, and one in between
		for _, sign := range []int64{0, math.MinInt64} {
			codes = append(codes, sign|e<<52, sign|e<<52|r.Int63n(1<<52))
		}
	}
	for range 2000 {
		f := math.Ldexp(r.Float64(), r.Intn(70)) // with something behind the point
		codes = append(codes, int64(math.Float64bits(f)), int64(math.Float64bits(-f)), int64(r.Uint64()))
	}

	home, _, err := packageIn("std::builtin::f64")
	if err != nil {
		t.Fatal(err)
	}
	std64, d := frontend.Load(home, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for _, c := range []struct {
		law, code string
		given     []int64
		value     func(int64) *interp.Value
	}{
		{"wholeIsRounded", "signed(f64(x))", whole, interp.IntValue},
		{"wholePartIsLeft", "f64.trunc(f64.ofBits(x))", codes, func(n int64) *interp.Value {
			return &interp.Value{Kind: core.Float, F: math.Float64frombits(uint64(n))}
		}},
	} {
		t.Run(c.law, func(t *testing.T) {
			t.Parallel()
			at := slices.IndexFunc(std64.Specs, func(s *core.Spec) bool { return s.Law && strings.HasSuffix(s.Name, c.law) })
			if at < 0 {
				t.Fatal("std has no such law")
			}
			for _, n := range c.given {
				if why, err := interp.Judge(std64, std64.Specs[at], []*interp.Value{c.value(n)}, nil); why != "" || err != nil {
					t.Errorf("%d: %s %v", n, why, err)
				}
			}
			prog := loaded(t, floats[:strings.Index(floats, "type Pair")]+`impl made(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    for x in xs:
        out.push(`+c.code+`)
    return out
`, "fn made(xs: List[int]) -> out: List[int]:\n    ensure len(out) >= 0\n")
			var exes []string
			for _, o := range []native.Options{{CheckMemory: true, Target: target}, bare(target)} {
				code, err := executable(prog, prog.Fn("made"), o)
				if err != nil {
					t.Fatal(err)
				}
				exes = append(exes, filepath.Join(t.TempDir(), "made"))
				if err := writeProgram(exes[len(exes)-1], code); err != nil {
					t.Fatal(err)
				}
			}
			for given := range slices.Chunk(c.given, 1000) {
				want, err := interp.Run(prog, prog.Fn("made"), []*interp.Value{interp.ListValue(given...)})
				if err != nil {
					t.Fatal(err)
				}
				var args []string
				for _, n := range given {
					args = append(args, strconv.FormatInt(n, 10))
				}
				for _, exe := range exes {
					out, err := output(t, exe, args...)
					if err != nil {
						t.Fatal(err)
					}
					got := strings.Fields(out)
					if len(got) != len(given) || len(want.Parts) != len(given) {
						t.Fatalf("%d numbers, not %d", len(got), len(given))
					}
					for i, n := range given {
						if got[i] != want.Parts[i].String() {
							t.Errorf("%d gives %s, not %s", n, got[i], want.Parts[i])
						}
					}
				}
			}
		})
	}
}

// What an old processor lacks is found before anything else happens. There is none to try
// this with, so the program asks for something that no processor has.
func TestOldProcessor(t *testing.T) {
	t.Parallel()
	if tested(t) != LinuxX86 {
		t.Skip("programs for ARM64 run on all of them")
	}
	exe, prog := filepath.Join(t.TempDir(), "same"), loaded(t, "impl same(n: int) -> int:\n    return n\n", "fn same(n: int) -> int:\n    return n\n")
	code, err := executable(prog, prog.Fn("same"), native.Options{Target: LinuxX86, Demanding: true})
	if err != nil {
		t.Fatal(err)
	}
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, "5")
	if code, _ := exitCode(err); code != ir.ExitProcessor || !strings.HasPrefix(out, "this processor is too old") {
		t.Errorf("got %q, %v", out, err)
	}
}

// What a proof knows of the bits and the order of floats is so, and no more than
// that, also behind a function.
func TestProofsAboutFloats(t *testing.T) {
	t.Parallel()
	const word = "    require 0 <= n < 0x10000000000000000\n"
	for _, c := range []struct {
		claim string
		holds bool
	}{
		{"f64.bits(1.5) == 0x3ff8000000000000", true},
		{"f64.bits(1.5) == 0x3ff0000000000000", false},
		{"f64.bits(f64.ofBits(n)) == n", true},
		{"f64.bits(f64.ofBits(n)) < 0x8000000000000000", false},
		{"worth(f64.ofBits(n)) == n", true},
		{"f64.ofBits(f64.bits(x)) == x", true},
		{"f64.bits(x) != f64.bits(y) or x == y", true},
		{"x == y or x < y or y < x", false}, // the two zeros, or a NaN
		{"f64.isNan(x) or f64.isNan(y) or x <= y or y < x", true},
		{"x <= y or y < x", false},
		{"not f64.isNan(f64.ofBits(0x7ff0000000000000))", true},
		{"f64.isNan(f64.ofBits(0x7ff0000000000001))", true},
		{"f64.isNan(f64.ofBits(0xfff0000000000001))", true},
		{"f64.isNan(f64.ofBits(0xfff0000000000000))", false},
		{"f64.ofBits(0x8000000000000000) <= 0.0 and 0.0 <= f64.ofBits(0x8000000000000000)", true},
		{"f64.ofBits(0x8000000000000001) < 0.0 and 0.0 < f64.ofBits(1)", true},
		{"f64.ofBits(0xbff0000000000000) < f64.ofBits(0xbfe0000000000000)", true},
		{"f64.ofBits(0xbfe0000000000000) < f64.ofBits(0xbff0000000000000)", false},
		{"x + y == y + x", false},
		{"1 == 2", false},
	} {
		r := check(t, map[string]string{
			"spec.sa":  "fn worth(x: f64) -> int:\n    return f64.bits(x)\n\nlaw claimed(x: f64, y: f64, n: int):\n" + word + "    ensure " + c.claim + "\n",
			"proof.sa": "proof claimed(x: f64, y: f64, n: int):\n    pass\n",
		})
		if r.OK != c.holds {
			t.Errorf("%s: proved %v", c.claim, r.OK)
		}
		for _, d := range r.Diagnostics {
			if !strings.Contains(d.Error(), "unproved") {
				t.Errorf("%s: %v", c.claim, d)
			}
		}
	}
}

// The laws of std say of f64(n) and f64.trunc what is exact, also where a function is given a
// literal, and say no more than that.
func TestProofsAboutWholeNumbersAndFloats(t *testing.T) {
	t.Parallel()
	const spec = `fn firstOf(items: List[int], count: f64) -> List[int]:
    require count >= 0.0
    if count > f64(len(items)):
        return items
    return items[:f64.trunc(count)]

law claimed(items: List[int], more: List[int], n: int, far: int):
    require 2 <= len(items) and n < far
    ensure `
	for _, c := range []struct {
		claim, by string
		holds     bool
	}{
		{"firstOf(items + more, 2.0) == firstOf(items, 2.0)", "f64.wholeIsRounded(2)\n    f64.wholePartIsLeft(2.0)\n    f64.orderIsKept(2, len(items))\n    f64.orderIsKept(2, len(items + more))\n    assert (items + more)[:2] == items[:2]", true},
		{"f64(n) <= f64(far)", "f64.orderIsKept(n, far)", true},
		{"f64(n) < f64(far)", "f64.orderIsKept(n, far)", false},
		{"f64(n) < f64(far)", "f64.smallAreApart(n, far)", false}, // not beyond 2^53
		{"f64.trunc(f64(n)) == n", "f64.intComesBack(n)", false},
		{"f64(3) == 3.0 and f64(-3) == -3.0", "f64.wholeIsRounded(3)\n    f64.wholeIsRounded(-3)", true},
		{"f64(3) == 4.0", "f64.wholeIsRounded(3)", false},
		{"f64(9007199254740993) == 9007199254740992.0", "f64.wholeIsRounded(9007199254740993)", true},
		{"f64.trunc(-2.5) == -2 and f64.trunc(1e300) == 9223372036854775807", "f64.wholePartIsLeft(-2.5)\n    f64.wholePartIsLeft(1e300)", true},
		{"f64(n) <= f64(far)", "pass", false},
	} {
		r := check(t, map[string]string{"spec.sa": spec + c.claim + "\n", "a.sa": "proof claimed(items: List[int], more: List[int], n: int, far: int):\n    " + c.by + "\n"})
		if r.OK != c.holds {
			t.Errorf("%s by %s: proved %v: %v", c.claim, c.by, r.OK, r.Diagnostics)
		}
	}
}

// The kernel has names of its own for the types of the language. A goal has those of
// programs.
func TestGoalsAboutFloats(t *testing.T) {
	t.Parallel()
	ds := check(t, map[string]string{"a.sa": `fn floaty[T](x: T) -> int:
    ensure result == 3
    return 3

fn f(x: f64) -> int:
    assert f64.bits(x) == floaty(Some(x))
    return 0
`}).Diagnostics
	if want := "f64.bits(x) == floaty(Some(x))"; len(ds) != 1 || ds[0].Goal != want {
		t.Errorf("got %v, want one with the goal %s", ds, want)
	}
}

// What computes with floats takes each of them from a register, from the stack or from the program,
// and a 0.0 is made in a register of its own. No operand may get in the way of another.
func TestPlacesOfFloats(t *testing.T) {
	t.Parallel()
	of := []string{"0.0", "1.5", "near", "held0", "held1"}
	var steps []string
	for _, x := range of {
		for _, y := range of {
			for _, op := range []string{"+", "-", "*", "/"} {
				steps = append(steps, x+" "+op+" "+y)
			}
			for _, z := range of {
				steps = append(steps, "f64.fma("+x+", "+y+", "+z+")", x+" if "+y+" < "+z+" else 3.5", "3.5 if "+x+" <= "+y+" else "+z)
			}
		}
	}
	var code strings.Builder
	code.WriteString("impl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n")
	const each = 25
	for i := 0; i < len(steps); i += each {
		fmt.Fprintf(&code, "    part%d(xs, mut out)\n", i/each)
	}
	code.WriteString("    return out\n")
	for i := 0; i < len(steps); i += each {
		fmt.Fprintf(&code, "fn part%d(xs: List[int], mut out: List[int]):\n    near = f64(len(xs)) + 0.25\n", i/each)
		// More values than there are registers stay until the end, so some of them go to the stack.
		var held []string
		for n := range 20 {
			held = append(held, fmt.Sprintf("held%d", n))
			fmt.Fprintf(&code, "    held%d = f64(len(xs) + %d) / 4.0\n", n, n)
		}
		for _, step := range steps[i:min(i+each, len(steps))] {
			fmt.Fprintf(&code, "    out.push(f64.bits(%s) >> 20)\n", step)
		}
		fmt.Fprintf(&code, "    out.push(f64.bits(%s) >> 20)\n", strings.Join(append(held, "near"), " + "))
	}
	exe := filepath.Join(t.TempDir(), "f")
	for _, without := range [][]string{nil, ir.Passes} {
		if says, ran := unlike(t, exe, code.String(), []int64{1, 2, 3}, false, native.Options{Target: tested(t), Without: without}); !ran || says != "" {
			t.Errorf("without %v: %.3000s", without, says)
		}
	}
}
