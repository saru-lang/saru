package toolchain

import (
	"errors"
	"math"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// floats uses every operation on floats, more of them at once than there are
// registers, in memory, across calls and in recursion.
const floats = `
fn signed(x: float) -> int:
    word = float.bits(x)
    low: int = word % 0x8000000000000000
    return low if word < 0x8000000000000000 else low - 0x7fffffffffffffff - 1
type Pair(x: float, tag: u8, y: float)
type Shape = Dot | Line(length: float) | Box(w: float, h: float)
fn less(a: float, b: float) -> bool:
    return a < b
fn area(s: Shape) -> float:
    match s:
        case Dot:
            return 0.0
        case Line(l):
            return -l
        case Box(w, h):
            return w * h
fn deep(n: int, x: float) -> float:
    decreases n
    if n <= 0:
        return x
    y = deep(n - 1, x * 0.75 + 1.0)
    return y / 3.0 + x
fn many(s: float, t: float) -> float:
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

fn across(xs: List[float], k: float) -> List[float]:
    mut a = xs.clone()
    mut b: List[float] = []
    mut rows: List[List[float]] = []
    for i in range(len(xs)):
        b.push(xs[i] / 3.0 + k)
    for i in range(len(a)):
        a[i] = a[i] * k + float.sqrt(float.abs(b[i])) - float.floor(xs[i] * b[0])
    for i in range(1, len(a)):
        a[i] = float.fma(xs[i - 1], -k, b[i]) / (a[i] + 2.0) + float.ceil(b[i])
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
fn passes(xs: view List[float], wide: int) -> List[float]:
    mut line: List[float] = []
    mut most: List[float] = []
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
    mut every: List[float] = []
    mut sum = 0.0
    mut low = 1.5e300
    mut nans = 0
    for i in range(len(xs)):
        mut x = float(xs[i])
        if xs[i] > 5000 or xs[i] < -5000:
            x = float.ofBits(xs[i])
        y = ifSmall(x)
        every.push(x)
        pairs.push(Pair(x, 7, y))
        sum += x * 0.1
        if x < low:
            low = x
        if float.isNan(x) or x <= 3.0:
            nans += 1
        mut shape = Dot
        if x > 0.0:
            shape = Box(x, 2.5)
        if x > 100.0:
            shape = Line(y)
        out.push(signed(area(shape)))
        out.push(signed(float.sqrt(x)))
        out.push(signed(float.floor(y)))
        out.push(signed(float.ceil(y)))
        out.push(signed(float.abs(-x)))
        out.push(signed(float.fma(x, y, sum)))
        out.push(float.trunc(x))
        out.push(float.trunc(-y))
        if less(y, x):
            out.push(1)
        if not (y <= x) and not float.isNan(y - x):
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
        words.push(float.bits(wide[i]))
    for i in range(len(words)):
        out.push(signed(float.ofBits(words[i])))
    if every == other:
        out.push(4)
    out.push(nans)
    out.push(signed(sum))
    out.push(signed(low))
    out.push(signed(-0.0))
    out.push(signed(-31.0 + 0.1328125 - 1.0e-9))
    return out
fn ifSmall(x: float) -> float:
    mut y = x / 7.0
    if y < 1.0:
        y = x + 0.3
    return y
`

// odds takes the bits of floats and gives those of what each operation makes of
// them, alone, through a choice, a loop, a field and memory, and in vectors.
const odds = `
fn signed(x: float) -> int:
    word = float.bits(x)
    low: int = word % 0x8000000000000000
    return low if word < 0x8000000000000000 else low - 0x7fffffffffffffff - 1
type Kept(x: float, y: float)
fn chosen(a: float, b: float, c: float) -> float:
    mut out = a * b
    if a < c:
        out = b
    elif c < b:
        out = c - a
    return out
impl odds(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut fs: List[float] = []
    for i in range(len(xs)):
        fs.push(float.ofBits(xs[i]))
    for i in range(len(fs)):
        x = fs[i]
        out.push(signed(x))
        out.push(signed(-x))
        out.push(signed(float.abs(x)))
        out.push(signed(float.sqrt(x)))
        out.push(signed(float.floor(x)))
        out.push(signed(float.ceil(x)))
        out.push(signed(-(x + 1.0)))
        out.push(signed(float.abs(x * 0.5)))
        out.push(float.trunc(x))
        mut run = x
        for j in range(len(fs)):
            y = fs[j]
            out.push(signed(x + y))
            out.push(signed(x - y))
            out.push(signed(x * y))
            out.push(signed(x / y))
            out.push(signed(float.fma(x, y, fs[(i + j) % len(fs)])))
            out.push(signed(float.fma(1.5, x, y)))
            out.push(signed(chosen(x, y, 2.0)))
            out.push(signed(chosen(1.0, x, y)))
            mut kept = Kept(x, x - y)
            if y < x:
                kept.x = y / x
            out.push(signed(kept.x))
            out.push(signed(kept.y))
            out.push((1 if x < y else 0) + (2 if x <= y else 0) + (4 if x == y else 0) + (8 if float.isNan(x + y) else 0))
            if j % 3 == 1:
                run = run + y
            elif j % 3 == 2:
                run = -run
            out.push(signed(run))
    for shift in range(0 if len(fs) == 0 else len(fs)):
        mut a: List[float] = []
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
            b[i] = float.fma(a[i], fs[i], b[i])
        for i in range(len(b)):
            out.push(signed(b[i]))
        for i in range(len(b)):
            mut z = fs[i]
            if a[i] < fs[i]:
                z = float.sqrt(a[i])
            b[i] = z
        for i in range(len(b)):
            out.push(signed(b[i]))
        for i in range(len(b)):
            b[i] = float.abs(float.floor(a[i] / 3.0))
        for i in range(len(b)):
            out.push(signed(b[i]))
    return out
`

// A NaN that an operation gives has the same bits everywhere, and one that is
// only passed on keeps its own.
func TestBitsOfFloats(t *testing.T) {
	target := tested(t)
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": odds, "spec.sa": "fn odds(xs: List[int]) -> out: List[int]:\n    ensure len(out) >= 0\n"}}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("odds"), native.Options{CheckMemory: true, Target: target})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "odds")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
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
			t.Errorf("number %d is %x, not %x", i, uint64(n), uint64(m))
		}
	}
}

// What an old processor lacks is found before anything else happens. An
// emulator takes the name of one from its environment.
func TestOldProcessor(t *testing.T) {
	if tested(t) != LinuxX86 {
		t.Skip("programs for ARM64 run on all of them")
	}
	exe := filepath.Join(t.TempDir(), "same")
	code := compiled(t, "impl same(n: int) -> int:\n    return n\n", "fn same(n: int) -> int:\n    return n\n", "same", LinuxX86)
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	t.Setenv("QEMU_CPU", "Nehalem")
	out, err := output(t, exe, "5")
	if err == nil && out == "5\n" {
		t.Skip("this processor is not emulated")
	}
	var exit *exec.ExitError
	if !errors.As(err, &exit) || exit.ExitCode() != ir.ExitProcessor || !strings.HasPrefix(out, "this processor is too old") {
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
		{"float.bits(1.5) == 0x3ff8000000000000", true},
		{"float.bits(1.5) == 0x3ff0000000000000", false},
		{"float.bits(float.ofBits(n)) == n", true},
		{"float.bits(float.ofBits(n)) < 0x8000000000000000", false},
		{"worth(float.ofBits(n)) == n", true},
		{"float.ofBits(float.bits(x)) == x", true},
		{"float.bits(x) != float.bits(y) or x == y", true},
		{"x == y or x < y or y < x", false}, // the two zeros, or a NaN
		{"float.isNan(x) or float.isNan(y) or x <= y or y < x", true},
		{"x <= y or y < x", false},
		{"not float.isNan(float.ofBits(0x7ff0000000000000))", true},
		{"float.isNan(float.ofBits(0x7ff0000000000001))", true},
		{"float.isNan(float.ofBits(0xfff0000000000001))", true},
		{"float.isNan(float.ofBits(0xfff0000000000000))", false},
		{"float.ofBits(0x8000000000000000) <= 0.0 and 0.0 <= float.ofBits(0x8000000000000000)", true},
		{"float.ofBits(0x8000000000000001) < 0.0 and 0.0 < float.ofBits(1)", true},
		{"float.ofBits(0xbff0000000000000) < float.ofBits(0xbfe0000000000000)", true},
		{"float.ofBits(0xbfe0000000000000) < float.ofBits(0xbff0000000000000)", false},
		{"x + y == y + x", false},
		{"1 == 2", false},
	} {
		r := check(t, map[string]string{
			"spec.sa":  "fn worth(x: float) -> int:\n    return float.bits(x)\n\nlaw claimed(x: float, y: float, n: int):\n" + word + "    ensure " + c.claim + "\n",
			"proof.sa": "proof claimed(x: float, y: float, n: int):\n    pass\n",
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
