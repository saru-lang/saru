package toolchain

import (
	_ "embed"
	"math"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// Each line has a function, the parts of two numbers, and those of the exact
// result.
//
//go:embed testdata/cmplx.txt
var exactComplex string

// The results are near to the exact ones, measured in units in the last place
// of the larger part.
func TestComplexNumbers(t *testing.T) {
	t.Parallel()
	var code strings.Builder
	code.WriteString(`use std.math.cmplx
use std.strconv
use std.strings

fn number(s: Bytes) -> float:
    match strconv.parseFloat(s):
        case Ok(x):
            return x
        case Err(_):
            return 0.0

fn call(name: Bytes, a: cmplx.Complex, b: cmplx.Complex) -> cmplx.Complex:
    ensure true
`)
	for _, n := range []string{"sqrt", "exp", "log", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh"} {
		code.WriteString("    if name == \"" + n + "\":\n        return cmplx." + n + "(a)\n")
	}
	code.WriteString(`    if name == "mul":
        return cmplx.mul(a, b)
    if name == "div":
        return cmplx.div(a, b)
    return cmplx.pow(a, b)

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
    lines = strings.split(s, '\n')
    for i in range(len(lines)):
        w = strings.fields(lines[i])
        if len(w) >= 5:
            r = call(w[0], cmplx.Complex(number(w[1]), number(w[2])), cmplx.Complex(number(w[3]), number(w[4])))
            out.append(strconv.formatFloat(r.re))
            out.push(' ')
            out.append(strconv.formatFloat(r.im))
            out.push('\n')
    return out
`)
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, []byte(exactComplex), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, program(t, code.String(), "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f"), file)
	if err != nil {
		t.Fatal(err)
	}
	lines, got := strings.Split(strings.TrimSpace(exactComplex), "\n"), strings.Split(out, "\n")
	for i, line := range lines {
		w, g := strings.Fields(line), strings.Fields(got[i])
		var part [2]float64
		var want [2]float64
		for k := range 2 {
			part[k], _ = strconv.ParseFloat(g[k], 64)
			want[k], _ = strconv.ParseFloat(w[5+k], 64)
		}
		size := max(math.Abs(want[0]), math.Abs(want[1]))
		unit := math.Nextafter(size, math.Inf(1)) - size
		off := max(math.Abs(part[0]-want[0]), math.Abs(part[1]-want[1])) / unit
		if !(off <= 3 || w[0] == "pow" && off <= 20) {
			t.Errorf("%s: got %v, %.1f units away", line, part, off)
		}
	}
}
