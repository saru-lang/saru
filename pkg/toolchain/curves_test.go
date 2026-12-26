package toolchain

import (
	"fmt"
	"math"
	"math/cmplx"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

const curves = `use std::math
use std::math::cmplx
use std::strconv
use std::strings

fn number(s: bytes) -> f64:
    match strconv.parseFloat(s):
        case Ok(x):
            return x
        case Err(_):
            return 0.0

fn put(mut out: bytes, x: f64):
    out.append(strconv.formatFloat(x))
    out.push(' ')

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    lines = strings.split(s, '\n')
    for i in range(len(lines)):
        w = strings.fields(lines[i])
        if len(w) >= 3:
            n = strconv.parseInt(w[0], 10)
            x = number(w[1])
            y = number(w[2])
            if n is Ok and -100 <= n.value <= 100:
                put(mut out, math.besselJ(n.value, x))
                put(mut out, math.besselY(n.value, x))
            put(mut out, math.erfInverse(y))
            a = cmplx.Complex(x, y)
            put(mut out, cmplx.distance(a))
            put(mut out, cmplx.phase(a))
            p = cmplx.polar(x, y)
            put(mut out, p.re)
            put(mut out, p.im)
            out.push('\n')
    return out
`

// These are near to what Go gives. The Bessel functions cross 0 where only their
// first digits are right, so there the distance itself has to be small.
func TestCurvesAreThoseOfGo(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewSource(1))
	type point struct {
		n    int
		x, y float64
	}
	var points []point
	for _, x := range []float64{0, 1, 2, 5, 8, 1e-10, 1e10, math.Inf(1), -1} {
		for _, y := range []float64{0, 0.5, -0.5, 0.85, 0.999999, 1, -1, 2, 1e-20} {
			points = append(points, point{0, x, y}, point{1, x, y}, point{-1, x, y}, point{7, x, y}, point{-8, x, y})
		}
	}
	for range 3000 {
		points = append(points, point{r.Intn(41) - 20, r.ExpFloat64() * 20, 2*r.Float64() - 1})
	}
	var in strings.Builder
	for _, p := range points {
		fmt.Fprintln(&in, p.n, strings.TrimPrefix(strconv.FormatFloat(p.x, 'g', -1, 64), "+"), p.y)
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, []byte(in.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, program(t, curves, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(out, "\n")
	if len(lines) != len(points)+1 {
		t.Fatalf("%d lines, not %d", len(lines), len(points)+1)
	}
	names := []string{"besselJ", "besselY", "erfInverse", "distance", "phase", "polar.re", "polar.im"}
	for i, p := range points {
		// Go loses the sign of J of order -1 close to 0.
		n, sign := p.n, 1.0
		if n < 0 {
			if n = -n; n%2 == 1 {
				sign = -1
			}
		}
		a, turned := complex(p.x, p.y), cmplx.Rect(p.x, p.y)
		want := []float64{sign * math.Jn(n, p.x), sign * math.Yn(n, p.x), math.Erfinv(p.y), cmplx.Abs(a), cmplx.Phase(a), real(turned), imag(turned)}
		got := strings.Fields(lines[i])
		if len(got) != len(want) {
			t.Fatalf("%v gives %q", p, lines[i])
		}
		for k, w := range want {
			g, err := strconv.ParseFloat(got[k], 64)
			if err != nil {
				t.Fatal(err)
			}
			near := 1e-15 * math.Abs(w)
			if k < 2 {
				near = 1e-12 * max(math.Abs(w), 1/math.Sqrt(max(p.x, 1)))
			}
			if g != w && !(math.IsNaN(g) && math.IsNaN(w)) && !(math.Abs(g-w) <= near) {
				t.Errorf("%s of %v is %v, not %v", names[k], p, g, w)
			}
		}
	}
}
