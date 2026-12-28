package toolchain

import (
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const fractions = `use std::math::big

fn show(mut out: bytes, a: big.Fraction):
    ensure true
    out.append(a.text())
    out.push(' ')
    out.append(a.format(0))
    out.push(' ')
    out.append(a.format(7))
    out.push(' ')
    out.append(big.format(a.floor(), 10))
    x = a.toFloat()
    out.push(' ')
    int.appendTo(mut out, f64.bits(x) // 2)
    out.push(' ')
    match big.Fraction.fromFloat(x):
        case Some(b):
            out.append(b.text())
        case None:
            out.push('-')
    out.push('\n')

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    lines = s.split("\n")
    for i in range(len(lines)):
        words = lines[i].split(" ")
        if len(words) != 2:
            return out
        a = big.parseFraction(words[0])
        b = big.parseFraction(words[1])
        match a:
            case Some(x):
                show(mut out, x)
                match b:
                    case Some(y):
                        out.append("before " if x.before(y) else "not before ")
                        mut z = x.clone()
                        z.add(y)
                        show(mut out, z)
                        z = x.clone()
                        z.subtract(y)
                        show(mut out, z)
                        z = x.clone()
                        z.multiply(y)
                        show(mut out, z)
                        if y.top.sign() != 0:
                            z = x.clone()
                            z.divide(y)
                            show(mut out, z)
                    case None:
                        out.append("bad\n")
            case None:
                out.append("bad\n")
    return out
`

func TestFractionsAreThoseOfGo(t *testing.T) {
	t.Parallel()
	inEachWay(t, fractions, bytesToBytes, "f", fractionsAreThoseOfGo)
}

func fractionsAreThoseOfGo(t *testing.T, exe string) {
	r := rand.New(rand.NewSource(13))
	digits := func(most int) string {
		s := ""
		for range 1 + r.Intn(most) {
			s += string(rune('0' + r.Intn(10)))
		}
		return s
	}
	// Go takes a number with a 0 ahead for one to the base 8.
	whole := func() string {
		s := strings.TrimLeft(digits([]int{1, 5, 40}[r.Intn(3)]), "0")
		if s == "" {
			return "0"
		}
		return s
	}
	number := func() string {
		s := []string{"", "-"}[r.Intn(2)] + whole()
		switch r.Intn(4) {
		case 0:
			return s
		case 1:
			return s + "/" + whole()
		case 2:
			return s + "." + digits(20)
		}
		return s + "." + digits(20) + fmt.Sprintf("%c%s%d", "eE"[r.Intn(2)], []string{"", "+", "-"}[r.Intn(3)], r.Intn(340))
	}
	lines := []string{"0 0", "1/2 1/2", "-0 5", "x 1", "1 1/0", "1e /2", ". 1", "1.-5 1", "--1 1", "1e+-5 1", "3/-4 1",
		"1.7976931348623157e308 1e292", "5e-324 2.4703282292062327e-324", "2.2250738585072011e-308 1e-330", "9007199254740993 9007199254740995", "0.5 -0.5", "1e-1000 1e1000"}
	for range 400 {
		lines = append(lines, number()+" "+number())
	}
	var want strings.Builder
	show := func(a *big.Rat) {
		floor := new(big.Int).Div(a.Num(), a.Denom()) // the divisor is above 0
		x, _ := a.Float64()
		back := "-"
		if !math.IsInf(x, 0) {
			back = new(big.Rat).SetFloat64(x).RatString()
		}
		fmt.Fprintf(&want, "%s %s %s %s %d %s\n", a.RatString(), a.FloatString(0), a.FloatString(7), floor, math.Float64bits(x)/2, back)
	}
	for _, line := range lines {
		first, second, _ := strings.Cut(line, " ")
		a, ok := new(big.Rat).SetString(first)
		if !ok {
			want.WriteString("bad\n")
			continue
		}
		show(a)
		b, ok := new(big.Rat).SetString(second)
		if !ok {
			want.WriteString("bad\n")
			continue
		}
		if a.Cmp(b) >= 0 {
			want.WriteString("not ")
		}
		want.WriteString("before ")
		show(new(big.Rat).Add(a, b))
		show(new(big.Rat).Sub(a, b))
		show(new(big.Rat).Mul(a, b))
		if b.Sign() != 0 {
			show(new(big.Rat).Quo(a, b))
		}
	}
	in := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(in, []byte(strings.Join(lines, "\n")), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, in)
	if err != nil {
		t.Fatal(err)
	}
	got, wants := strings.Split(out, "\n"), strings.Split(want.String(), "\n")
	for i := range min(len(got), len(wants)) {
		if got[i] != wants[i] {
			t.Fatalf("line %d:\n%s, not\n%s", i, got[i], wants[i])
		}
	}
	if len(got) != len(wants) {
		t.Fatalf("%d lines, not %d", len(got), len(wants))
	}
}
