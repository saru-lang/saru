package toolchain

import (
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const bigCode = `use std.math.big
use std.strings

fn say(mut out: Bytes, n: big.Int):
    ensure true
    written = big.text(n, 10)
    out.append(written)
    out.push(' ')

fn sums(mut out: Bytes, a: big.Int, b: big.Int):
    ensure true
    mut sum = a.clone()
    sum.add(b)
    say(mut out, sum)
    mut less = a.clone()
    less.sub(b)
    say(mut out, less)
    less.shiftLeft(77)
    say(mut out, less)
    less.shiftRight(140)
    say(mut out, less)
    hex = big.text(a, 16)
    out.append(hex)
    out.push(' ')
    if b.sign() != 0:
        d = big.divide(a, b)
        say(mut out, d.quotient)
        say(mut out, d.rest)
    c = big.gcd(a, b)
    say(mut out, c)

# What needs a number to divide by, which m is.
fn modulo(mut out: Bytes, a: big.Int, b: big.Int, m: big.Int):
    ensure true
    if m.sign() <= 0 or b.sign() < 0:
        return
    p = big.powerModulo(a, b, m)
    say(mut out, p)
    one = big.Int.of(1)
    if one.before(m):
        found = big.inverse(a, m)
        match found:
            case Some(x):
                say(mut out, x)
            case None:
                out.append("none ")
    if a.sign() >= 0:
        r = big.root(a)
        say(mut out, r)
    if big.isProbablyPrime(m, 20):
        out.append("prime ")

impl f(s: Bytes) -> Bytes:
    if len(s) >= 0x10000000:
        return []
    mut out: Bytes = []
    lines = strings.split(s, '\n')
    for i in range(len(lines)):
        words = strings.split(lines[i], ' ')
        if len(words) == 3:
            x = big.parse(words[0], 10)
            y = big.parse(words[1], 10)
            z = big.parse(words[2], 10)
            match x:
                case Some(a):
                    match y:
                        case Some(b):
                            match z:
                                case Some(m):
                                    p = big.product(a, b)
                                    say(mut out, p)
                                    sums(mut out, a, b)
                                    modulo(mut out, a, b, m)
                                case None:
                                    out.append("bad")
                        case None:
                            out.append("bad")
                case None:
                    out.append("bad")
        out.push('\n')
    return out
`

func TestBigNumbers(t *testing.T) {
	t.Parallel()
	exe := program(t, bigCode, "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f")
	r := rand.New(rand.NewSource(5))
	number := func(words int) *big.Int {
		n := new(big.Int)
		for range r.Intn(words + 1) {
			w := []uint64{0, 1, 1<<64 - 1, 1 << 63, r.Uint64(), r.Uint64(), r.Uint64()}[r.Intn(7)]
			n.Add(n.Lsh(n, 64), new(big.Int).SetUint64(w))
		}
		if r.Intn(8) == 0 {
			n.SetInt64(int64(r.Intn(100)))
		}
		return n
	}
	say := func(out *strings.Builder, ns ...*big.Int) {
		for _, n := range ns {
			fmt.Fprint(out, n, " ")
		}
	}
	var in, want strings.Builder
	for i := range 400 {
		words := []int{1, 3, 8, 40}[i%4]
		a, b, m := number(words), number(words), number(min(words, 8))
		if r.Intn(3) == 0 {
			a.Neg(a)
		}
		if r.Intn(3) == 0 {
			b.Neg(b)
		}
		if i%10 == 0 {
			m.SetString([]string{"170141183460469231731687303715884105727", "561", "2", "18446744073709551557"}[r.Intn(4)], 10)
		}
		fmt.Fprintln(&in, a, b, m)
		say(&want, new(big.Int).Mul(a, b), new(big.Int).Add(a, b))
		d := new(big.Int).Sub(a, b)
		say(&want, d)
		d.Lsh(d, 77)
		say(&want, d, new(big.Int).Rsh(d, 140))
		want.WriteString(a.Text(16) + " ")
		if b.Sign() != 0 {
			q, rest := new(big.Int).QuoRem(a, b, new(big.Int))
			if rest.Sign() != 0 && rest.Sign() != b.Sign() {
				q.Sub(q, big.NewInt(1))
				rest.Add(rest, b)
			}
			say(&want, q, rest)
		}
		say(&want, new(big.Int).GCD(nil, nil, new(big.Int).Abs(a), new(big.Int).Abs(b)))
		if m.Sign() > 0 && b.Sign() >= 0 {
			say(&want, new(big.Int).Exp(a, b, m))
			if m.Cmp(big.NewInt(1)) > 0 {
				if x := new(big.Int).ModInverse(a, m); x != nil {
					say(&want, x)
				} else {
					want.WriteString("none ")
				}
			}
			if a.Sign() >= 0 {
				say(&want, new(big.Int).Sqrt(a))
			}
			if m.ProbablyPrime(20) {
				want.WriteString("prime ")
			}
		}
		want.WriteString("\n")
	}
	path := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(path, []byte(in.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, path)
	if err != nil {
		t.Fatal(err)
	}
	got, asked := strings.Split(out, "\n"), strings.Split(in.String(), "\n")
	for i, w := range strings.Split(want.String(), "\n") {
		if i >= len(got) || got[i] != w {
			t.Fatalf("%s\ngives %q\nnot   %q", asked[i], got[min(i, len(got)-1)], w)
		}
	}
}

// A goal about numbers that loops made is given up in a short time: putting
// products in place of factors again and again once made sums without end.
func TestProductsOfLoopsStaySmall(t *testing.T) {
	code := `use std.math.big

impl run(n: int) -> int:
    mut a = big.Int.of(1)
    for _ in range(n):
        a.scale(1000003, 7)
    mut b = big.Int.of(1)
    for _ in range(n // 2 + 1):
        b.scale(999983, 5)
    p = big.product(a, b)
    d = big.divide(p, b)
    return d.rest.sign()
`
	start := time.Now()
	r := check(t, map[string]string{"spec.sa": "fn run(n: int) -> int:\n    ensure true\n", "a.sa": code})
	if took := time.Since(start); took > 10*time.Second {
		t.Errorf("took %v", took)
	}
	for _, d := range r.Diagnostics {
		if d.Code != "unproved" {
			t.Error(d)
		}
	}
}
