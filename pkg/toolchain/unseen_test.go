package toolchain

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const totalSpec = `type Total(seen: List[int]):
    fn sum(self) -> int:
        return add(self.seen)

    fn push(mut self, x: int):
        require 0 <= x <= 255 and len(self.seen) < 1000
        ensure self.seen == old(self).seen + [x]

fn add(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return add(xs[:len(xs) - 1]) + xs[len(xs) - 1]

fn new() -> Total:
    ensure result.seen == []

fn run(n: int) -> int:
    require 0 <= n < 1000
    ensure 0 <= result
`

const totalCode = `struct Total:
    now: int
    proof seen: List[int]
    many: int

    self = Total(self.seen)
    invariant self.now == add(self.seen)
    invariant self.many == len(self.seen)
    invariant 0 <= self.now <= 255 * self.many
    invariant self.many <= 1000

    impl sum(self) -> int:
        return self.now

    impl push(mut self, x: int):
        self.now += x
        self.many += 1
        proof:
            self.seen = self.seen + [x]
            assert self.seen[:len(self.seen) - 1] == old(self).seen

    fn start() -> Total:
        ensure result == Total([])
        return Total(0, [], 0)

impl new() -> Total:
    return Total.start()

fn alike[T](a: T, b: T) -> bool:
    ensure result == (a == b)
    return a == b

impl run(n: int) -> int:
    mut t = new()
    for i in range(n):
        invariant len(t.seen) == i
        t.push(7)
    u = t.clone()
    t.push(1)
    return u.sum() * 10000 + t.sum()
`

func TestFieldsOfProofs(t *testing.T) {
	check := func(t *testing.T, code string) string {
		dir := t.TempDir()
		for name, text := range map[string]string{"spec.sa": totalSpec, "total.sa": code} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		r, err := Check(dir)
		if err != nil {
			return err.Error()
		}
		var out []string
		for _, d := range r.Diagnostics {
			out = append(out, d.Message)
		}
		return strings.Join(out, "\n")
	}
	if out := check(t, totalCode); out != "" {
		t.Error(out)
	}
	for name, c := range map[string]struct{ old, new, want string }{
		"code reads it":        {"return self.now\n", "return len(self.seen)\n", "seen exists only in proofs"},
		"code changes it":      {"self.many += 1\n", "self.many += 1\n        self.seen = []\n", "seen exists only in proofs"},
		"a proof changes code": {"self.seen = self.seen + [x]\n", "self.now = 3\n", "so a proof cannot change it"},
		"a wrong value":        {"self.seen + [x]\n", "self.seen + [x + 1]\n", "cannot prove"},
		"it is forgotten":      {"self.seen = self.seen + [x]\n", "pass\n", "cannot prove"},
		"another module's":     {"    u = t.clone()\n", "    proof:\n        t.seen = []\n    u = t.clone()\n", "private"},
		"code compares":        {"return u.sum()", "return 1 if u == t else u.sum()", "cannot be compared"},
		"generic code does":    {"return u.sum()", "return 1 if alike(u, t) else u.sum()", "cannot be compared"},
		"a wrong start":        {"Total(0, [], 0)", "Total(0, [1], 0)", "cannot prove"},
	} {
		t.Run(name, func(t *testing.T) {
			code := strings.Replace(totalCode, c.old, c.new, 1)
			if code == totalCode {
				t.Fatal("nothing changed")
			}
			if out := check(t, code); !strings.Contains(out, c.want) {
				t.Errorf("%q, not %q", out, c.want)
			}
		})
	}
	t.Run("they cost nothing", func(t *testing.T) {
		exe := program(t, totalCode, totalSpec, "run")
		if out, err := output(t, exe, "10"); out != "700071\n" || err != nil {
			t.Errorf("%q, %v", out, err)
		}
		bare := strings.NewReplacer("    proof seen: List[int]\n", "", "[], ", "",
			"    self = Total(self.seen)\n", "", "            self.seen = self.seen + [x]\n", "            pass\n",
			"            assert self.seen[:len(self.seen) - 1] == old(self).seen\n", "", "        ensure result == Total([])\n", "",
			"    invariant self.now == add(self.seen)\n", "", "    invariant self.many == len(self.seen)\n", "",
			"        invariant len(t.seen) == i\n", "").Replace(totalCode)
		spec := strings.NewReplacer("Total(seen: List[int])", "Total(now: int, many: int)", "return add(self.seen)", "return self.now",
			" and len(self.seen) < 1000", "", "self.seen == old(self).seen + [x]", "self.many == old(self).many + 1",
			"result.seen == []", "result.many == 0").Replace(totalSpec)
		with, err := os.ReadFile(exe)
		if err != nil {
			t.Fatal(err)
		}
		without, err := os.ReadFile(program(t, bare, spec, "run"))
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(with, without) {
			t.Errorf("%d bytes with the field, %d without", len(with), len(without))
		}
	})
}

// Promises speak of any value of a type, and its struct may stand for only a
// few of them.
func TestLawsHoldForAllThatIsPromised(t *testing.T) {
	spec := `interface Sized:
    proof count(self) -> int

    law some(self):
        ensure self.count() > 0

fn sizeOf[T: Sized](x: T) -> n: int:
    ensure n == x.count()
    return x.count()

law anySome[T: Sized](x: T):
    ensure sizeOf(x) > 0

type Crowd(n: int) implements Sized:
    fn count(self) -> int:
        return self.n

fn run(x: int) -> int:
    ensure result == sizeOf(Crowd(1))
`
	code := `struct Crowd:
    n: int
    self = Crowd(self.n)
    invariant self.n > 0

    fn one() -> Crowd:
        ensure result == Crowd(1)
        return Crowd(1)

    proof some(self):
        pass

proof anySome[T: Sized](x: T):
    x.some()

fn known[T: Sized](x: T) -> int:
    ensure result == 1
    proof:
        anySome(x)
        assert sizeOf(x) > 0
    return 1

impl run(x: int) -> int:
    return known(Crowd.one())
`
	check := func(spec string) string {
		dir := t.TempDir()
		for name, text := range map[string]string{"spec.sa": spec, "a.sa": code} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		r, err := Check(dir)
		if err != nil {
			return err.Error()
		}
		var out []string
		for _, d := range r.Diagnostics {
			out = append(out, d.Message+" "+d.Goal)
		}
		return strings.Join(out, "\n")
	}
	if out := check(spec); !strings.Contains(out, "cannot prove") || !strings.Contains(out, "count(self)") {
		t.Errorf("a law that only the values of the struct keep: %q", out)
	}
	if out := check(strings.Replace(spec, "return self.n\n", "return self.n if self.n > 0 else 1\n", 1)); out != "" {
		t.Errorf("a law that all values keep: %q", out)
	}
	if out := check(strings.Replace(spec, " implements Sized:", ":", 1)); !strings.Contains(out, "does not implement Sized") {
		t.Errorf("a type that does not say that it keeps the law: %q", out)
	}
}
