package frontend

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/std"
)

// A name of a program and one of the language that is written alike are never taken for each
// other, wherever an interface can stand.
//
// [spec: operators/names-of-a-program-win]
func TestNamesOfTheLanguage(t *testing.T) {
	t.Parallel()
	const (
		money = "type Money(cents: int) implements Plus, Ordered:\n    fn plus(self, b: Money) -> Money:\n        return Money(self.cents + b.cents)\n\n    fn before(self, b: Money) -> bool:\n        return self.cents < b.cents\n\n"
		order = "impl Money:\n    proof oneWay(self, b: Money):\n        pass\n\n    proof leadsOn(self, b: Money, c: Money):\n        pass\n\n    proof decides(self, b: Money):\n        pass\n\n"
		own   = "interface Ordered:\n    fn before(self, b: Self) -> bool\n\ntype Any(n: int) implements Ordered:\n    fn before(self, b: Any) -> bool:\n        return true\n\n"
	)
	for name, c := range map[string]struct{ spec, code, says string }{
		"without a use line":                       {money + "fn f(a: Money, b: Money) -> bool:\n    return a + b < b\n\nfn g[T: Ordered](xs: List[T]) -> List[T]:\n    return xs.sort()\n", order, ""},
		"min and max":                              {money + "fn f(a: Money, b: Money) -> Money:\n    return max(min(a, b), b)\n", order, ""},
		"a case of a type":                         {"type Token = Plus | Minus\n\nfn sign(t: Token) -> Token:\n    return Minus if t is Plus else Plus\n\n" + money, order, ""},
		"a type":                                   {"type Plus(n: int)\n\nfn f(p: Plus) -> int:\n    return p.n\n", "", ""},
		"a type where an interface stands":         {"type Plus(n: int)\n\ntype A(n: int) implements Plus\n", "", "Plus is a type of this module and no interface"},
		"an interface of its own":                  {own + "fn f[T: Ordered](a: T, b: T) -> bool:\n    return a.before(b)\n\nfn g(a: Any) -> bool:\n    return f(a, a)\n", "", ""},
		"which has no order":                       {own + "fn g(a: Any) -> bool:\n    return a < a\n", "", "Any has no order for <"},
		"the own one, asked for that of all":       {own + "fn g(xs: List[Any]) -> List[Any]:\n    return xs.sort()\n", "", "Any does not implement Ordered"},
		"any type of it, asked for that of all":    {own + "fn g[T: Ordered](xs: List[T]) -> List[T]:\n    return xs.sort()\n", "", "does not implement Ordered"},
		"that of all, asked for the own one":       {own + "fn f[T: Ordered](a: T, b: T) -> bool:\n    return a.before(b)\n\nfn g(n: int) -> bool:\n    return f(n, n)\n", "", "int does not implement Ordered"},
		"any type of that of all, for the own one": {own + "fn f[T: Ordered](a: T, b: T) -> bool:\n    return a.before(b)\n\nfn g[T: operators.Ordered](a: T) -> bool:\n    return f(a, a)\n", "", "does not implement Ordered"},
		"a law of the other":                       {own + "law f(a: Any):\n    ensure true\n", "proof f(a: Any):\n    a.oneWay(a)\n", "oneWay"},
		"the type of a value":                      {"interface Plus:\n    fn weight(self) -> int\n\ntype A(n: int) implements Plus:\n    fn weight(self) -> int:\n        return self.n\n\nfn f(p: Plus) -> int:\n    return p.weight()\n", "", ""},
		"that of all as the type of a value":       {"fn f(p: Ordered) -> int:\n    return 1\n", "", "write a type parameter, as in [T: Ordered]"},
		"a function of its own":                    {"fn min(a: int) -> int:\n    return a\n\nfn f(n: int) -> int:\n    return min(n)\n", "", ""},
		"a function of its own, called as another": {"fn min(a: int) -> int:\n    return a\n\nfn f(n: int) -> int:\n    return min(n, 1)\n", "", "expected 1 arguments"},
		"one that the promises cannot see":         {"fn f(n: int) -> int:\n    return min(n, 1)\n", "fn min(a: int, b: int) -> int:\n    return a\n", "a promise cannot use min"},
		"a parameter":                              {"fn f(min: fn(int) -> int) -> int:\n    return min(1)\n", "", ""},
		"the old name":                             {"use std::cmp\n\ntype A(n: int) implements cmp.Ordered\n", "", "cmp.Ordered is Ordered now, which needs no use line"},
		"the old name of another":                  {"use std::ops\n\nfn f[T: ops.Over](a: T) -> int:\n    return 1\n", "", "ops.Over is Divide now, which needs no use line"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			spec := c.spec
			if strings.Contains(spec, "operators.Ordered") {
				spec = "use std::builtin::operators\n\n" + spec
			}
			files := map[string]string{"spec.sa": spec}
			if c.code != "" {
				files["a.sa"] = c.code
			}
			_, d := Load(&Package{Shown: true, Files: files}, std.Module)
			if c.says == "" && d != nil || c.says != "" && (d == nil || !strings.Contains(d.Message, c.says)) {
				t.Errorf("got %v, not %q", d, c.says)
			}
		})
	}
}
