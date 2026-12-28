package toolchain

import (
	"fmt"
	"strings"
	"testing"
	"time"
)

const (
	eachOf = `
fn each(xs: List[int], n: int, f: fn(int) -> List[int]) -> List[int]:
    decreases n
    if n <= 0 or n > len(xs):
        return []
    return each(xs, n - 1, f) + f(xs[n - 1])
`
	applied = `fn apply(n: int, f: fn(int) -> int) -> int:
    return f(n)
`
	treeOf = `type Tree = Leaf(value: int) | Triple(a: Tree, b: Tree, c: Tree)

fn values(tree: Tree) -> List[int]:
    decreases size(tree)
    match tree:
        case Leaf(value): return [value]
        case Triple(a, b, c):
            return %s
`
)

// nestedCalls gives a function that calls itself inside of so many nameless ones.
func nestedCalls(depth int, form string) string {
	parts, fields := make([]string, depth), make([]string, depth)
	inner := "[1]"
	for i := depth - 1; i >= 0; i-- {
		parts[i], fields[i] = fmt.Sprintf("p%d", i), fmt.Sprintf("p%d: Tree", i)
		inner = strings.NewReplacer("PART", parts[i], "X", fmt.Sprintf("x%d", i), "INNER", inner).Replace(form)
	}
	return "type Tree = Leaf(value: int) | Many(" + strings.Join(fields, ", ") + ")\n\nfn values(tree: Tree) -> List[int]:\n    decreases size(tree)\n" +
		"    match tree:\n        case Leaf(value): return [value]\n        case Many(" + strings.Join(parts, ", ") + "):\n            return " + inner + "\n" + eachOf
}

// A function that calls itself inside nameless ones is found to end however deep they
// are, and the work grows with the program alone.
func TestCallsInsideNamelessFunctions(t *testing.T) {
	t.Parallel()
	for _, form := range []string{"each(values(PART), 3, fn(X) = INNER + [X])", "each(values(PART), 3, fn(X) = [X] + INNER)"} {
		proved := map[int]int{}
		for _, depth := range []int{1, 2, 3, 10, 30} {
			start := time.Now()
			r := check(t, map[string]string{"spec.sa": nestedCalls(depth, form)})
			for _, d := range r.Diagnostics {
				t.Errorf("%d deep: %s", depth, d)
			}
			if proved[depth] = r.Proved; depth > 3 && proved[depth]-proved[3] != (depth-3)*(proved[3]-proved[2]) {
				t.Errorf("%d deep takes %d proofs, where 2 take %d and 3 take %d", depth, r.Proved, proved[2], proved[3])
			}
			if took := time.Since(start); took > time.Minute { // twice the work with each would take days
				t.Errorf("%d deep took %s", depth, took)
			}
		}
	}
	for name, code := range map[string]string{
		"of a smaller number":    applied + "fn ok(n: int) -> int:\n    decreases n\n    return apply(n, fn(x) = ok(n - 1) % 9) if n > 0 else 0",
		"known to be smaller":    applied + "fn ok(n: int) -> int:\n    decreases n\n    return apply(n, fn(x) = ok(x) % 9 if 0 <= x < n else 0)",
		"through one it is held": applied + "fn twice(n: int, f: fn(int) -> int) -> int:\n    return apply(n, fn(x) = apply(x, fn(y) = f(y) % 9))\nfn ok(n: int) -> int:\n    decreases n\n    return twice(n, fn(x) = ok(n - 1)) if n > 0 else 0",
		"of each other":          applied + "fn one(n: int) -> int:\n    decreases n, 1\n    return apply(n, fn(x) = two(n) % 9)\nfn two(n: int) -> int:\n    decreases n, 0\n    return apply(n, fn(x) = one(n - 1) % 9) if n > 0 else 0",
		"in a sum":               "type Rose(kids: List[Rose])\n" + applied + "fn ok(r: Rose) -> int:\n    decreases size(r)\n    return sum(apply(1, fn(x) = ok(k) + x) for k in r.kids)",
		"for the number itself":  "fn over(n: int, f: fn(int) -> int) -> int:\n    decreases n\n    return (over(n - 1, f) % 9 + f(n) % 9) % 9 if n > 0 else 0\nfn ok(n: int) -> int:\n    return over(3, fn(x) = x)",
	} {
		file := "spec.sa"
		if name == "for the number itself" {
			file = "a.sa" // code, and what promises know of it
		}
		for _, d := range check(t, map[string]string{file: code + "\n"}).Diagnostics {
			t.Errorf("%s: %s", name, d)
		}
	}
}

// What does not end is refused, wherever the call that shows it is.
func TestEndlessCallsInsideNamelessFunctions(t *testing.T) {
	t.Parallel()
	tree := func(body string) string { return fmt.Sprintf(treeOf, body) + eachOf }
	const measured = "fn bad(n: int) -> int:\n    decreases n\n    return "
	for name, c := range map[string]struct{ code, says string }{
		"the whole in the innermost":      {tree("each(values(a), 3, fn(x) = each(values(b), 3, fn(y) = each(values(c), 3, fn(z) = [x + y + z] + values(tree))))"), "the recursion of values ends"},
		"the whole that it goes over":     {tree("each(values(a), 3, fn(x) = each(values(b), 3, fn(y) = each(values(tree), 3, fn(z) = [x + y + z] + values(c))))"), "the recursion of values ends"},
		"the whole put together":          {tree("each(values(a), 3, fn(x) = each(values(b), 3, fn(y) = values(Triple(a, b, c)) + [x + y]))"), "the recursion of values ends"},
		"what it is given":                {applied + measured + "apply(n - 1, fn(x) = bad(x))", "the recursion of bad ends"},
		"by its name":                     {applied + measured + "apply(n, bad)", "the recursion of bad ends"},
		"in one case":                     {applied + measured + "apply(n, fn(x) = 1 if x > 0 else bad(n))", "the recursion of bad ends"},
		"below zero":                      {applied + measured + "apply(n, fn(x) = bad(n - 1))", "the recursion of bad ends"},
		"through one that is held":        {applied + "fn twice(n: int, f: fn(int) -> int) -> int:\n    return apply(n, fn(x) = apply(x, fn(y) = f(y) % 9))\n" + measured + "twice(n, fn(x) = bad(n))", "the recursion of bad ends"},
		"each other":                      {applied + "fn one(n: int) -> int:\n    decreases n\n    return apply(n, fn(x) = two(n) % 9)\nfn two(n: int) -> int:\n    decreases n\n    return apply(n, fn(x) = one(n) % 9)", "the recursion of"},
		"each other, one step back":       {applied + "fn one(n: int) -> int:\n    decreases n\n    return apply(n, fn(x) = two(n - 1) % 9) if n > 0 else 0\nfn two(n: int) -> int:\n    decreases n\n    return apply(n, fn(x) = one(n + 1) % 9)", "the recursion of"},
		"with no measure":                 {applied + "fn bad(n: int) -> int:\n    return apply(n, fn(x) = bad(x))", "needs a decreases line"},
		"in a sum":                        {"type Rose(kids: List[Rose])\n" + applied + "fn bad(r: Rose) -> int:\n    decreases size(r)\n    return sum(apply(1, fn(x) = bad(r)) for k in r.kids)", "the recursion of"},
		"in a promise of its own":         {applied + "fn bad(n: int) -> r: int:\n    decreases n\n    ensure r == apply(n, fn(x) = bad(x)) + 1\n    return n", "which depends on it"},
		"for any type":                    {"fn give[T](x: T, n: int, f: fn(T) -> int) -> int:\n    return f(x)\nfn bad[T](x: T, n: int) -> int:\n    decreases n\n    return give(x, n, fn(y) = bad(y, n))\nfn start(n: int) -> int:\n    return bad(true, n)", "the recursion of bad[T] ends"},
		"with any function":               {applied + "fn bad(n: int, f: fn(int) -> int) -> int:\n    decreases n\n    return apply(n, fn(x) = bad(n, f))\nfn start(n: int) -> int:\n    return bad(n, fn(x) = x)", "the recursion of bad"},
		"with ever more functions":        {applied + "fn bad(n: int, f: fn(int) -> int) -> int:\n    decreases n\n    return bad(n - 1, fn(x) = bad(n - 1, f) % 9) if n > 0 else 0\nfn start(n: int) -> int:\n    return bad(n, fn(x) = x)", "for ever larger types"},
		"through one that is kept":        {"type Has(f: fn(int) -> int)\n" + applied + measured + "apply(n, fn(x) = Has(fn(y) = bad(y)).f(x))", "the recursion of"},
		"through a kept one that is lent": {"type Has(f: fn(int) -> int)\n" + applied + "fn bad(n: int) -> int:\n    decreases n\n    h = Has(fn(y) = bad(y))\n    return apply(n, h.f)", "call each other through an interface"},
		"through a method": {"interface Goes:\n    fn go(self, n: int) -> int\ntype A(k: int) implements Goes:\n    fn go(self, n: int) -> int:\n        decreases n\n        return start(self, n)\n" +
			"fn give[T: Goes](x: T, n: int, f: fn(T) -> int) -> int:\n    return f(x)\nfn start[T: Goes](x: T, n: int) -> int:\n    return give(x, n, fn(y) = y.go(n))", "call each other through an interface"},
	} {
		for _, file := range []string{"spec.sa", "a.sa"} { // for what promises know, and for code
			t.Run(name+" in "+file, func(t *testing.T) {
				t.Parallel()
				var all []string
				for _, d := range check(t, map[string]string{file: c.code + "\n"}).Diagnostics {
					if all = append(all, d.Error()); strings.Contains(d.Message, c.says) {
						return
					}
				}
				t.Errorf("not %q but %q", c.says, all)
			})
		}
	}
}

func TestNestedNamelessFunctionsRun(t *testing.T) {
	t.Parallel()
	got := numbered(t, `type Tree = Leaf(value: int) | Triple(a: Tree, b: Tree, c: Tree) implements Clone

fn values(tree: Tree) -> int:
    decreases size(tree)
    match tree:
        case Leaf(value):
            return value % 1000
        case Triple(a, b, c):
            return over(3, fn(x) = over(values(a) % 4, fn(y) = over(values(b) % 4, fn(z) = (x + y % 7 + z % 7 + values(c)) % 1000)))

fn over(n: int, f: fn(int) -> int) -> int:
    decreases n
    if n <= 0 or n > 9:
        return 0
    return (over(n - 1, f) % 1000 + f(n) % 1000) % 1000

impl results() -> List[int]:
    inner = Triple(Leaf(2), Leaf(3), Leaf(5))
    return [values(inner), values(Triple(inner.clone(), Leaf(1), Leaf(4)))]
`)
	want := 0
	for x := 1; x <= 3; x++ {
		for y := 1; y <= 2; y++ {
			for z := 1; z <= 3; z++ {
				want += x + y + z + 5
			}
		}
	}
	outer := 0
	for x := 1; x <= 3; x++ {
		for y := 1; y <= want%4; y++ {
			outer += x + y + 1 + 4
		}
	}
	if s := strings.Join(got, " "); s != fmt.Sprint(want, " ", outer) {
		t.Errorf("%s, not %d %d", s, want, outer)
	}
}

// A message has the text of a nameless function as it is written, and the beginning of a
// long one.
func TestNamelessFunctionsInMessages(t *testing.T) {
	t.Parallel()
	ds := check(t, map[string]string{"spec.sa": applied + "fn wrong(n: int) -> int:\n    ensure result == apply(n, fn(z) = [z + n][0]) + 1\n", "a.sa": "impl wrong(n: int) -> int:\n    return 0\n"}).Diagnostics
	if len(ds) == 0 || !strings.Contains(ds[0].Goal, "fn(z) = [z + n][0]") {
		t.Errorf("%v", ds)
	}
}
