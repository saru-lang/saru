package toolchain

import (
	"strings"
	"testing"
)

const afterSpaces = `fn afterSpaces(s: bytes, at: int) -> end: int:
    require 0 <= at <= len(s)
    ensure at <= end <= len(s)
    decreases len(s) - at
    return afterSpaces(s, at + 1) if at < len(s) and s[at] == ' ' else at

`

const countWords = afterSpaces + `fn count(s: bytes, at: int) -> int:
    require 0 <= at <= len(s)
    decreases len(s) - at
    end = afterSpaces(s, at)
    if end >= len(s):
        return 0
    return count(s, end + 1) + 1
`

const skipAny = `fn skip[T](s: List[T], blank: T, at: int) -> end: int:
    require 0 <= at <= len(s)
    ensure at <= end <= len(s)
    decreases len(s) - at
    return skip(s, blank, at + 1) if at < len(s) and s[at] == blank else at

fn count[T](s: List[T], blank: T, at: int) -> int:
    require 0 <= at <= len(s)
    decreases len(s) - at
    end = skip(s, blank, at)
    if end >= len(s):
        return 0
    return count(s, blank, end + 1) + 1

`

const readSum = `type Part(value: int, next: int)

fn readSum(s: bytes, at: int) -> part: Option[Part]:
    ensure part is None or at < part.value.next <= len(s)
    require 0 <= at <= len(s)
    decreases len(s) - at, 2
    first = readProduct(s, at)
    if first is None:
        return None
    if first.value.next >= len(s) or s[first.value.next] != '+':
        return first
    rest = readSum(s, first.value.next + 1)
    if rest is None:
        return None
    return Some(Part(first.value.value + rest.value.value, rest.value.next))

fn readProduct(s: bytes, at: int) -> part: Option[Part]:
    ensure part is None or at < part.value.next <= len(s)
    require 0 <= at <= len(s)
    decreases len(s) - at, 1
    first = readFactor(s, at)
    if first is None:
        return None
    if first.value.next >= len(s) or s[first.value.next] != '*':
        return first
    rest = readProduct(s, first.value.next + 1)
    if rest is None:
        return None
    return Some(Part(first.value.value * rest.value.value, rest.value.next))

fn readFactor(s: bytes, at: int) -> part: Option[Part]:
    ensure part is None or at < part.value.next <= len(s)
    require 0 <= at <= len(s)
    decreases len(s) - at, 0
    if at < 0 or at >= len(s):
        return None
    if s[at] == '(':
        inner = readSum(s, at + 1)
        if inner is None or inner.value.next >= len(s) or s[inner.value.next] != ')':
            return None
        return Some(Part(inner.value.value, inner.value.next + 1))
    if '0' <= s[at] <= '9':
        return Some(Part(s[at] - '0', at + 1))
    return None
`

// The promise of inner asks for levels, which no decreases line has.
const nested = `fn inner(s: bytes, at: int, levels: int) -> next: int:
    require 0 <= at <= len(s) and 0 <= levels
    ensure at <= next <= len(s)
    decreases len(s) - at, 0
    if levels == 0 or at >= len(s):
        return at
    return outer(s, at + 1, levels - 1)

fn outer(s: bytes, at: int, levels: int) -> next: int:
    require 0 <= at <= len(s) and 0 <= levels
    ensure at <= next <= len(s)
    decreases len(s) - at, 1
    next = inner(s, at, levels)
    return outer(s, next + 1, levels) if next < len(s) else next
`

func TestRecursionThatRestsOnPromises(t *testing.T) {
	t.Parallel()
	for name, files := range map[string]map[string]string{
		"a call from where another function ends": {"spec.sa": countWords},
		"functions that read a grammar":           {"spec.sa": readSum},
		"a require of what no measure has":        {"spec.sa": nested},
		"for any type": {
			"spec.sa": skipAny + "law ends(s: List[int]):\n    ensure count(s, 7, len(s)) == 0\n",
			"a.sa":    "proof ends(s: List[int]):\n    pass\n",
		},
		"outside of a require that is not about the measure": {
			"spec.sa": strings.NewReplacer("at: int) -> int:\n    require 0 <= at <= len(s)", "at: int, k: int) -> int:\n    require 0 <= at <= len(s) and k > 0", "end + 1)", "end + 1, k)").Replace(countWords) + "\nlaw ends(s: bytes):\n    ensure count(s, len(s), 0) == 0\n",
			"a.sa":    "proof ends(s: bytes):\n    pass\n",
		},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			accepted(t, files)
		})
	}
}

// Each of these would prove what is false if it were accepted.
func TestRecursionThatRestsOnItself(t *testing.T) {
	t.Parallel()
	const outside = "law outside(s: LIST):\n    ensure CALL == 0\n"
	// While f and g are proved, neither knows the other but by its promise, and
	// g gives its own only for a T that keeps its invariant.
	const typed = "type T(n: int):\n    invariant f(self.n, 0)\n\n"
	const f = `fn f(n: int, k: int) -> r: bool:
    ensure r implies n > 5 or k > 0
    ensure k > 0 implies n > 5
    decreases 2 * k if k > 0 else 0
    if k <= 0:
        return n > 5
    return g(T(n), k - 1) > 5

`
	const g = `fn g(t: T, k: int) -> r: int:
    ensure r == t.n and r > 5
    decreases 2 * k + 1 if k > 0 else 1
    return t.n if f(t.n, 0) else t.n

`
	const broken = "law broken(n: int):\n    ensure f(n, 1) or n < 100\n    ensure n > 5\n"
	for _, c := range []struct{ name, spec, proof, code, says string }{
		{"a promise to end", "fn down(n: int) -> r: int:\n    require n > 0\n    ensure 0 <= r < n\n    decreases n\n    return down(n)\n\nfn never(n: int) -> int:\n    require n > 0\n    decreases n\n    return never(down(n))\n", "", "unproved", "the recursion of down ends"},
		{"two promises that lean on each other", "fn one(n: int) -> r: int:\n    require n > 0\n    ensure 0 <= r < n\n    decreases n\n    return two(n)\n\nfn two(n: int) -> r: int:\n    require n > 0\n    ensure 0 <= r < n\n    decreases n\n    return one(n)\n", "", "unproved", "the recursion of"},
		{"a value of its own", "fn down(n: int) -> r: int:\n    require n > 0\n    ensure 0 <= r < n\n    decreases n\n    return down(down(n))\n", "", "unproved", "the recursion of down ends"},
		{"a call from the same place", strings.Replace(countWords, "end + 1) + 1", "end) + 1", 1), "", "unproved", "the recursion of count ends"},
		{"a require that asks the function", strings.Replace(countWords, "    decreases len(s) - at\n    end", "    require count(s, at) != 1\n    decreases len(s) - at\n    end", 1), "", "termination", "the require of count cannot use count"},
		{"outside of the require", countWords + "\n" + strings.NewReplacer("LIST", "bytes", "CALL", "count(s, len(s) + 1)").Replace(outside), "proof outside(s: bytes):\n    pass\n", "unproved", "outside"},
		{"outside of the require for one type", skipAny + strings.NewReplacer("LIST", "List[int]", "CALL", "count(s, 7, len(s) + 1)").Replace(outside), "proof outside(s: List[int]):\n    pass\n", "unproved", "outside"},
		{"an invariant that asks the first", typed + g + f + broken, "proof broken(n: int):\n    pass\n", "unproved", "a check of def g"},
		{"an invariant that asks the last", typed + f + g + broken, "proof broken(n: int):\n    pass\n", "unproved", "a check of def g"},
		{"a require that names nothing", "fn half(n: int) -> int:\n    require isEven(n)\n    return n // 2\n", "", "unknown-name", "isEven"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": c.spec}
			if c.proof != "" {
				files["a.sa"] = c.proof
			}
			refusedFor(t, files, c.code, c.says)
		})
	}
}

func TestMeasureThatIsMissing(t *testing.T) {
	t.Parallel()
	const tree = "type Tree = Leaf | Node(left: Tree, value: int, right: Tree)\n\n"
	const part = "each call gets a part of tree, so write decreases size(tree)"
	total := func(calls string) string {
		return tree + "fn total(tree: Tree, n: int) -> int:\n    match tree:\n        case Leaf:\n            return n\n        case Node(left, value, right):\n            return value + " + calls + "\n"
	}
	for _, c := range []struct {
		name string
		spec string
		code string
		says string
		part bool
	}{
		{"parts of a tree", total("total(left, n) + total(right, n)"), "", "total", true},
		{"one call with the whole", total("total(left, n) + total(tree, n - len([right]))"), "", "total", false},
		{"a sum over a list", "type Tree(value: int, kids: List[Tree])\n\nfn total(tree: Tree) -> int:\n    return tree.value + sum(total(kid) for kid in tree.kids)\n", "", "total", true},
		{"code", tree + "fn deep(tree: Tree) -> int:\n    ensure result == 0\n", "impl deep(tree: Tree) -> int:\n    match tree:\n        case Leaf:\n            return 0\n        case Node(left, _, right):\n            return max(deep(left), deep(right))\n", "deep", true},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": c.spec}
			if c.code != "" {
				files["a.sa"] = c.code
			}
			ds := check(t, files).Diagnostics
			if len(ds) == 0 || !strings.Contains(ds[0].Message, c.says+" can call itself, so it needs a decreases line") || strings.Contains(ds[0].Message, part) != c.part {
				t.Errorf("got %v", ds)
			}
		})
	}
}
