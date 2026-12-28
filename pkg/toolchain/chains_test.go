package toolchain

import (
	"strings"
	"testing"
)

// A method that changes a value gives it back within an expression if nobody owns the value
// yet, so code reads as its promise does. A value of somebody else stays as it is.
//
// [spec: lists/chains]
func TestChains(t *testing.T) {
	t.Parallel()
	const spec = `fn run(n: int) -> bytes:
    ensure true

type Person(name: string, age: int) implements Clone

fn grown(people: List[Person], least: int) -> List[string]:
    return people.filter(fn(p) = p.age >= least).sortBy(fn(p) = p.age).map(fn(p) = p.name)

fn downwards[T: Ordered](xs: List[T]) -> List[T]:
    return xs.sort().reverse()

fn table(k: string) -> Map[string, int]:
    ensure result.getOr(k, 0) == 2

type Bag(items: List[int]):
    fn new() -> Bag:
        return Bag([])

    fn put(mut self, x: int):
        ensure self.items == old(self).items + [x]

fn two(x: int) -> Bag:
    ensure result.items == [x, x + 1]
    require 0 <= x < 100
`
	const code = `impl grown(people: List[Person], least: int) -> List[string]:
    return people.filter(fn(p) = p.age >= least).sortBy(fn(p) = p.age).map(fn(p) = p.name)

impl downwards[T: Ordered](move xs: List[T]) -> List[T]:
    mut own = xs
    own.sort()
    own.reverse()
    return own

impl table(k: string) -> Map[string, int]:
    return Map[string, int].new().put(k.clone(), 1).put(k.clone(), 2)

impl Bag:
    impl put(mut self, x: int):
        self.items.push(x)

impl two(x: int) -> Bag:
    return Bag.new().put(x).put(x + 1)

impl run(n: int) -> bytes:
    people = [Person("ann", 30), Person("bob", 8), Person("cy", 20)]
    mut out: string = ""
    for name in grown(people, 18):
        out.append(f"{name} ")
    xs = [3, 1, 2]
    for x in downwards(xs.clone()):
        out.append(f"{x}")
    out.append(f" {xs == [3, 1, 2]} {table("a").getOr("a", 0)} {two(4).items == [4, 5]}")
    k = len([5, 4].append([9, 8]).truncate(3)) + 1
    out.append(f" {k}")
    if xs.filter(fn(x) = x > 1).sort() == [2, 3]:
        out.append(" yes")
    match "b,a".split(",").sort().index("b"):
        case Some(at): out.append(f" {at}")
        case None: pass
    out.append(everywhere(xs))
    return out

# Whoever reads the value frees it, wherever it stands.
fn everywhere(xs: List[int]) -> string:
    mut out: string = " "
    for x in xs.clone().sort():
        out.append(f"{x}")
    out.append(["a", "b"].append(["c"])[1])
    out.append(f"{"a,b".split(",").append(["c"]).index("c") is Some}")
    out.append(string.join(["a"].push("b").push("c"), "-"))
    both = [xs.clone().sort(), xs.clone().push(3)]
    bag = Bag(xs.clone().push(1))
    out.append(f"{len(both)}{len(bag.items)}{len(Bag([1]).put(4).put(5).items)}{len(["b"].push("a")[1:])}")
    match Bag([1]).put(4):
        case Bag(ys): out.append(f"{len(ys)}")
    mut ys = ["b"].push("a").clone()
    zs = ys.replace(["x"].push("z").push("y"))
    out.append(f"{len(ys)}{len(zs)}{1 if "a" in Map[string, int].new().put("a", 1) else 0}")
    return out
`
	runsAlike(t, spec, code, "cy ann 321 true 2 true 4 yes 1 123btruea-b-c24312321")
	const top = "fn f(xs: List[int]) -> int:\n    ensure true\n"
	for name, c := range map[string][3]string{
		"a variable":             {top, "impl f(xs: List[int]) -> int:\n    mut ys = xs.clone()\n    return ys.sort().index(1).value\n", "stands alone"},
		"a parameter":            {top, "impl f(xs: List[int]) -> int:\n    return len(xs.sort())\n", "not declared mut"},
		"a field":                {top + "type P(xs: List[int])\n", "impl f(xs: List[int]) -> int:\n    mut p = P(xs.clone())\n    return len(p.xs.sort())\n", "stands alone"},
		"a part":                 {top, "impl f(xs: List[int]) -> int:\n    return len(xs[1:].sort())\n", "only a view of what somebody owns"},
		"a view that a fn gives": {top + "fn part(xs: List[int]) -> List[int]:\n    return xs\n", "impl part(xs: List[int]) -> view List[int]:\n    return xs\n\nimpl f(xs: List[int]) -> int:\n    return len(part(xs).sort())\n", "only a view of what somebody owns"},
		"one that nobody takes":  {top, "impl f(xs: List[int]) -> int:\n    xs.clone().sort()\n    return 1\n", "the result is not used"},
		"what may not run":       {top, "impl f(xs: List[int]) -> int:\n    if len(xs) > 1 and xs.clone().sort() == [1, 2]:\n        return 1\n    return 2\n", "needs a name"},
		"a condition of a loop":  {top, "impl f(xs: List[int]) -> int:\n    while xs.clone().sort() == [1]:\n        invariant true\n        decreases 0\n        pass\n    return 2\n", "name"},
		"one that gives a value": {top, "impl f(xs: List[int]) -> int:\n    return xs.clone().pop() + 1\n", ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": c[0], "a.sa": c[1]})
			if len(r.Diagnostics) == 0 || !strings.Contains(r.Diagnostics[0].Message, c[2]) {
				t.Errorf("got %v, not %q", r.Diagnostics, c[2])
			}
		})
	}
}
