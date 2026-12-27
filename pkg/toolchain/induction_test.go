package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// What holds for all values of a type that has itself in it takes an induction, which nothing
// in the goal says.
func TestWhatTakesAnInduction(t *testing.T) {
	t.Parallel()
	for name, x := range map[string]struct{ source, note string }{
		"a list": {`fn total(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])

lemma totalOfJoined(a: List[int], b: List[int]):
    ensure total(a + b) == total(a) + total(b)
    pass
`, "total(a) calls itself, so what holds for every a takes an induction; with `decreases len(a)` a proof may use what it shows for all that is smaller"},
		"a tree": {`type Tree = Leaf | Node(left: Tree, key: int, right: Tree)

fn flat(tree: Tree) -> List[int]:
    decreases size(tree)
    match tree:
        case Leaf: return []
        case Node(left, key, right): return flat(left) + [key] + flat(right)

fn count(tree: Tree) -> int:
    decreases size(tree)
    match tree:
        case Leaf: return 0
        case Node(left, _, right): return count(left) + 1 + count(right)

lemma asMany(tree: Tree):
    ensure len(flat(tree)) == count(tree)
    pass
`, "flat(tree) calls itself, so what holds for every tree takes an induction; with `decreases size(tree)` a proof may use what it shows for all that is smaller"},
		"a text that is read back": {reader + `fn parse(text: string) -> Result[Expression, SyntaxError]:
    whole = try readSum(text.bytes, 0, 200)
    end = afterSpaces(text.bytes, whole.next)
    return Ok(whole.expression) if end == len(text.bytes) else Err(UnexpectedAt(end))

lemma readBack(e: Expression):
    require isWritable(e) and 2 * depth(e) <= 200
    ensure parse(write(e)) == Ok(e)
    pass
`, "write(e) calls itself, so what holds for every e takes an induction, and what is smaller stands within a longer text there; begin with a lemma with `decreases size(e)` " +
			"that says what readSum(before + write(e).bytes + after, len(before), levels) gives for any before, after, levels"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": x.source})
			if len(r.Diagnostics) != 1 || r.Diagnostics[0].Note != x.note {
				t.Fatalf("it says %v", r.Diagnostics)
			}
			if name != "a text that is read back" {
				measure := strings.Split(x.note, "`")[1]
				if e := r.Diagnostics[0].Edits; !r.Enough || len(e) != 1 || strings.TrimSpace(e[0].Text) != measure {
					t.Errorf("it proposes %v and not %s", e, measure)
				}
			}
		})
	}
}

// Where a proof has its induction, or leaves it to a lemma, that is not what is missing.
func TestWhatHasAnInduction(t *testing.T) {
	t.Parallel()
	for _, body := range []string{"    decreases len(a)\n    pass\n", "    other(a)\n"} {
		r := check(t, map[string]string{"a.sa": `fn total(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])

lemma other(a: List[int]):
    ensure total([]) == 0
    pass

lemma wrong(a: List[int], b: List[int]):
    ensure total(a + b) == total(a) + total(b) + 1
` + body})
		if len(r.Diagnostics) != 1 || strings.Contains(r.Diagnostics[0].Note, "induction") {
			t.Errorf("it says %v", r.Diagnostics)
		}
	}
}

// Each line has the one before it twice, so a goal that is walked through as if it were a tree
// takes twice as long for each.
func TestAnInductionOverADeepGoal(t *testing.T) {
	t.Parallel()
	var lines strings.Builder
	last := "power(n)"
	for i := range 40 {
		fmt.Fprintf(&lines, "    s%d = pair(%s, %s)\n", i, last, last)
		last = fmt.Sprintf("s%d", i)
	}
	r := check(t, map[string]string{"spec.sa": `fn total(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + total(xs[1:])

fn power(n: int) -> int:
    decreases n
    return 1 if n <= 0 else 2 * power(n - 1)

fn pair(a: int, b: int) -> r: int:
    ensure r == a or r == b or r == 0

law deep(xs: List[int], n: int):
    require total(xs) >= 0
` + lines.String() + "    ensure " + last + " == pair(1, " + last + ")\n",
		"a.sa": "impl pair(a: int, b: int) -> int:\n    return a\n\nproof deep(xs: List[int], n: int):\n    pass\n"})
	if len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Note, "power(n) calls itself") {
		t.Errorf("it says %v", r.Diagnostics)
	}
}
