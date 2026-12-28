package toolchain

import (
	"strings"
	"testing"
)

const steps = `
use std::collections::deque

type Box(amounts: Map[int, int]) implements Clone

type Tree = Leaf | Node(parts: Map[int, Tree]) implements Clone

fn step(box: Box, change: fn(Box) -> Box) -> Box:
    return change(box)

fn each(boxes: List[Box], n: int, change: fn(Box) -> List[Box]) -> List[Box]:
    decreases n
    return [] if n <= 0 or n > len(boxes) else each(boxes, n - 1, change) + change(boxes[n - 1])

fn read(amounts: Map[int, int], of: fn(Map[int, int], Set[int]) -> int) -> int:
    return of(amounts, [1])

fn waiting(items: deque.Deque[int], of: fn(deque.Deque[int]) -> Option[Box]) -> Option[Box]:
    return of(items)

fn turned(tree: Tree, change: fn(Tree) -> Tree) -> Tree:
    return change(change(tree))

fn marked(box: Box, key: int) -> Box:
    return Box(box.amounts.put(key, 1))

fn both(boxes: List[Box], key: int) -> List[Box]:
    return each(boxes, len(boxes), fn(box) = pair(box, key))

fn pair(box: Box, key: int) -> List[Box]:
    return [box, step(box, fn(inner) = marked(inner, key))]

fn wrapped(tree: Tree) -> Tree:
    return turned(tree, fn(part) = node(part))

fn node(part: Tree) -> Tree:
    return Node([Map.Entry(1, part)])
`

const stepsCode = `
use std::collections::deque

impl step(box: Box, change: fn(Box) -> Box) -> Box:
    return change(box)
impl each(boxes: List[Box], n: int, change: fn(Box) -> List[Box]) -> List[Box]:
    mut out: List[Box] = []
    if n > len(boxes):
        return out
    for i in range(n):
        invariant out == each(boxes, i, change)
        out.append(change(boxes[i]))
    return out
impl read(amounts: Map[int, int], of: fn(Map[int, int], Set[int]) -> int) -> int:
    mut ones: Set[int] = Set.new()
    _ = ones.add(1)
    return of(amounts, ones)
impl waiting(items: deque.Deque[int], of: fn(deque.Deque[int]) -> Option[Box]) -> Option[Box]:
    return of(items)
impl turned(tree: Tree, change: fn(Tree) -> Tree) -> Tree:
    once = change(tree)
    return change(once)
impl marked(box: Box, key: int) -> Box:
    mut amounts = box.amounts.clone()
    amounts.put(key, 1)
    return Box(amounts)
impl pair(box: Box, key: int) -> List[Box]:
    return [box.clone(), step(box, fn(inner) = marked(inner, key))]
impl node(part: Tree) -> Tree:
    mut parts: Map[int, Tree] = Map.new()
    parts.put(1, part.clone())
    return Node(parts)
`

// A promise that calls a function that is a parameter speaks of what values stand for, and
// the code of the same function gives it the values with their tables.
func TestFunctionsOfValuesThatStandForOthers(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct{ old, new string }{
		"right":                     {"", ""},
		"not called":                {"impl step(box: Box, change: fn(Box) -> Box) -> Box:\n    return change(box)", "impl step(box: Box, change: fn(Box) -> Box) -> Box:\n    return box.clone()"},
		"called once more":          {"    return change(box)\n", "    once = change(box)\n    return change(once)\n"},
		"called too seldom":         {"    once = change(tree)\n    return change(once)", "    return change(tree)"},
		"given another set":         {"ones.add(1)", "ones.add(2)"},
		"another element":           {"out.append(change(boxes[i]))", "out.append(change(boxes[0]))"},
		"what it gives is changed":  {"    return of(items)", "    found = of(items)\n    return found if found is None else None"},
		"another nameless function": {"fn(inner) = marked(inner, key)", "fn(inner) = marked(inner, 7)"},
		"another entry":             {"parts.put(1, part.clone())", "parts.put(2, part.clone())"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			code := strings.Replace(stepsCode, c.old, c.new, 1)
			if c.old != "" && code == stepsCode {
				t.Fatal("nothing is changed")
			}
			r := check(t, map[string]string{"spec.sa": steps, "a.sa": code})
			if c.old == "" {
				for _, d := range r.Diagnostics {
					t.Errorf("%s\n%s", d, d.Goal)
				}
				return
			}
			if len(r.Diagnostics) == 0 {
				t.Error("accepted")
			}
			for _, d := range r.Diagnostics {
				if d.Code != "unproved" {
					t.Errorf("%s", d)
				}
			}
		})
	}
}

func TestFunctionsOfValuesThatStandForOthersRun(t *testing.T) {
	t.Parallel()
	const spec = steps + `
fn run(n: int) -> bytes:
    ensure true
`
	const code = stepsCode + `
impl run(n: int) -> bytes:
    mut amounts: Map[int, int] = Map.new()
    for i in range(40):
        amounts.put(i, i)
    box = Box(amounts)
    boxes = [box.clone(), Box(Map.new())]
    found = both(boxes, 77 if n > 0 else 0)
    mut out: bytes = []
    for each in found:
        out.append(f"{len(each.amounts)} {each.amounts.getOr(77, 0)},")
    tree = wrapped(Leaf)
    match tree:
        case Node(parts): out.append(f"{len(parts)},")
        case Leaf: out.append("leaf,")
    whole = read(box.amounts, fn(some, ones) = len(some) + len(ones))
    out.append(f"{whole}")
    return out
`
	runsAlike(t, spec, code, "40 0,41 1,0 0,1 1,1,41")
}
