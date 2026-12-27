package toolchain

import "testing"

// What code sums over a list of its own is what the spec sums over all that the elements stand
// for, as one that holds a Set stands for one that holds a list.
func TestSumsOverWhatElementsStandFor(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct{ spec, code string }{
		"the size of a set": {`type Cell(seen: Set[int])
type Value = Null | Array(items: List[Cell])

fn width(cell: Cell) -> int:
    return len(cell.seen)

fn numbers(value: Value) -> int:
    match value:
        case Null: return 0
        case Array(items): return sum(width(x) for x in items)

fn count(value: Value) -> int:
    ensure result == numbers(value) or result == -1
`, `impl count(value: Value) -> int:
    match value:
        case Null:
            return 0
        case Array(items):
            mut n = 0
            for i, x in items:
                invariant n == sum(width(y) for y in items[:i])
                c = x.seen.len()
                if n > 1000000000 or c > 1000000000:
                    return -1
                n += c
            return n
`},
		"a field and a condition": {`type Cell(seen: Set[int], k: int)
type Value = Null | Array(items: List[Cell])

fn numbers(value: Value) -> int:
    match value:
        case Null: return 0
        case Array(items): return sum(len(x.seen) for x in items if x.k > 3)

fn count(value: Value) -> int:
    ensure result == numbers(value) or result == -1
`, `impl count(value: Value) -> int:
    match value:
        case Null:
            return 0
        case Array(items):
            mut n = 0
            for i, x in items:
                invariant n == sum(len(y.seen) for y in items[:i] if y.k > 3)
                c = x.seen.len()
                if n > 1000000000 or c > 1000000000:
                    return -1
                if x.k > 3:
                    n += c
            return n
`},
		"the members of a map": {`type Value = Null
    | Text(size: int)
    | Object(members: Map[string, Value])

fn weight(value: Value) -> int:
    decreases size(value)
    match value:
        case Null: return 0
        case Text(size): return size
        case Object(members): return sum(weight(e.value) for e in members)

fn count(value: Value) -> int:
    ensure result == weight(value) or result == -1
`, `impl count(value: Value) -> int:
    decreases size(value)
    match value:
        case Null:
            return 0
        case Text(size):
            return size
        case Object(members):
            mut n = 0
            for i, e in members.entries():
                invariant n == sum(weight(y.value) for y in members[:i])
                c = count(e.value)
                if n < 0 or c < 0 or n > 1000000000 or c > 1000000000:
                    return -1
                n += c
            return n
`},
		"more parameters, and a list": {`type Cell(seen: Set[int])

type Value = Null | Array(items: List[Cell])

fn width(cell: Cell, more: int) -> int:
    return len(cell.seen) + more

fn numbers(value: Value, more: int) -> int:
    match value:
        case Null: return 0
        case Array(items): return sum(width(x, more) for x in items)

fn sizes(value: Value) -> List[int]:
    match value:
        case Null: return []
        case Array(items): return [len(x.seen) for x in items]

fn count(value: Value, more: int) -> int:
    require 0 <= more < 100
    ensure result == numbers(value, more) or result == -1

fn list(value: Value) -> List[int]:
    ensure result == sizes(value)
`, `impl count(value: Value, more: int) -> int:
    match value:
        case Null:
            return 0
        case Array(items):
            mut n = 0
            for i, x in items:
                invariant n == sum(width(y, more) for y in items[:i])
                c = x.seen.len()
                if n > 1000000000 or c > 1000000000:
                    return -1
                n += c + more
            return n

impl list(value: Value) -> List[int]:
    match value:
        case Null:
            return []
        case Array(items):
            mut out: List[int] = []
            for i, x in items:
                invariant out == [len(y.seen) for y in items[:i]]
                out.push(x.seen.len())
            return out
`},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if r := check(t, map[string]string{"spec.sa": c.spec, "value.sa": c.code}); !r.OK {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
}
