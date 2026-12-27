package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// [spec: building/leaves-out-optimizations]
func TestBuildWithoutOptimizations(t *testing.T) {
	t.Parallel()
	target := tested(t)
	dir := write(t, load(t, "../../examples/basics"))
	exe := filepath.Join(t.TempDir(), "sort")
	size := map[string]int{}
	for name, without := range map[string][]string{"none": nil, "one": {"renumber"}, "all": ir.Passes} {
		if r, err := Build(dir, "sort", exe, native.Options{Target: target, Without: without}); err != nil || !r.OK {
			t.Fatal(name, err, r)
		}
		if out, err := output(t, exe, "3", "1", "2"); strings.TrimSpace(out) != "1 2 3" || err != nil {
			t.Errorf("%s: %q, %v", name, out, err)
		}
		r, f, err := proved(dir, "sort")
		if err != nil {
			t.Fatal(err)
		}
		code, _, err := image(r.program, f, native.Options{Target: Linux, Without: without})
		if err != nil {
			t.Fatal(err)
		}
		size[name] = len(code)
	}
	if size["none"] == size["one"] || size["one"] == size["all"] {
		t.Errorf("optimizations were not left out: %v", size)
	}
	if _, err := Build(dir, "sort", exe, native.Options{Target: target, Without: []string{"thraed"}}); err == nil ||
		!strings.Contains(err.Error(), "thraed") || !strings.Contains(err.Error(), "thread") {
		t.Errorf("a name that is wrong gives %v", err)
	}
}

// A logical operation on two constants, which renumber would have folded, gives
// what it says. Found by TestRandomPrograms, seed 604465.
//
// [spec: building/optimizations-keep-the-meaning]
func TestConstantsJoinedWithoutRenumber(t *testing.T) {
	t.Parallel()
	const code = `type Point(x: int, y: int, on: bool)
type Shape = Dot | Line(a: int, b: int) | Box(p: Point, n: int) | Many(of: List[int])
fn at(xs: List[int], i: int) -> int:
    if i < 0 or i >= len(xs):
        return 0
    return xs[i]
fn g1(v7: bool, v8: List[int]) -> bool:
    if (255 < 57):
        return true
    return ((v7 or (97 != 10)) or v7)
impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut v29: Shape = Box(Point((256 // 7), (48 + 32), (100 == 48)), 2)
    mut v31: Point = Point((0 - 48), (256 - 999), (1 != 0))
    v32 = at(xs, 0)
    v33 = at(xs, 1)
    if g1((100 == 7), xs) and g1((v32 != 0), xs):
        v29 = Box(v31, at(xs, v33))
    match v29:
        case Dot:
            out.push(7)
        case Line(v60, v61):
            out.push(v60 - v61)
        case Box(v60, v61):
            out.push(v60.y + v61)
        case Many(v60):
            out.append(v60)
    return out
`
	without := []string{"homes", "renumber", "thread", "vectorize", "unroll", "scatter", "narrow", "combine"}
	_, xs, wrong, err := differs(t.TempDir(), code, tested(t), without, [][]int64{{-658, 2, -490, 6, 255, 256, -701, 10}})
	if err != nil {
		t.Fatal(err)
	}
	if wrong != "" {
		t.Errorf("f(%v): %s", xs, wrong)
	}
}

// A loop of known length gives way to one instruction, and what comes after it
// uses a constant that was made in the loop. Found by TestRandomPrograms, seed
// 6104770.
//
// [spec: building/optimizations-keep-the-meaning]
func TestConstantsOfALoopWithoutHoist(t *testing.T) {
	t.Parallel()
	const code = `impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    for _ in range(3):
        out.push(1099511627776)
    out.push(1099511627776)
    return out
`
	_, _, wrong, err := differs(t.TempDir(), code, tested(t), []string{"hoist"}, [][]int64{{}})
	if err != nil {
		t.Fatal(err)
	}
	if wrong != "" {
		t.Error(wrong)
	}
}

// The first element of a list is stored in new memory and moved out of it at once.
// When the loop that does so is written out, that store is read before the one
// behind it, though the load names an older state of memory.
//
// [spec: building/optimizations-keep-the-meaning]
func TestNewElementsThatAreMovedOn(t *testing.T) {
	t.Parallel()
	runsAlike(t, "fn run(n: int) -> bytes:\n    require n == 7\n    ensure true\n", `use std::encoding::json
type One(n: int) implements json.Coded
type Few(names: List[string]) implements json.Coded
impl run(n: int) -> bytes:
    mut out = json.encode([One(1), One(n)])
    few = [Few(["a"]), Few([])]
    out.append(json.encode(few))
    return out
`, `[{"n":1},{"n":7}][{"names":["a"]},{"names":[]}]`)
}
