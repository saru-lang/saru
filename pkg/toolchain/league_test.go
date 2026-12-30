package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A list with replaced elements that is read somewhere asks which place that is, and says nothing of
// an invariant. The same program with the cases passes.
//
// [spec: proving/what-a-failure-says]
func TestAPlaceThatWasReplacedIsAskedFor(t *testing.T) {
	t.Parallel()
	const begin = `fn swap(rows: List[int], i: int, j: int, rounds: int) -> List[int]:
    require 0 <= i < len(rows) and 0 <= j < len(rows) and 0 <= rounds <= 100
    ensure len(result) == len(rows)
    mut out = rows.clone()
    for r in range(rounds):
        invariant len(out) == len(rows)
        invariant all(k == i or k == j or out[k] == rows[k] for k in range(len(rows)))
        proof:
            ahead = out
        out[i] = r
        out[j] = r + 1
        proof:
`
	for name, c := range map[string]struct{ steps, note string }{
		"none is left out": {`            assert all(out[k] == ahead[k] for k in range(len(out))):
                assert out[k] == ahead[k]
`, "this holds where k is neither i nor j, and nothing here says that; assert it, or prove the claim for each case, with `if k == i:`, `elif k == j:` and `else:`"},
		"which one is not told": {`            assert all(out[k] == ahead[k] + 1 for k in range(len(out))):
                assert out[k] == ahead[k] + 1
`, "elements of the list were replaced, and nothing here says whether k is i or j; prove the claim for each case, with `if k == i:`, `elif k == j:` and `else:`"},
		"the cases": {`            assert all(k == i or k == j or out[k] == ahead[k] for k in range(len(out))):
                if k == i:
                    pass
                elif k == j:
                    pass
                else:
                    assert out[k] == ahead[k]
`, ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"spec.sa": "", "a.sa": begin + c.steps + "    return out\n"})
			if c.note == "" {
				if !r.OK {
					t.Error(r.Diagnostics)
				}
				return
			}
			for _, d := range r.Diagnostics {
				if d.Pos.Line == 14 && d.Note == c.note {
					return
				}
			}
			for _, d := range r.Diagnostics {
				t.Errorf("%v: %s", d, d.Note)
			}
		})
	}
}

// What the compiler makes of a sum has no name that somebody could look up.
func TestNoNoteNamesWhatTheCompilerMade(t *testing.T) {
	t.Parallel()
	r := check(t, map[string]string{"spec.sa": `fn share(a: int, b: int, by: int) -> int:
    if b == by:
        return 2 * a
    return a if a > b else 0

fn places(xs: List[int], by: int) -> List[int]:
    return [x + by for x in xs if x != by]

law turned(xs: List[int], by: int):
    ensure sum(sum(share(x, y, by) for y in places(xs, by + 1)) for x in places(xs, by)) == sum(sum(share(x, y, by) for x in places(xs, by)) for y in places(xs, by + 1))
`, "a.sa": `proof turned(xs: List[int], by: int):
    a = places(xs, by)
    b = places(xs, by + 1)
    assert sum(sum(share(x, y, by) for y in b) for x in a) == sum(sum(share(x, y, by) for x in a) for y in b)
`})
	if len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Message, "within the limit of steps") {
		t.Fatal(r.Diagnostics)
	}
	if strings.Contains(r.Diagnostics[0].Note, "sum(") {
		t.Error(r.Diagnostics[0].Note)
	}
}

// All programs of a person share the proofs that were found. That a search found one before is told
// where that was in the same program, and of the claim that fails.
func TestWhatWasFoundElsewhereIsNotTold(t *testing.T) {
	t.Parallel()
	const code = `lemma openedFarFromHere(xs: List[int]):
    require len(xs) == 2
    ensure totalFarFromHere(xs) == xs[0] + xs[1]
    pass

fn totalFarFromHere(xs: List[int]) -> int:
    decreases len(xs)
    if len(xs) == 0:
        return 0
    return xs[0] + totalFarFromHere(xs[1:])
`
	const before = "a search found a proof of this before"
	dir := write(t, map[string]string{"spec.sa": "", "a.sa": code})
	if r, err := Check(dir); err != nil || !r.OK || len(r.Searched) != 1 {
		t.Fatal(r, err)
	}
	wrong := strings.Replace(code, "== 2", ">= 2", 1)
	r := check(t, map[string]string{"spec.sa": "", "a.sa": wrong})
	if len(r.Diagnostics) != 1 || strings.Contains(r.Diagnostics[0].Note, before) {
		t.Errorf("another program: %v", r.Diagnostics)
	}
	if err := os.WriteFile(filepath.Join(dir, "a.sa"), []byte(wrong), 0o644); err != nil {
		t.Fatal(err)
	}
	if r, err := Check(dir); err != nil || len(r.Diagnostics) != 1 || !strings.Contains(r.Diagnostics[0].Note, before) {
		t.Errorf("the same program: %v %v", r, err)
	}
	twice := strings.Replace(code, "len(xs) == 2\n", "len(xs) >= 2\n", 1)
	twice = strings.Replace(twice, "    pass\n", "    if len(xs) == 2:\n        assert totalFarFromHere(xs) == xs[0] + xs[1]\n    else:\n        assert totalFarFromHere(xs) == xs[0] + xs[1]\n", 1)
	if err := os.WriteFile(filepath.Join(dir, "a.sa"), []byte(twice), 0o644); err != nil {
		t.Fatal(err)
	}
	for range 2 {
		r, err := Check(dir)
		if err != nil || r.OK {
			t.Fatal(r, err)
		}
		for _, d := range r.Diagnostics {
			if d.Pos.Line == 7 && strings.Contains(d.Note, before) {
				t.Errorf("the other case: %v", d.Note)
			}
		}
	}
}
