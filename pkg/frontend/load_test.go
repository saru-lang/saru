package frontend

import "testing"

// The steps of a proof that was checked before are left out, and all else is read:
// what the proof says, what comes after it, and the steps that depend on a type.
func TestStepsOfShownProofsAreNotRead(t *testing.T) {
	t.Parallel()
	const src = `lemma plain(n: int):
    require n >= 0
    ensure n + 1 > 0
    decreases n
    if n > 0:
        plain(n - 1)

    # still the same proof
    assert n == n

lemma every[T](x: T):
    ensure x == x
    assert x == x

fn code(n: int) -> int:
    return n

type Box(n: int)

impl Box:
    lemma inner(self):
        ensure self.n == self.n
        assert self.n == self.n

    fn last(self) -> int:
        return self.n
`
	steps := func(shown bool) map[string]int {
		m := &module{pkg: &Package{Std: true}, shown: shown}
		m.read(map[string]string{"a.sa": src})
		out := map[string]int{}
		for _, f := range m.fns {
			if out[f.Name] = len(f.Body); f.Proof && len(f.Ensures) != 1 {
				t.Errorf("%s says %d things", f.Name, len(f.Ensures))
			}
			if f.Name == "plain" && (len(f.Requires) != 1 || len(f.Decreases) != 1) {
				t.Error("what plain requires or its measure is lost")
			}
		}
		return out
	}
	for shown, want := range map[bool]map[string]int{
		false: {"plain": 2, "every": 1, "code": 1, "Box.inner": 1, "Box.last": 1},
		true:  {"plain": 0, "every": 1, "code": 1, "Box.inner": 0, "Box.last": 1},
	} {
		got := steps(shown)
		if len(got) != len(want) {
			t.Errorf("shown %v: got %v, want %v", shown, got, want)
		}
		for name, n := range want {
			if got[name] != n {
				t.Errorf("shown %v: %s has %d steps, not %d", shown, name, got[name], n)
			}
		}
	}
}
