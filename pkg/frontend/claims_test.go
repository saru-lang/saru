package frontend

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/std"
)

// What is proved for every type that implements an interface rests on what this promises.
// A type that only has methods with the names was never asked to keep it, whether the
// language or a program declares it. One did: with this, 1 == 2 was proved.
func TestMethodsAloneImplementNothing(t *testing.T) {
	t.Parallel()
	const head = `interface Always:
    ghost fn NAME(self, b: Self) -> bool:
        ensure result

type One(n: int) implements Always:
    fn NAME(self, b: One) -> bool:
        return true

type Two(n: int):
    fn NAME(self, b: Two) -> bool:
        return false

type Box[T](of: T):
    fn NAME(self, b: Box[T]) -> bool:
        return false

law wrong():
    ensure 1 == 2
`
	const lemma = "use std::cmp\n\nlemma holds[T: Always](x: T, y: T):\n    ensure x.NAME(y)\n    pass\n\n"
	for name, c := range map[string]struct{ method, x, y, says string }{
		"int":                 {"before", "3", "2", "int does not implement Always"},
		"bool":                {"before", "true", "false", "bool does not implement Always"},
		"f64":                 {"before", "2.0", "1.0", "does not implement Always"},
		"bytes":               {"before", `"b".bytes`, `"a".bytes`, "does not implement Always"},
		"a type of a program": {"ahead", "Two(1)", "Two(2)", "Two does not implement Always"},
		"one with parameters": {"ahead", "Box(1)", "Box(2)", "Box[int] does not implement Always"},
		"one that says so":    {"ahead", "One(1)", "One(2)", ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			proof := "proof wrong():\n    holds(" + c.x + ", " + c.y + ")\n"
			put := func(s string) string { return strings.ReplaceAll(s, "NAME", c.method) }
			_, d := Load(&Package{Shown: true, Files: map[string]string{"spec.sa": put(head), "a.sa": put(lemma) + proof}}, std.Module)
			if c.says == "" && d != nil || c.says != "" && (d == nil || !strings.Contains(d.Message, c.says)) {
				t.Errorf("got %v, not %q", d, c.says)
			}
		})
	}
}
