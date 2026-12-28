package toolchain

import (
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/native"
)

// kept gives a type of a name that stands for a value of another one and stores it in a Shared.
func kept(name, of string) (spec, code string) {
	r := strings.NewReplacer("NAME", name, "OF", of)
	return r.Replace("\ntype NAME = OF implements Clone:\n    fn of(whole: OF) -> NAME:\n        ensure result == whole\n"),
		r.Replace("impl NAME:\n    shared: Shared[OF]\n\n    represents self.shared.value\n\n    impl of(move whole: OF) -> NAME:\n        return NAME(Shared.new(whole))\n\n    fn change(mut self, move whole: OF):\n        self.shared.value = whole\n\n")
}

// What is made for a type may need the same for its parts, and so for the type itself. Each
// operation has to come to an end, for whatever way a type contains itself in.
func TestCodeForTypesThatContainThemselves(t *testing.T) {
	t.Parallel()
	part, storesPart := kept("Part", "A")
	items, storesItems := kept("Items", "List[A]")
	members, storesMembers := kept("Members", "Map[string, A]")
	back, storesBack := kept("Back", "B")
	const inMap = "    mut below: Map[string, A] = Map.new()\n    below.put(\"a\", made(n - 1))\n"
	for name, c := range map[string]struct{ spec, code, end, more string }{
		"a List":                    {"type A = End | More(of: List[A]) implements Clone\n", "", "End", "    return More([made(n - 1)])\n"},
		"a Map":                     {"type A = End | More(of: Map[string, A]) implements Clone\n", "", "End", inMap + "    return More(below)\n"},
		"an Option":                 {"type A(next: Option[A]) implements Clone\n", "", "A(None)", "    return A(Some(made(n - 1)))\n"},
		"a Shared":                  {"type A = End | More(of: Part) implements Clone\n" + part, storesPart, "End", "    return More(Part.of(made(n - 1)))\n"},
		"a Shared in an Option":     {"type A(next: Option[Part]) implements Clone\n" + part, storesPart, "A(None)", "    return A(Some(Part.of(made(n - 1))))\n"},
		"a Shared of a List":        {"type A = End | More(of: Items) implements Clone\n" + items, storesItems, "End", "    return More(Items.of([made(n - 1)]))\n"},
		"a Shared of a Map":         {"type A = End | More(of: Members) implements Clone\n" + members, storesMembers, "End", inMap + "    return More(Members.of(below))\n"},
		"another type":              {"type A = End | More(of: List[B]) implements Clone\ntype B(one: A, two: A) implements Clone\n", "", "End", "    return More([B(made(n - 1), End)])\n"},
		"another type in a Shared":  {"type A = End | More(of: Back) implements Clone\ntype B(one: A, two: A) implements Clone\n" + back, storesBack, "End", "    return More(Back.of(B(made(n - 1), End)))\n"},
		"two ways, one in a Shared": {"type A = End | More(of: List[A], one: Part) implements Clone\n" + part, storesPart, "End", "    return More([made(n - 1)], Part.of(made(n - 1)))\n"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			spec := c.spec + "\nfn run(n: int) -> bytes:\n    ensure true\n"
			code := c.code + `fn made(n: int) -> A:
    decreases n
    if n <= 0:
        return END
MORE
fn word(holds: bool) -> bytes:
    return ("yes" if holds else "no").clone()

impl run(n: int) -> bytes:
    a = made(3)
    b = a.clone()
    c = made(3)
    d = made(2)
    same: bytes = f"{word(a == b)} {word(a == c)} {word(a == d)} {word(d == made(2))}"
KEYS`
			want := "yes yes no yes"
			if name != "a Shared in an Option" && name != "another type in a Shared" { // what these stand for is computed, so they are no keys
				want += " yes 2 2"
				code = strings.Replace(code, "KEYS", `    mut seen: Map[A, int] = Map.new()
    seen.put(a, 1)
    seen.put(c.clone(), 2)
    seen.put(d, 3)
    return f"{same} {word(hash(b) == hash(c))} {seen.len()} {seen.getOr(b, 0)}"
`, 1)
			} else {
				code = strings.Replace(code, "KEYS", "    return same\n", 1)
			}
			if strings.Contains(c.code, "impl Part") {
				code += "\nfn changed(move given: Part) -> Part:\n    mut mine = given.clone()\n    mine.change(made(1))\n    return given\n"
				code = strings.Replace(code, "    same:", "    _ = changed(Part.of(made(2)))\n    same:", 1)
			}
			code = strings.NewReplacer("END", c.end, "MORE\n", c.more).Replace(code)
			done := make(chan bool)
			go func() {
				defer close(done)
				runsAlike(t, spec, code, want)
				dir := write(t, map[string]string{"spec.sa": spec, "a.sa": code})
				if _, err := Build(dir, "run", filepath.Join(t.TempDir(), "run"), native.Options{Target: tested(t), Copies: true}); err != nil {
					t.Error(err)
				}
			}()
			select {
			case <-done:
			case <-time.After(time.Minute):
				t.Fatal("no end after a minute")
			}
		})
	}
}
