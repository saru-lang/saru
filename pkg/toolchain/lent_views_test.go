package toolchain

import (
	"strings"
	"testing"
)

// What is given, a variable, a field, the arguments of a program or what a call makes, has
// its elements in memory in another way than a list of views of them.
func TestListsAreLentAsListsOfViews(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `type Name(text: string)

type Held(parts: List[bytes])

fn show(names: List[view Name]) -> string:
    mut out: string = ""
    for name in names:
        out.append(name.text)
    return out

fn letters(text: bytes) -> List[bytes]:
    return [[c] for c in text]

fn first(parts: List[view bytes]) -> view bytes from parts:
    return parts[0] if len(parts) > 0 else ""

impl run(n: int) -> bytes:
    parts: List[bytes] = ["a".bytes.clone(), "b".bytes.clone()]
    held = Held(["x".bytes.clone(), "y".bytes.clone()])
    names = [Name("n"), Name("m")]
    mut out: bytes = bytes.join(parts, ",")
    out.append(bytes.join(held.parts, "-"))
    out.append(bytes.join(letters("uvw"), "."))
    out.append(show(names))
    out.append(first(parts))
    return out
`, "a,bx-yu.v.wnma")
}

func TestViewsOfALentListEndWithIt(t *testing.T) {
	t.Parallel()
	const first = "fn first(parts: List[view bytes]) -> view bytes from parts:\n    return parts[0] if len(parts) > 0 else \"\"\n\n"
	for name, c := range map[string]struct{ code, says string }{
		"the list changes": {"fn f() -> bytes:\n    mut parts: List[bytes] = [\"abc\".bytes.clone()]\n    one = first(parts)\n    parts.clear()\n    return one.clone()\n", "looks into memory that was changed at line 7"},
		"the list ends":    {"fn f() -> view bytes:\n    parts: List[bytes] = [\"abc\".bytes.clone()]\n    return first(parts)\n", "returns a view of parts, whose memory is freed here"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if d := check(t, map[string]string{"a.sa": first + c.code}).Diagnostics; len(d) == 0 || !strings.Contains(d[0].Error(), c.says) {
				t.Errorf("%v, not %s", d, c.says)
			}
		})
	}
}

func TestViewsAreKeys(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `type Name(text: string) implements Clone

impl run(n: int) -> bytes:
    text: string = "a b a c a"
    words = text.words()
    mut counts: Map[view string, int] = Map.new()
    mut seen: Set[view string] = Set.new()
    for word in words:
        counts.put(word, min(counts.getOr(word, 0), 1000) + 1)
        _ = seen.add(word)
    names = [Name("x"), Name("y"), Name("x")]
    mut places: Map[view Name, int] = Map.new()
    for i, name in names:
        places.put(name, i)
    _ = counts.remove("b")
    mut out: string = ""
    for word, count in counts:
        out.append(f"{word}{count} ")
    for name, i in places:
        out.append(f"{name.text}{i} ")
    return f"{out}{seen.len()}"
`, "a3 c1 x2 y1 3")
}

func TestLargeNumbersInText(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `impl run(n: int) -> bytes:
    big: u64 = 0xffffffffffffffff
    least = -9223372036854775807 - 1
    text: string = f"{big} {least}"
    raw: bytes = f" {big} {big // 3} {n}"
    return f"{text}{raw}"
`, "18446744073709551615 -9223372036854775808 18446744073709551615 6148914691236517205 7")
}
