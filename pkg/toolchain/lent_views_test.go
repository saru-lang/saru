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

// [spec: lists/of-views]
func TestListsOfViewsMadeWithFor(t *testing.T) {
	t.Parallel()
	const spec = `type Name(text: string, tags: List[string]) implements Clone

type Problem = Empty

fn textsOf(names: List[Name]) -> Result[List[string], Problem]:
    if len(names) == 0:
        return Err(Empty)
    return Ok([m.text for m in names])

fn longOnes(names: List[Name], least: int) -> Option[List[Name]]:
    return Some([m for m in names if m.text.countBytes() >= least])

fn firstTags(names: List[Name], n: int) -> List[string]:
    require 0 <= n <= len(names) and all(len(m.tags) > 0 for m in names)
    return [names[i].tags[0] for i in range(n)]

fn trimmed(parts: List[string]) -> List[bytes]:
    return [part.bytes.trim() for part in parts if part != ""]

fn tagsOf(names: List[Name]) -> List[List[string]]:
    return [m.tags for m in names]

fn run(n: int) -> bytes:
    ensure true
`
	runsAlike(t, spec, `impl textsOf(names: List[Name]) -> Result[List[view string], Problem]:
    if len(names) == 0:
        return Err(Empty)
    return Ok([m.text for m in names])

impl longOnes(names: List[Name], least: int) -> Option[List[view Name]]:
    return Some([m for m in names if m.text.countBytes() >= least])

impl firstTags(names: List[Name], n: int) -> List[view string]:
    return [names[i].tags[0] for i in range(n)]

impl trimmed(parts: List[string]) -> List[view bytes]:
    kept: List[view bytes] = [part.bytes.trim() for part in parts if part != ""]
    return kept

impl tagsOf(names: List[Name]) -> List[List[view string]]:
    return [[tag for tag in m.tags] for m in names]

fn made(n: int) -> List[Name]:
    return [Name("one", ["a", " b "]), Name("three", ["c"]), Name("", ["d", ""])]

fn shown(parts: List[view string]) -> string:
    mut out: string = ""
    for part in parts:
        out.append(f"<{part}>")
    return out

impl run(n: int) -> bytes:
    names = made(n)
    mut out: string = ""
    texts = textsOf(names)
    if texts is Ok:
        out.append(shown(texts.value))
    long = longOnes(names, 4)
    if long is Some:
        out.append(shown([m.text for m in long.value]))
    if len(names) == 3 and all(len(m.tags) > 0 for m in names):
        out.append(shown(firstTags(names, 2)))
        for part in trimmed(names[0].tags):
            out.append(f"{part.quote()}")
    for tags in tagsOf(names):
        out.append(shown(tags))
    out.append(shown([m.text for m in made(n) if m.text != "one"]))
    mut last: List[view string] = []
    for _ in range(3):
        last = [m.text if m.text != "" else "none" for m in names]
    out.append(shown(last))
    return out
`, `<one><three><><three><a><c>"a""b"<a>< b ><c><d><><three><><one><three><none>`)
}

// [spec: lists/of-views]
func TestListsOfViewsEndWithWhatTheyShow(t *testing.T) {
	t.Parallel()
	const names = "type Name(text: string) implements Clone\n\nfn made() -> List[Name]:\n    return [Name(\"a\"), Name(\"b\")]\n\n"
	for name, c := range map[string]struct{ code, says string }{
		"a list of the function":  {"fn f() -> List[view string]:\n    names = made()\n    return [m.text for m in names]\n", "returns views of names, whose memory is freed here; give a List[string] with a copy of each"},
		"within a result":         {"fn f() -> Option[List[view string]]:\n    names = made()\n    return Some([m.text for m in names if m.text != \"\"])\n", "returns a view of names, whose memory is freed here"},
		"a list that it is given": {"fn f(move names: List[Name]) -> List[view Name]:\n    return [m for m in names]\n", "returns views of names, whose memory is freed here"},
		"a list made in place":    {"fn f() -> List[view string]:\n    return [m.text for m in made()]\n", "returns views of a value made here, whose memory is freed here"},
		"by their places":         {"fn f() -> List[view string]:\n    names = made()\n    return [names[i].text for i in range(len(names))]\n", "returns views of names, whose memory is freed here"},
		"another parameter":       {"fn f(xs: List[Name], ys: List[Name]) -> List[view string] from ys:\n    return [m.text for m in xs]\n", "returns a view of xs, which f does not say"},
		"a list that changes":     {"fn f() -> int:\n    mut names = made()\n    texts: List[view string] = [m.text for m in names]\n    names.push(Name(\"c\"))\n    return len(texts)\n", "texts looks into memory that was changed at line 9"},
		"a list that moves":       {"fn f(move names: List[Name]) -> int:\n    texts: List[view string] = [m.text for m in names]\n    other = names\n    return len(texts) + len(other)\n", "texts looks into memory that was moved away at line 8"},
		"a list of one round":     {"fn f() -> int:\n    mut last: List[view string] = []\n    for _ in range(3):\n        names = made()\n        last = [m.text for m in names]\n    return len(last)\n", "last looks into memory that was freed at line 8"},
		"a value of each round":   {"fn f(xs: List[Name]) -> int:\n    texts: List[view string] = [m.text.toLowerAscii() for m in xs]\n    return len(texts)\n", "m.text.toLowerAscii() makes a value that ends with its round, so no view of it can stay"},
		"a changed view of views": {"fn f() -> int:\n    mut names = made()\n    texts: List[view string] = [m.text for m in names]\n    again: List[view string] = [text for text in texts]\n    names.clear()\n    return len(again)\n", "again looks into memory that was changed at line 10"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": names + c.code})
			if len(r.Diagnostics) == 0 && len(r.NotCode) == 1 {
				r.Diagnostics = append(r.Diagnostics, r.NotCode[0].Why)
			}
			if d := r.Diagnostics; len(d) == 0 || !strings.Contains(d[0].Error(), c.says) {
				t.Errorf("%v, not %s", d, c.says)
			}
		})
	}
}
