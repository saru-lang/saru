package toolchain

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"
	"unicode/utf8"
)

// A string is text and says so by its type: what it is made from is valid, its
// characters come in turn, and its bytes stand where bytes are wanted.
//
// [spec: strings/a-literal-follows-its-place]
// [spec: strings/characters-in-turn]
func TestStrings(t *testing.T) {
	t.Parallel()
	const spec = `
type Person(name: string, initial: char, tags: List[string])
type Named[T](name: string, of: T)

const greeting = "héllo"
const marks: string = "é漢"
const head: bytes = "\xff\x00"

fn commas(s: string, n: int) -> int:
    decreases n
    if n <= 0 or n > len(s.chars()):
        return 0
    return commas(s, n - 1) + (1 if s.chars()[n - 1] == ',' else 0)
fn countCommas(s: string) -> int:
    return commas(s, len(s.chars()))
fn width(b: bytes) -> int:
    return len(b)
fn greet(p: Person, n: int) -> string:
    return f"{greeting} {p.name} {n}"
fn raw(b: bytes, s: string) -> bytes:
    return f"{b}:{s}"
fn hasWide(s: string) -> bool:
    return any(c.countBytes() > 1 for c in s.chars())
fn first(s: string) -> Option[char]:
    return Some(s.chars()[0]) if len(s.chars()) > 0 else None
fn run(n: int) -> bytes:
    require n == 7
    ensure true
law joins(a: string, b: string):
    ensure (a + b).bytes == a.bytes + b.bytes and width(a) == a.countBytes()
law ofBytes(b: bytes):
    ensure string.from(b) is None or string.from(b).value.bytes == b
law bytesOfLiterals():
    ensure width(greeting) == 6 and greeting == "h" + "éllo" and "a" + " ".trim() == "a"
`
	const code = `proof joins(a: string, b: string):
    pass
proof ofBytes(b: bytes):
    pass
proof bytesOfLiterals():
    pass
impl countCommas(s: string) -> int:
    mut n = 0
    for i, c in s:
        invariant n == commas(s, i) and 0 <= n <= i
        if c != ',':
            continue
        n += 1
    return n
impl first(s: string) -> Option[char]:
    for i, c in s:
        invariant i == 0
        if i == 0:
            return Some(c)
    return None
impl greet(p: Person, n: int) -> string:
    return f"{greeting} {p.name} {n}"
impl raw(b: bytes, s: string) -> bytes:
    return f"{b}:{s}"
fn shown[T](x: Named[T]) -> string:
    return x.name.clone()
fn kind(s: string) -> int:
    return match s:
        case "a": 1
        case "é": 2
        case _: 3
fn letter(c: char) -> int:
    match c:
        case 'a' | 'é': return 1
        case _: return 0
fn sizes(xs: List[string]) -> int:
    mut n = 0
    for x in xs:
        invariant 0 <= n <= 1000000
        if width(x) < 1000 and n < 1000:
            n += width(x)
    return n
fn each(xs: List[string], f: fn(string) -> int) -> List[int]:
    return [f(x) for x in xs]
impl run(n: int) -> bytes:
    mut out: bytes = []
    x = "a,é,漢😀"
    mut p = Person("Zoë", 'é', ["b", x.clone()])
    p.tags.push("c")
    out.append(f"{countCommas(x)} {width(x)} {x.countChars()} {len(x.chars())} {hasWide(x)} {hasWide("abc")}\n")
    out.append(greet(p, n))
    out.append(f"\n{shown(Named(marks.clone(), 1))} {kind("é")}{kind("a")}{kind(x)}{letter('é')}{letter('b')} {sizes(p.tags)} {len(each(p.tags, fn(s) = width(s)))}\n")
    out.append(raw(head[1:], "é")[1:])
    mut line: string = "<"
    for c in x:
        if c == ',':
            continue
        if c == '😀':
            break
        line.push(c)
        line.append("|")
    line.appendInt(-n)
    line.append(f"{n}")
    if line.countBytes() > 0 and 'é' > 'a':
        line.append(f"{x}" + "")
    out.append(f"\n{line}\n")
    joined = "ab" + "é"
    if first("é1") == Some('é') and first("") is None and 'a' < 'é' and "a" < "é" and joined == "abé" and x != "a":
        out.append("alike\n")
    bad: bytes = "a\xc3"
    none = string.from(bad)
    good = string.from("ok")
    if good == Some("ok") and none is None and char.from(0xd800) is None and not x == out[:0] and not out[:0] == x:
        out.append("checked\n")
    return out
`
	runsAlike(t, spec, code, "2 12 6 6 true false\nhéllo Zoë 7\né漢 21310 14 3\n:é\n<a|é|漢|-77a,é,漢😀\nalike\nchecked\n")
}

// A text after in, or in all and any, is its bytes, in code as in a promise.
func TestTextsAreListsOfBytes(t *testing.T) {
	t.Parallel()
	spec := `const ends: List[bytes] = [[1, 0], [2, 0]]
fn isMark(byte: int) -> bool:
    require 0 <= byte < 256
    return byte in ",;"
fn isPlain(byte: int) -> bool:
    require 0 <= byte < 256
    return byte not in "\"\\é" and all(b != byte + 1 for b in "az")
fn count(text: bytes) -> n: int:
    ensure 0 <= n <= len(text)
fn run(n: int) -> bytes:
    ensure true
`
	code := `const spaces = " \t"
impl isMark(byte: int) -> bool:
    return byte in ",;"
impl isPlain(byte: int) -> bool:
    return byte not in "\"\\é" and all(b != byte + 1 for b in "az")
impl count(text: bytes) -> int:
    mut n = 0
    for i, byte in text:
        invariant 0 <= n <= i
        if byte in "xyz" or byte in spaces and n < 100 or any(b == byte for b in "\xff"):
            n += 1
    return n
impl run(n: int) -> bytes:
    mut out: bytes = []
    some: bytes = ",;.y\"\xc3\xa9e"
    for byte in some:
        out.push('m' if isMark(byte) else '-')
        out.push('p' if isPlain(byte) else '-')
    if out in ends or out[:0] in ends:
        out.clear()
    int.appendTo(mut out, count("a b\tc x\xff!"))
    return out
`
	runsAlike(t, spec, code, "mpmp-p---------p5")
	refusals(t, []refusal{
		{"its bytes have, as in b: bytes = s", "fn f(b: int) -> bool:\n    x = \"abc\"\n    return b in x\n"},
		{"its bytes have, as in b: bytes = s", "fn f(b: int, x: string) -> bool:\n    ensure result == (b in x)\n    return true\n"},
		{"expected int, found string", "fn f(x: string) -> bool:\n    return x in \"abc\"\n"},
	})
}

// There is no way to a string whose bytes are not valid, or to take a string and
// bytes for each other within another type.
//
// [spec: strings/no-way-around]
func TestWaysAroundStrings(t *testing.T) {
	t.Parallel()
	refusals(t, []refusal{
		{"a string has no positions", "fn f(s: string) -> int:\n    return s[0]\n"},
		{"a string has no positions", "fn f(s: string) -> int:\n    x = s[0:1]\n    return len(x)\n"},
		{"a string has no", "fn f(s: string) -> int:\n    return len(s)\n"},
		{"a string has no positions", "fn f(s: string) -> int:\n    ensure result == len(s)\n    return 0\n"},
		{"a string has no positions", "fn f(s: string, i: int) -> int:\n    ensure s[i] == 0 or true\n    return 0\n"},
		{"expected string, found", "fn g(s: string) -> int:\n    return s.countBytes()\nfn f(b: bytes) -> int:\n    return g(b)\n"},
		{"expected string, found", "fn f(b: bytes) -> string:\n    return b.clone()\n"},
		{"expected string, found", "fn f(b: bytes) -> string:\n    return b[:1].clone()\n"},
		{"expected List[bytes], found List[string]", "fn g(xs: List[bytes]) -> int:\n    return len(xs)\nfn f(xs: List[string]) -> int:\n    return g(xs)\n"},
		{"expected List[string], found List[bytes]", "fn g(xs: List[string]) -> int:\n    return len(xs)\nfn f(xs: List[bytes]) -> int:\n    return g(xs)\n"},
		{"found List[string]", "type Names = List[string]\nfn g(xs: List[bytes]) -> int:\n    return len(xs)\nfn f(xs: Names) -> int:\n    return g(xs)\n"},
		{"found Option[string]", "fn g(x: Option[bytes]) -> int:\n    return 0 if x is None else 1\nfn f(x: Option[string]) -> int:\n    return g(x)\n"},
		{"found Option[bytes]", "fn g(x: Option[string]) -> int:\n    return 0 if x is None else 1\nfn f(x: Option[bytes]) -> int:\n    return g(x)\n"},
		{"found Box[string]", "type Box[T](x: T)\nfn g(x: Box[bytes]) -> int:\n    return len(x.x)\nfn f(x: Box[string]) -> int:\n    return g(x)\n"},
		{"found List[Option[bytes]]", "fn g(x: List[Option[string]]) -> int:\n    return len(x)\nfn f(x: List[Option[bytes]]) -> int:\n    return g(x)\n"},
		{"changes through its methods", "fn f():\n    mut s: string = \"a\"\n    s.bytes.push(255)\n"},
		{"changes through its methods", "fn f():\n    mut s: string = \"a\"\n    s.bytes = []\n"},
		{"expected bytes, found string", "fn g(mut b: bytes):\n    b.push(255)\nfn f():\n    mut s: string = \"a\"\n    g(mut s)\n"},
		{"only for reading", "fn f():\n    mut s: string = \"a\"\n    mut b: view bytes = s\n    b[0] = 255\n"},
		{"looks into memory that was changed", "fn f() -> int:\n    mut s: string = \"a\"\n    b: view bytes = s\n    s.append(\"b\")\n    return len(b)\n"},
		{"not valid UTF-8", "fn f() -> string:\n    return \"a\\xff\"\n"},
		{"not valid UTF-8", "fn f():\n    x = \"a\\xff\"\n    assert x == x\n"},
		{"not valid UTF-8", "const x: string = \"\\xc3\"\nfn f() -> string:\n    return x.clone()\n"},
		{"not valid UTF-8", "fn f(n: int) -> string:\n    return f\"\\xff{n}\"\n"},
		{"this is bytes, which may be no text", "fn f(b: bytes) -> string:\n    return f\"{b}\"\n"},
		{"expected string, found bytes", "const x: bytes = \"a\"\nfn f() -> string:\n    return x.clone()\n"},
		{"more than one byte", "fn f() -> int:\n    return 'é'\n"},
		{"more than one byte", "fn f() -> bytes:\n    return ['é']\n"},
		{"holds one character", "fn f() -> char:\n    return 'ab'\n"},
		{"expected char, found int", "fn f(n: int) -> char:\n    return n\n"},
		{"expected an expression", "fn f(b: bytes) -> string:\n    return string(b.clone())\n"},
		{"expected an expression", "fn f(n: int) -> char:\n    return char(n)\n"},
		{"expected a name", "fn string(n: int) -> int:\n    return n\n"},
		{"expected a name", "fn f(char: int) -> int:\n    return char\n"},
		// A method is found by the type, so a string has none of those of bytes.
		{"does not declare string.weight", "interface Sized:\n    fn weight(self) -> int\ntype A(n: int) implements Sized:\n    fn weight(self) -> int:\n        return self.n\nfn f(s: string) -> int:\n    return s.weight()\n"},
		{"does not implement", "interface Sized:\n    fn weight(self) -> int\nfn g[T: Sized](x: T) -> int:\n    return x.weight()\nfn f(s: string) -> int:\n    return g(s)\n"},
		{"expected fn(string) -> int", "type Kept(f: fn(string) -> int)\nfn h(b: bytes) -> int:\n    return len(b)\nfn f() -> Kept:\n    g: fn(bytes) -> int = h\n    return Kept(g)\n"},
		{"expected fn(bytes) -> int", "type Kept(f: fn(bytes) -> int)\nfn h(s: string) -> int:\n    return s.countBytes()\nfn f() -> Kept:\n    g: fn(string) -> int = h\n    return Kept(g)\n"},
	})
}

// Whoever makes a string shows that its bytes are valid, also within the library.
func TestStringsAreProvedValid(t *testing.T) {
	t.Parallel()
	accepted(t, map[string]string{"spec.sa": `
fn joined(a: string, b: string, n: int) -> string:
    ensure result.bytes == a.bytes + b.bytes and string.isText(result)
`, "a.sa": `
impl joined(a: string, b: string, n: int) -> string:
    s = a + b
    assert string.isText(s)
    return s
`})
	unproved := func(spec, code string) {
		t.Helper()
		if d := check(t, map[string]string{"spec.sa": spec, "a.sa": code}).Diagnostics; len(d) == 0 || d[0].Code != "unproved" {
			t.Errorf("%v", d)
		}
	}
	unproved("law every(b: bytes):\n    ensure string.isText(b)\n", "proof every(b: bytes):\n    pass\n")
	unproved("law same(a: string, b: string):\n    ensure a == b\n", "proof same(a: string, b: string):\n    pass\n")
	unproved("fn f(b: bytes) -> string:\n    ensure result.bytes == b\n", "impl f(b: bytes) -> string:\n    match string.from(b.clone()):\n        case Some(s): return s\n        case None: return \"\"\n")
}

// Random programs join, take apart and compare random strings, with characters of 1
// to 4 bytes, and give what Go gives.
func TestRandomStrings(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewSource(7))
	const letters = "ab,\x00\x7f\u0080é߿ࠀ漢\ud7ff\ue000\uffff\U00010000😀\U0010ffff"
	pool := []rune(letters)
	quoted := func(s string) string {
		var b strings.Builder
		for _, c := range []byte(s) {
			fmt.Fprintf(&b, "\\x%02x", c)
		}
		return "\"" + b.String() + "\""
	}
	var code, want strings.Builder
	const functions = 4 // each with texts of its own, since a check spends so much on one
	code.WriteString("impl run(n: int) -> bytes:\n    mut out: bytes = []\n")
	for i := range functions {
		fmt.Fprintf(&code, "    texts%d(n, mut out)\n", i)
	}
	code.WriteString("    return out\n")
	var names, values []string
	for i := range 40 {
		if i%(40/functions) == 0 {
			fmt.Fprintf(&code, "\nfn texts%d(n: int, mut out: bytes):\n    require n == 7\n", i*functions/40)
			names, values = nil, nil
		}
		var s []rune
		for range r.Intn(6) {
			s = append(s, pool[r.Intn(len(pool))])
		}
		text := string(s)
		name := fmt.Sprintf("s%d", i)
		if k := len(names); k < 2 || r.Intn(3) == 0 {
			fmt.Fprintf(&code, "    %s: string = %s\n", name, quoted(text))
		} else {
			a, b := r.Intn(k), r.Intn(k)
			switch r.Intn(3) {
			case 0:
				fmt.Fprintf(&code, "    %s = %s + %s\n", name, names[a], names[b])
				text = values[a] + values[b]
			case 1:
				fmt.Fprintf(&code, "    %s = f\"{%s}-{n}{%s}\"\n", name, names[a], names[b])
				text = values[a] + "-7" + values[b]
			default: // every second character
				fmt.Fprintf(&code, "    mut m%d: string = %s\n    for i, c in %s:\n        if i %% 2 == 0:\n            m%d.push(c)\n    %s = m%d.clone()\n", i, quoted(text), names[a], i, name, i)
				for n, c := range []rune(values[a]) {
					if n%2 == 0 {
						text += string(c)
					}
				}
			}
			fmt.Fprintf(&code, "    out.append(f\"{%s < %s}{%s == %s} \")\n", names[a], name, name, names[b])
			fmt.Fprintf(&want, "%v%v ", values[a] < text, text == values[b])
		}
		if len(text) > 200 {
			t.Fatal("the texts grow too long")
		}
		fmt.Fprintf(&code, "    out.append(f\"{%s.countBytes()} {%s.countChars()} \")\n    for c in %s:\n        out.append(f\"{c.code} \")\n    out.append(\"\\n\")\n", name, name, name)
		fmt.Fprintf(&want, "%d %d ", len(text), utf8.RuneCountInString(text))
		for _, c := range text {
			fmt.Fprintf(&want, "%d ", c)
		}
		want.WriteString("\n")
		names, values = append(names, name), append(values, text)
	}
	runsAlike(t, "fn run(n: int) -> bytes:\n    require n == 7\n    ensure true\n", code.String(), want.String())
}
