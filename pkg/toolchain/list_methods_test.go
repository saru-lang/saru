package toolchain

import (
	"strings"
	"testing"
)

// Methods of a list read alike in promises and code, for bytes as for any other list, and
// what code gives is what the promises say. Code for any T gives the same for u8.
//
// [spec: lists/methods-without-a-use-line]
func TestMethodsOfLists(t *testing.T) {
	t.Parallel()
	runsAlike(t, `fn run(n: int) -> bytes:
    ensure true

type Person(name: string, age: int) implements Clone

fn grown(people: List[Person], least: int) -> List[string]:
    return people.filter(fn(p) = p.age >= least).sortBy(fn(p) = p.age).map(fn(p) = p.name)

fn place[T](xs: List[T], x: T) -> Option[int]:
    ensure (result is Some) == (x in xs)
    ensure result == xs.index(x)

fn turned[T](xs: List[T]) -> List[T]:
    return xs.reverse()

fn sorted(b: bytes) -> bytes:
    return b.sort()

law stillThere(b: bytes, c: int):
    require c in b
    ensure c in sorted(b) and sorted(b).isSorted()
`, `impl grown(people: List[Person], least: int) -> List[string]:
    mut chosen = people.filter(fn(p) = p.age >= least)
    chosen.sortBy(fn(p) = p.age)
    return chosen.map(fn(p) = p.name)

impl place[T](xs: List[T], x: T) -> Option[int]:
    return xs.index(x)

impl turned[T](mut xs: List[T]):
    xs.reverse()

impl sorted(mut b: bytes):
    b.sort()

proof stillThere(b: bytes, c: int):
    List.sortHas(b, c)
    List.sortIsSorted(b)

impl run(n: int) -> bytes:
    mut b: bytes = "hello"
    at: u8 = 'l'
    mut out: string = f"{place(b, at) == Some(2)} {place([7, 8], 8) == Some(1)}"
    turned(mut b)
    out.append(f" {b == "olleh"}")
    sorted(mut b)
    out.append(f" {b == "ehllo"} {b.isSorted()} {b.max()}")
    b.removeRange(1, 3)
    b.insert(0, '!')
    out.append(f" {b == "!elo"}")
    for name in grown([Person("ann", 30), Person("bob", 8), Person("cy", 20)], 18):
        out.append(f" {name}")
    return out
`, "true true true true true 111 true cy ann")
}

// A string and its bytes answer alike, and letters that only look alike, as the sign for
// kelvin and a K, stay apart where a protocol compares names.
//
// [spec: strings/questions-about-a-text]
func TestMethodsOfBytes(t *testing.T) {
	t.Parallel()
	const spec = `fn run(n: int) -> bytes:
    ensure true

law alike(s: string, part: string):
    ensure s.contains(part) == s.bytes.contains(part)
    ensure s.isSameIgnoringAsciiCase(part) == s.bytes.isSameIgnoringAsciiCase(part)
    ensure s.toLowerAscii().bytes == s.bytes.toLowerAscii()

law found(b: bytes):
    ensure b.find(", ") is None or b.hasAt(", ", b.find(", ").value)
    ensure b.trim().isTrimmed(" ") or b.trim() != b.trim(" ")

fn named(line: bytes, name: bytes) -> Option[bytes.Cut]:
    parts = try line.cut(":")
    return Some(parts) if parts.before.isSameIgnoringAsciiCase(name) else None

fn first(b: bytes, c: int) -> at: Option[int]:
    require 0 <= c < 256
    ensure at == b.index(c)
`
	const code = `proof alike(s: string, part: string):
    pass

proof found(b: bytes):
    bytes.findAt(b, ", ")
    bytes.trimIsTrimmed(b, " ")

impl named(line: bytes, name: bytes) -> Option[bytes.Cut] from line:
    parts = try line.cut(":")
    if parts.before.isSameIgnoringAsciiCase(name):
        return Some(parts)
    return None

impl first(b: bytes, c: u8) -> Option[int]:
    return b.index(c)

impl run(n: int) -> bytes:
    s = " Straße K, KELVIN\r\n\nend"
    mut out: string = f"{s.contains("K,")} {s.startsWith("Str")} {s.trim().endsWith("END")} {s.countOf("K")}"
    out.append(f" {"HOST".isSameIgnoringAsciiCase("host")} {"K".isSameIgnoringAsciiCase("k")} {"É".toLowerAscii()}")
    for w in s.words():
        out.append(f" <{w}>")
    for line in s.lines():
        out.append(f" [{line}]")
    b: view bytes = s
    out.append(f" {b.find("K") == Some(9)} {b.find("zz") is None} {first(b, 'S') == Some(1)}")
    match named("HoSt: a", "host"):
        case Some(c): out.append(f" {c.after.trim() == "a"} {bytes.isSpace(c.after[0])}")
        case None: pass
    mut long: bytes = "abc".bytes.clone()
    while len(long) < 1000:
        invariant len(long) <= 1003
        decreases 1003 - len(long)
        long.append("abc")
    long.append("xyz")
    out.append(f" {first(long, 'z') == Some(len(long) - 1)} {first(long, '!') is None} {long.replace("abc", "") == "xyz"}")
    return out
`
	runsAlike(t, spec, code, "true false false 2 true false É <Straße> <K,> <KELVIN> <end> [ Straße K, KELVIN] [] [end] true true true true true true true true")
	refusals(t, []refusal{
		{"a string has no method find; its bytes have", "fn f(s: string) -> bool:\n    return s.find(\"a\") is None\n"},
		{"write b.contains(\"a\")", "fn f(b: bytes) -> bool:\n    return bytes.contains(b, \"a\")\n"},
		{"there is no fn named bytes.toLower", "fn f(b: bytes) -> bytes:\n    return b.toLower()\n"},
		{"cannot prove", "lemma f(b: bytes):\n    ensure b.toLowerAscii() == b\n    pass\n"},
	})
}

// Without Ascii in its name, a method knows the letters of all of Unicode.
//
// [spec: strings/letters-of-all-kinds]
func TestLettersOfAllKinds(t *testing.T) {
	t.Parallel()
	runsAlike(t, `fn run(n: int) -> bytes:
    ensure true

law steady(s: string, t: string):
    require s == t
    ensure s.toLower() == t.toLower()

fn shout(s: string) -> string:
    ensure true
`, `proof steady(s: string, t: string):
    pass

impl shout(s: string) -> string:
    mut out: string = ""
    for c in s:
        out.push(c.toUpper() if c.isLetter() else c)
    return out

impl run(n: int) -> bytes:
    s = "ÉΣ a1"
    k = "K"
    mut out: string = f"{s.toLower()} {s.toLowerAscii()} {s.toUpper()} {shout("éa1")}"
    out.append(f" {k.isSameIgnoringCase("k")} {k.isSameIgnoringAsciiCase("k")}")
    match char.from(0xe9):
        case Some(c): out.append(f" {c} {c.toUpper()} {c.isLetter()} {c.isDigit()}")
        case None: pass
    match string.from("a\xff"):
        case Some(t): out.append(t)
        case None: out.append(" none")
    return out
`, "éσ a1 ÉΣ a1 ÉΣ A1 ÉA1 true false é É true false none")
	refusals(t, []refusal{
		{"isLetter", "fn f(s: string) -> bool:\n    return s.isLetter()\n"},
		{"empty", "fn f(s: string) -> string:\n    return string.empty()\n"},
		{"cannot prove", "lemma f(b: bytes):\n    ensure string.isText(b)\n    pass\n"},
	})
}

// What int.parse means does not change because some type has a method of that name, so what
// is made of it can stand in promises.
func TestHomesBesideMethodsOfTheirNames(t *testing.T) {
	t.Parallel()
	const spec = `type Reader(at: int):
    fn parse(mut self, s: bytes):
        ensure self.at == 1

fn f(s: bytes) -> bool:
    ensure result == (int.parse(s) is Ok)
`
	const code = `impl Reader:
    impl parse(mut self, s: bytes):
        self.at = 1

impl f(s: bytes) -> bool:
    return isNumber(s)

fn isNumber(s: bytes) -> bool:
    ensure result == isSame(s)
    return int.parse(s) is Ok

fn isSame(s: bytes) -> bool:
    return int.parse(s) is Ok
`
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": code}); !r.OK {
		t.Error(r.Diagnostics)
	}
	wrong := strings.Replace(code, "    return int.parse(s) is Ok\n\nfn isSame", "    return int.parse(s) is Err\n\nfn isSame", 1)
	if r := check(t, map[string]string{"spec.sa": spec, "a.sa": wrong}); r.OK {
		t.Error("what gives the opposite was proved")
	}
}
