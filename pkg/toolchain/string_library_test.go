package toolchain

import (
	"testing"
)

// What the library does with strings gives strings, by their type.
//
// [spec: strings/operations-give-strings]
func TestOperationsOfStrings(t *testing.T) {
	t.Parallel()
	const spec = `use std::map
use std::strconv
use std::time

type Money(cents: int) implements strconv.Written:
    fn text(self) -> string:
        return f"{self.cents}¢"
fn run(n: int) -> bytes:
    require n == 7
    ensure true
law splits(s: string):
    ensure string.join(s.split("é"), "é") == s
law writes(d: time.Duration, c: char):
    ensure f"{d}" == d.text() and f"{c}{true}" == c.text() + "true"
`
	const code = `use std::map
use std::strconv
use std::time

proof splits(s: string):
    string.splitComesBack(s, "é")
proof writes(d: time.Duration, c: char):
    pass
fn both[T: strconv.Written](a: T, b: T) -> string:
    return f"{a}/{b}"
impl run(n: int) -> bytes:
    mut out: string = ""
    s = "  Añb,é,漢,,😀 \n"
    x = s.trim()
    for i, p in x.split(","):
        out.append(f"{i}<{p}>")
    out.append("\n")
    none = x.cut("zz")
    if none is None:
        match x.cut(",é"):
            case Some(c): out.append(f"{c.before}|{c.after}\n")
            case None: pass
    out.append(f"{x.replace(",", "é")} {x.replace("漢", "")} {x.toUpper()} {x.toLower()}\n")
    out.append(f"{x.trimPrefix("Añ")} {x.trimSuffix("😀")} {x.trimPrefix("b")}\n")
    out.append(f"{string.join(["a", "é"], "漢")} {len("".split(","))} {len(",".split(","))}\n")
    c: char = 'é'
    out.append(f"{Money(5)} {c} {true} {3 * time.second} {both(c, 'x')} {both("a", "b")}\n")
    mut counts = map.Map[string, int].new()
    for word in "é a é 漢 a é".split(" "):
        counts.put(word.clone(), word.countBytes())
    out.append(f"{counts.len()} {counts.get("é", 0)} {counts.get("漢", 0)} {counts.get("b", -1)}\n")
    return out
`
	runsAlike(t, spec, code, "0<Añb>1<é>2<漢>3<>4<😀>\n"+
		"Añb|,漢,,😀\n"+
		"Añbééé漢éé😀 Añb,é,,,😀 AñB,é,漢,,😀 añb,é,漢,,😀\n"+
		"b,é,漢,,😀 Añb,é,漢,, Añb,é,漢,,😀\n"+
		"a漢é 1 2\n"+
		"5¢ é true 3s é/x a/b\n"+
		"3 2 3 -1\n")
	refusals(t, []refusal{
		{"does not implement", "use std::strconv\n\nfn g[T: strconv.Written](x: T) -> string:\n    return x.text()\nfn f(b: bytes) -> string:\n    return g(b)\n"},
		{"does not declare joinTexts", "lemma f(a: bytes, b: bytes):\n    require string.isText(a) and string.isText(b)\n    ensure true\n    string.joinTexts(a, b)\n"},
	})
}

// A string in a type that goes to a format is valid when it comes back, and what
// is no text is refused.
//
// [spec: strings/in-the-formats]
func TestStringsInFormats(t *testing.T) {
	t.Parallel()
	const spec = `use std::database::sql
use std::encoding::json
use std::encoding::xml
use std::flag
use std::fmt

type Pet(name: string, tags: List[string], nick: Option[string]) implements json.Coded, xml.Coded, fmt.Shown
type Row(id: int, name: string) implements sql.Coded
type Flags(name: string) implements flag.Coded
type Page[T: json.Coded](items: List[T]) implements json.Coded
type Pages(of: Page[string]) implements json.Coded
fn run(n: int) -> bytes:
    require n == 7
    ensure true
law comesBack(p: Pet):
    require p.keepsJson()
    ensure Pet.ofJson(p.toJson()) == Ok(p)
law listsComeBack(xs: List[string]):
    require xs.keepsJson() and json.isSound(xs.toJson(), json.deepest)
    ensure json.decode[List[string]](json.write(xs.toJson())) == Ok(xs)
`
	const code = `use std::encoding::json
use std::encoding::xml
use std::fmt

proof comesBack(p: Pet):
    p.jsonComesBack()
proof listsComeBack(xs: List[string]):
    json.isDecoded(xs)
impl run(n: int) -> bytes:
    p = Pet("Zoë", ["é", "\"漢\""], Some("z"))
    s = json.encode(p)
    mut out: bytes = f"{s}\n{fmt.show(p)}\n"
    if json.decode[Pet](s) == Ok(p):
        out.append("same\n")
    names = json.encode(["a", "é"])
    out.append(f"{names} {json.encode("é")} {json.encode(Pages(Page(["b"])))}\n")
    bad: bytes = "[\"a\", \"\xff\"]"
    match json.decode[List[string]](bad):
        case Ok(_): out.append("taken\n")
        case Err(why): out.append(f"{json.shown(why)}\n")
    match json.decode[Pet]("{\"name\": \"\xc3\", \"tags\": []}"):
        case Ok(_): out.append("taken\n")
        case Err(why): out.append(f"{json.shown(why)}\n")
    return out
`
	runsAlike(t, spec, code, "{\"name\":\"Zoë\",\"tags\":[\"é\",\"\\\"漢\\\"\"],\"nick\":\"z\"}\n"+
		"Pet(name: \"Zoë\", tags: [\"é\", \"\\\"漢\\\"\"], nick: \"z\")\nsame\n"+
		"[\"a\",\"é\"] \"é\" {\"of\":{\"items\":[\"b\"]}}\nat 6: [1] is not a text\nat 9: name is not a text\n")
}
