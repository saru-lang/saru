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
    out.append(f"{x.replace(",", "é")} {x.replace("漢", "")} {x.toUpperAscii()} {x.toLowerAscii()}\n")
    out.append(f"{x.trimPrefix("Añ")} {x.trimSuffix("😀")} {x.trimPrefix("b")}\n")
    out.append(f"{string.join(["a", "é"], "漢")} {len("".split(","))} {len(",".split(","))}\n")
    c: char = 'é'
    out.append(f"{Money(5)} {c} {true} {3 * time.second} {both(c, 'x')} {both("a", "b")}\n")
    mut counts = Map[string, int].new()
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
    require p.isKeptInJson()
    ensure Pet.fromJson(p.toJson()) == Ok(p)
law listsComeBack(xs: List[string]):
    require xs.isKeptInJson() and xs.toJson().isValid(json.deepest)
    ensure json.decode[List[string]](xs.toJson().text()) == Ok(xs)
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
        case Err(why): out.append(f"{why.text()}\n")
    match json.decode[Pet]("{\"name\": \"\xc3\", \"tags\": []}"):
        case Ok(_): out.append("taken\n")
        case Err(why): out.append(f"{why.text()}\n")
    return out
`
	runsAlike(t, spec, code, "{\"name\":\"Zoë\",\"tags\":[\"é\",\"\\\"漢\\\"\"],\"nick\":\"z\"}\n"+
		"Pet(name: \"Zoë\", tags: [\"é\", \"\\\"漢\\\"\"], nick: \"z\")\nsame\n"+
		"[\"a\",\"é\"] \"é\" {\"of\":{\"items\":[\"b\"]}}\nat 6: this is no JSON\nat 9: this is no JSON\n")
}

// Lists, options and what is nested of them hold strings in each format that has
// such a place. What the compiler writes is the same for a type of the promises and
// one of the code, but the latter is a function that promises can use only if it does
// no more than compute.
//
// [spec: strings/in-the-formats]
func TestListsOfStringsInFormats(t *testing.T) {
	t.Parallel()
	const uses = `use std::database::sql
use std::database::sql::driver
use std::encoding::json
use std::encoding::xml
use std::flag
use std::fmt

`
	for _, c := range []struct{ name, types, body, want string }{
		{"json", `type User(tags: List[string]) implements json.Coded

type Deep(a: List[List[string]], b: List[Option[string]], c: Option[List[string]], d: Option[string], e: List[User]) implements json.Coded

type Choice = Empty | One(name: string) | Many(names: List[string], more: Option[string]) implements json.Coded

type Page[T: json.Coded](items: List[T], next: Option[T]) implements json.Coded

type Pages(one: Page[string], two: Page[List[string]]) implements json.Coded
`, `    d = Deep([["é"], []], [Some("漢"), None], Some(["😀"]), None, [User(["a", "b"])])
    s = json.encode(d)
    out.append(f"{s}\n")
    if json.decode[Deep](s) == Ok(d):
        out.append("deep\n")
    cs = [Empty, One("é"), Many(["漢", ""], Some("x"))]
    t = json.encode(cs)
    out.append(f"{t}\n")
    if json.decode[List[Choice]](t) == Ok(cs):
        out.append("choice\n")
    p = Pages(Page(["é"], None), Page([["漢"]], Some(["😀"])))
    if json.decode[Pages](json.encode(p)) == Ok(p):
        out.append("pages\n")
    whole: List[Option[string]] = [Some("é"), None]
    if json.decode[List[Option[string]]](json.encode(whole)) == Ok(whole):
        out.append("whole\n")
    bad: bytes = "{\"tags\": [\"a\", \"\xff\"]}"
    match json.decode[User](bad):
        case Ok(_): out.append("taken\n")
        case Err(why): out.append(f"{why.text()}\n")
`, `{"a":[["é"],[]],"b":["漢",null],"c":["😀"],"e":[{"tags":["a","b"]}]}
deep
["Empty",{"One":{"name":"é"}},{"Many":{"names":["漢",""],"more":"x"}}]
choice
pages
whole
at 15: this is no JSON
`},
		{"xml", `type Inner(names: List[string]) implements xml.Coded

type Doc(name: string, tags: List[string], rows: List[List[string]], more: Option[string], some: Option[List[string]], inner: List[Inner]) implements xml.Coded
`, `    d = Doc("é", ["漢", "b"], [["a"], ["😀", "c"]], Some("x"), Some(["y"]), [Inner(["é"])])
    if Doc.fromXml(d.clone().toXml()) == Ok(d.clone()):
        out.append("same\n")
    match xml.encode(d.clone(), "doc"):
        case Some(text):
            out.append(f"{text}\n")
            if text.countBytes() < 1000:
                back = xml.decode[Doc](text)
                if back == Ok(d):
                    out.append("read\n")
        case None: out.append("no XML\n")
    bad: bytes = "<doc><names><item>\xff</item></names></doc>"
    if xml.decode[Inner](bad) is Err:
        out.append("refused\n")
`, `same
<doc><name>é</name><tags><item>漢</item><item>b</item></tags><rows><item><item>a</item></item><item><item>😀</item><item>c</item></item></rows><more>x</more><some><item>y</item></some><inner><item><names><item>é</item></names></item></inner></doc>
read
refused
`},
		{"sql", `type Pet(id: int, name: string, nick: Option[string]) implements sql.Coded
`, `    for p in [Pet(1, "é漢", None), Pet(2, "", Some("😀"))]:
        if Pet.fromRow(p.clone().toRow()) == Ok(p.clone()):
            out.append("same\n")
    names: List[bytes] = ["id", "name", "nick"]
    if sql.decodeRow[Pet](names, [driver.Integer(1), driver.Text("é"), driver.Null]) == Ok(Pet(1, "é", None)):
        out.append("read\n")
    bad: bytes = "\xff"
    if sql.decodeRow[Pet](names, [driver.Integer(1), driver.Text(bad.clone()), driver.Null]) is Err:
        out.append("refused\n")
    if sql.decodeRow[Pet](names, [driver.Integer(1), driver.Text("a"), driver.Text(bad)]) is Err:
        out.append("refused\n")
`, "same\nsame\nread\nrefused\nrefused\n"},
		{"flag", `type Choices(name: string, more: Option[string], port: int) implements flag.Coded
`, `    for c in [Choices("é", None, 1), Choices("漢", Some("😀"), 2)]:
        if Choices.fromFlags(c.clone().toFlags()) == Ok(c.clone()):
            out.append("same\n")
    bad: bytes = "\xff"
    if Choices.fromFlags(flag.Settings(["name", "more", "port"], [Some(flag.Setting(bad, false)), None, Some(flag.Setting("1", false))])) is Err:
        out.append("refused\n")
`, "same\nsame\nrefused\n"},
		{"fmt", `type Look(a: List[string], b: List[List[string]], c: Option[string], d: List[Option[string]], e: Option[List[string]]) implements fmt.Shown
`, `    out.append(fmt.show(Look(["é"], [["漢"], []], None, [Some("a"), None], Some(["😀"]))))
`, `Look(a: ["é"], b: [["漢"], []], c: None, d: ["a", None], e: ["😀"])`},
	} {
		run := func(name, spec, code string) {
			t.Run(c.name+" "+name, func(t *testing.T) {
				t.Parallel()
				runsAlike(t, spec+"fn run(n: int) -> bytes:\n    require n == 7\n    ensure true\n", code+"impl run(n: int) -> bytes:\n    mut out: bytes = []\n"+c.body+"    return out\n", c.want)
			})
		}
		run("in the code", "", uses+c.types+"\n")
		run("in the promises", uses+c.types+"\n", uses)
	}
	var list []refusal
	for _, of := range []string{"json.Coded", "xml.Coded", "sql.Coded", "flag.Coded", "fmt.Shown"} {
		list = append(list, refusal{"which does not implement", uses + "type A(c: char) implements " + of + "\n"}, refusal{"which does not implement", uses + "type A(c: Option[char]) implements " + of + "\n"})
	}
	for _, of := range []string{"json.Coded", "xml.Coded", "fmt.Shown"} {
		list = append(list, refusal{"which does not implement", uses + "type A(c: List[char]) implements " + of + "\n"})
	}
	for _, of := range []string{"json.Coded", "fmt.Shown"} {
		list = append(list, refusal{"which does not implement", uses + "type A(c: List[Option[char]]) implements " + of + "\n"})
	}
	for _, of := range []string{"sql.Coded", "flag.Coded"} {
		list = append(list, refusal{"has a list", uses + "type A(c: List[string]) implements " + of + "\n"})
	}
	refusals(t, list)
}

// A program without promises codes its lists of strings, and a lemma about its code
// uses methods of a string that have the name of one that changes a list.
//
// [spec: strings/in-the-formats]
func TestProgramsCodeStrings(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"main.sa": `use std::encoding::json
use std::os

type User(name: string, tags: List[string]) implements json.Coded

fn named(b: bytes) -> string:
    match string.from(b.clone()):
        case Some(s): return s.trim()
        case None: return "?"

fn key(s: string) -> string:
    match s.cut("="):
        case Some(parts): return parts.before.clone()
        case None: return s.clone()

lemma keys(s: string):
    require s.cut("=") is None
    ensure key(s) == s

lemma names(b: bytes):
    require string.from(b) is None
    ensure named(b) == "?"

fn main(args: List[bytes]):
    u = User(named(" é "), [key("a=b"), "漢"])
    s = json.encode(u)
    _ = os.output().write(s)
    if json.decode[User](s) == Ok(u):
        _ = os.output().write(" same")
`})
	r, err := Check(dir)
	if err != nil || !r.OK {
		t.Fatal(err, r.Diagnostics)
	}
	if out, code := runIn(t, dir, tool(t, dir), ""); out != `{"name":"é","tags":["a","漢"]} same` || code != 0 {
		t.Errorf("printed %q and ended with %d", out, code)
	}
}
