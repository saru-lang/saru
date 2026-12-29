package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// The proofs for a type do not take twice as long with each truth among its fields.
func TestTypesWithManyTruthsAreCoded(t *testing.T) {
	t.Parallel()
	var truths strings.Builder
	for i := range 40 {
		fmt.Fprintf(&truths, ", has%d: bool", i)
	}
	for _, format := range []string{"encoding::json", "encoding::xml", "cli", "sql"} {
		module := format[strings.LastIndex(format, ":")+1:]
		for name, code := range map[string]string{
			"fields alone":      "type A(name: string" + truths.String() + ") implements " + module + ".Coded",
			"with an invariant": "type A(least: int, most: int" + truths.String() + ") implements " + module + ".Coded:\n    invariant self.least <= self.most\n    invariant self.has1 or not self.has2",
		} {
			t.Run(name+" in "+module, func(t *testing.T) {
				t.Parallel()
				accepted(t, map[string]string{"spec.sa": "use std::" + format + "\n\n" + code + "\n"})
			})
		}
	}
	t.Run("with a number that has less room", func(t *testing.T) {
		t.Parallel()
		accepted(t, map[string]string{
			"spec.sa": "use std::encoding::json\n\ntype A(port: int" + truths.String() + ") implements json.Coded:\n    invariant self.port > 0\n",
			"a.sa":    "impl A:\n    port: u16" + strings.ReplaceAll(truths.String(), ", ", "\n    ") + "\n",
		})
	})
}

// Types that say no more than that they implement json.Coded. The law that they come
// back is one of the claims.
func TestTypesGoToJSONAndBack(t *testing.T) {
	t.Parallel()
	const use = "use std::encoding::json\n\n"
	for name, code := range map[string]string{
		"record":    `type R(a: int, b: bool, c: f64, d: string, e as "an e": string) implements json.Coded`,
		"choice":    `type C = Cash | Card(number: int, holder as "card_holder": string) | Both(a: C, b: Option[C]) implements json.Coded`,
		"empty":     `type E() implements json.Coded`,
		"narrow":    `type N(a: u8, b: u16, c: List[u32], d: Option[u8]) implements json.Coded`,
		"lists":     `type L(a: List[List[int]], b: List[Option[int]], c: Option[List[bool]], d: List[json.Value]) implements json.Coded`,
		"tree":      `type T(label: string, below: List[T]) implements json.Coded`,
		"two trees": "type A(items: List[B]) implements json.Coded\n\ntype B = Word(s: string) | Inner(a: A) | Maybe(a: Option[A]) implements json.Coded",
		"generic": `type Page[T: json.Coded](items: List[T], next: Option[T], one: T, more: List[Option[T]]) implements json.Coded

type Item(n: int) implements json.Coded

type All(page: Page[Item]) implements json.Coded`,
		"invariant": `type I(xs: List[int], most: int) implements json.Coded:
    invariant all(self.xs[i] < self.xs[i + 1] for i in range(len(self.xs) - 1))
    invariant len(self.xs) < self.most`,
		"names of its own": `type P(x: int, v: int, items: List[int], why: string, name: Option[int]) implements json.Coded

type Q = One(v: int, c: int, name: string, why: int, parts: List[int]) | Two(name: Option[int]) implements json.Coded

fn items(v: int) -> int:
    return v`,
		"methods of its own": `use std::encoding

type Port(n: int) implements json.Coded:
    fn toJson(self) -> json.Value:
        return json.Value.fromList([json.Value.fromInt(self.n)])

    fn fromJson(value: json.Value) -> Result[Port, encoding.Mismatch]:
        items = try value.toList() else Err(encoding.Mismatch([], encoding.Unlike("a port")))
        if len(items) != 1:
            return Err(encoding.Mismatch([], encoding.Unlike("a port")))
        n = try items[0].toInt() else Err(encoding.Mismatch([], encoding.Unlike("a port")))
        return Ok(Port(n))

    fn hasJson(self) -> bool:
        return true

    fn isKeptInJson(self) -> bool:
        return encoding.isInWord(self.n)

    proof jsonComesBack(self):
        assert json.Value.fromInt(self.n).toInt() == Some(self.n)

type Server(port: Port, other: Option[Port]) implements json.Coded`,
	} {
		t.Run(name, func(t *testing.T) { accepted(t, map[string]string{"a.sa": use + code + "\n"}) })
	}
	t.Run("stored in another way", func(t *testing.T) {
		accepted(t, map[string]string{
			"spec.sa": use + `type Config(port: int, back: List[int], other: Option[int], server: Server) implements json.Coded:
    invariant self.port > 0

type Server(host: string) implements json.Coded
`,
			"a.sa": `impl Config:
    port: u16
    back: List[u16]
    other: Option[u8]
    server: Server
`,
		})
	})
	t.Run("law", func(t *testing.T) {
		accepted(t, map[string]string{
			"spec.sa": use + `type Config(host: string, port: int) implements json.Coded

law keeps(c: Config):
    require c.isKeptInJson() and c.toJson().isValid(json.deepest)
    ensure json.decode[Config](json.encode(c)) == Ok(c)
`,
			"a.sa": use + "proof keeps(c: Config):\n    json.isDecoded(c)\n",
		})
	})
}

func TestOtherFormatsUseTheSame(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"xml": `use std::encoding::xml

type A(n: int, xs: List[A], c: C, o: Option[f64]) implements xml.Coded

type C = Red | Mixed(r: u8, name: string) implements xml.Coded`,
		"rows": `use std::sql

type Color = Red | Green as "green" implements sql.Cell

type User(id: int, mail as "e_mail": Option[bytes], color: Color, other: Option[Color], score: f64, on: bool) implements sql.Coded`,
		"options": `use std::cli

type Level = Low | High implements cli.Word

type Options(count: u16, name as "for": Option[bytes], quiet: bool, level: Level, rate: f64) implements cli.Coded`,
		"all at once": `use std::cli
use std::encoding::json
use std::encoding::xml
use std::sql
use std::text::format

type A(n: int, s: Option[string]) implements json.Coded, xml.Coded, sql.Coded, cli.Coded, format.Shown`,
		"a format of a package": `type Line(text: bytes):
    fn fromBool(b: bool) -> Line:
        return Line("+") if b else Line("-")

    fn fromRecord(names: List[bytes], parts: List[Option[Line]]) -> Line:
        return Line("") if len(parts) == 0 or parts[0] is None else parts[0].value

impl Line:
    impl fromBool(b: bool) -> Line:
        if b:
            return Line("+")
        return Line("-")

    impl fromRecord(names: List[bytes], parts: List[Option[Line]]) -> Line:
        if len(parts) > 0:
            match parts[0]:
                case Some(first): return Line(first.text.clone())
                case None: pass
        return Line("")

interface Lined by Line:
    fn line(self) -> Line

type Lamp(on: bool) implements Lined

fn on(s: Lamp) -> bool:
    ensure true
    return s.line().text == "+"`,
	} {
		t.Run(name, func(t *testing.T) { accepted(t, map[string]string{"a.sa": code + "\n"}) })
	}
}

func TestTypesThatAFormatCannotHold(t *testing.T) {
	t.Parallel()
	const use = "use std::encoding::json\n\n"
	refusals(t, []refusal{
		{"its field x is a u64", use + "type A(x: u64) implements json.Coded\n"},
		{"its field x is an Option of an Option", use + "type A(x: Option[Option[int]]) implements json.Coded\n"},
		{`its fields x and y have the same name "x" outside of the program`, use + "type A(x: int, y as \"x\": int) implements json.Coded\n"},
		{`its cases X and Y have the same name "X" outside of the program`, use + "type A = X | Y as \"X\" implements json.Coded\n"},
		{"its field x is of any type, so write T: json.Coded", use + "type A[T](x: T) implements json.Coded\n"},
		{"its field b is a B, which does not implement json.Coded", use + "type A(b: B) implements json.Coded\n\ntype B(n: int)\n"},
		{"its field at is a time.Date, which does not implement json.Coded", "use std::encoding::json\nuse std::time\n\ntype A(at: time.Date) implements json.Coded\n"},
		{"its invariant speaks of more than the fields of self", use + "type A(n: int) implements json.Coded:\n    invariant self.good()\n\n    fn good(self) -> bool:\n        return self.n > 0\n"},
		{"Port implements Coded, so it needs fn fromJson", use + "type Port(n: int) implements json.Coded:\n    fn toJson(self) -> json.Value:\n        return json.Value.fromInt(self.n)\n"},
		{"its field tags has a list, and Value cannot hold those, because it has no fromList", "use std::sql\n\ntype A(tags: List[int]) implements sql.Coded\n"},
		{"its field d is bytes, and Value can hold only text; use string, or for bytes that are no text what base64.encode gives of them", use + "type A(d: bytes) implements json.Coded\n"},
		{"its field d is bytes, and Value can hold only text", use + "type A(d: Option[List[bytes]]) implements json.Coded\n"},
		{"its field d is bytes, and Content can hold only text", "use std::encoding::xml\n\ntype A(d: bytes) implements xml.Coded\n"},
		{"its field b is a B, which does not implement sql.Cell", "use std::sql\n\ntype A(b: B) implements sql.Coded\n\ntype B(x: int) implements sql.Coded\n"},
		{"only the module json can use fieldOf", use + "type A(n: int) implements json.Coded\n\nlemma f(v: json.Value):\n    ensure json.fieldOf[int](v, \"n\") is Ok\n    pass\n"},
		{"its case Y has fields, and OptionValue can hold only cases without them", "use std::cli\n\ntype A = X | Y(n: int) implements cli.Word\n"},
	})
}

const codedRun = "fn run(n: int) -> bytes:\n    ensure true\n"

// The compiler knows a format only by its methods, so that of a package is as good as
// one of the library. In this one the parts of a record are no records.
func TestAFormatOfAPackage(t *testing.T) {
	t.Parallel()
	files := map[string]string{
		"rows/spec.sa": `use std::encoding

pub type Cell = Blank | Whole(n: int) | Words(s: bytes):
    fn fromInt(n: int) -> Cell:
        return Whole(n)

    fn toInt(self) -> Option[int]:
        return Some(self.n) if self is Whole else None

    fn fromBytes(s: bytes) -> Cell:
        return Words(s)

    fn toBytes(self) -> Option[bytes]:
        return Some(self.s) if self is Words else None

    fn isNone(self) -> bool:
        return self is Blank

pub type Row(parts: List[encoding.Part[bytes, Cell]]):
    fn fromRecord(names: List[bytes], parts: List[Option[Cell]]) -> Row:
        require len(parts) == len(names)
        return Row(encoding.join(names, parts))

    fn isRecord(self) -> bool:
        return true

    fn part(self, name: bytes) -> Result[Option[Cell], encoding.Reason]:
        ensure result is Err or result.value is None or size(result.value.value) < size(self)
        return encoding.find(self.parts, name)

pub law partsAreBack(names: List[bytes], parts: List[Option[Cell]]) for Row.fromRecord:
    require encoding.areApart(names) and len(parts) == len(names)
    ensure all(Row.fromRecord(names, parts).part(names[i]) == Ok(parts[i]) for i in range(len(names)))

pub interface Coded by Row:
    fn toRow(self) -> Row
    fn fromRow(row: Row) -> Result[Self, encoding.Mismatch]
    ghost fn isKeptInRow(self) -> bool

    law rowComesBack(self):
        require self.isKeptInRow()
        ensure Self.fromRow(self.toRow()) == Ok(self)
`,
		"rows/rows.sa": `use std::encoding

impl Cell:
    pub impl fromInt(n: int) -> Cell:
        return Whole(n)

    pub impl toInt(self) -> Option[int]:
        match self:
            case Whole(n): return Some(n)
            case _: return None

    pub impl fromBytes(move s: bytes) -> Cell:
        return Words(s)

    pub impl toBytes(self) -> Option[view bytes]:
        match self:
            case Words(s): return Some(s)
            case _: return None

    pub impl isNone(self) -> bool:
        return self is Blank

impl Row:
    pub impl fromRecord(names: List[bytes], move parts: List[Option[Cell]]) -> Row:
        return Row(encoding.join(names, parts))

    pub impl isRecord(self) -> bool:
        return true

    pub impl part(self, name: bytes) -> Result[Option[view Cell], encoding.Reason] from self:
        return encoding.find(self.parts, name)

proof partsAreBack(names: List[bytes], parts: List[Option[Cell]]):
    encoding.isFound(names, parts)
    assert all(Row.fromRecord(names, parts).part(names[i]) == Ok(parts[i]) for i in range(len(names))):
        assert encoding.find(encoding.join(names, parts), names[i]) == Ok(parts[i])
`,
		"a.sa": "use rows\n\ntype User(id: int, mail: Option[bytes], age: u8) implements rows.Coded\n",
	}
	accepted(t, files)
	for field, says := range map[string]string{
		"on: bool":    "its field on has truths, and Cell cannot hold those, because it has no fromBool",
		"other: User": "its field other is a User, and Row can hold only simple values there",
	} {
		files["a.sa"] = "use rows\n\ntype User(" + field + ") implements rows.Coded\n"
		refusedFor(t, files, "derive", says)
	}
}

// What comes of a text, and at which place of it the fault is that is told.
func TestJSONOfATypeRuns(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `use std::encoding::json

type Server(host: string, port: int) implements json.Coded:
    invariant 0 < self.port < 65536

type Mode = Plain | Secure(cert as "cert_file": string, strict: Option[bool]) implements json.Coded

type Config(servers: List[Server], most as "max_size": u16, note: Option[string], mode: Mode, extra: Option[json.Value], load: f64) implements json.Coded

impl run(n: int) -> bytes:
    mut out: bytes = []
    for text in [
            "{\"servers\": [{\"host\": \"a\", \"port\": 80}], \"max_size\": 7, \"mode\": \"Plain\", \"other\": [1], \"load\": 0.1, \"note\": null}",
            "{\"servers\": [], \"max_size\": 7, \"mode\": {\"Secure\": {\"cert_file\": \"\\u00e9\", \"strict\": true}}, \"extra\": {\"a\": [1, 2.50]}, \"note\": \"hi\", \"load\": 1e3}",
            "{\"servers\": [{\"host\": \"a\", \"port\": 80}, {\"host\": \"b\"}]}",
            "{\"servers\": [{\"host\": \"a\", \"port\": 0}]}",
            "{\"servers\": [], \"max_size\": 70000}",
            "{\"servers\": [], \"max_size\": 7, \"mode\": {\"Secure\": {\"strict\": 1, \"cert_file\": \"x\"}}}",
            "{\"servers\": [], \"max_size\": 7, \"mode\": \"Other\"}",
            "{\"servers\": [], \"max_size\": 7, \"max_size\": 8}",
            "{\"servers\": [}",
            "[1]",
        ]:
        match json.decode[Config](text):
            case Ok(c):
                if c.hasJson():
                    out.append(json.encode(c))
            case Err(why): out.append(why.text())
        out.push('\n')
    odd = Config([], 1, None, Plain, Some(json.Null), 0.0 / 0.0)
    out.append("bad" if odd.hasJson() else "no JSON")
    return out
`, `{"servers":[{"host":"a","port":80}],"max_size":7,"mode":"Plain","load":0.1}
{"servers":[],"max_size":7,"note":"hi","mode":{"Secure":{"cert_file":"é","strict":true}},"extra":{"a":[1,2.50]},"load":1000}
at 40: servers[1].port is missing
at 13: servers[0] breaks an invariant of its type
at 28: max_size is not a whole number from 0 to 65535
at 61: mode.Secure.strict is not true or false
at 39: mode has no case "Other"
at 43: max_size is there more than once
at 13: this is no JSON
at 0: it is not an object
no JSON`)
}

func TestXMLOfATypeRuns(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `use std::encoding::xml

type Server(host: string, port: u16) implements xml.Coded:
    invariant 0 < self.port

type Mode = Plain | Secure(cert: string) implements xml.Coded

type Config(servers: List[Server], note: Option[string], mode: Mode, load: f64) implements xml.Coded

impl run(n: int) -> bytes:
    mut out: bytes = []
    for text in [
            "<?xml version=\"1.0\"?><c><servers><item host=\"a\" port=\"80\"/>\n <item><host>b</host><port>1</port></item></servers><mode>Plain</mode><load>1.5</load></c>",
            "<c><servers><item host=\"a\" port=\"80\"/>\n <item><host>b</host><port>x</port></item></servers></c>",
            "<c><servers/><mode><Secure><cert>&lt;</cert></Secure></mode><note/><load>1.5</load></c>",
            "<c><servers/><mode><Secure><cart/></Secure></mode></c>",
            "<c><servers></c>",
        ]:
        match xml.decode[Config](text):
            case Ok(c):
                match xml.encode(c, "c"):
                    case Some(s): out.append(s)
                    case None: out.append("no XML")
            case Err(why): out.append(why.text())
        out.push('\n')
    odd = Config([], Some("\x01"), Plain, 1.0)
    out.append("bad" if xml.encode(odd, "c") is Some else "no XML")
    return out
`, `<c><servers><item><host>a</host><port>80</port></item><item><host>b</host><port>1</port></item></servers><mode>Plain</mode><load>1.5</load></c>
at 60: servers[1].port is not a whole number from 0 to 65535
<c><servers/><note/><mode><Secure><cert>&lt;</cert></Secure></mode><load>1.5</load></c>
at 19: mode.Secure.cert is missing
at 12: this is no XML
no XML`)
}

func TestOptionsOfATypeRun(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `use std::cli
use std::text::format

type Level = Low | High as "high" implements cli.Word, format.Shown

type Options(count: int, name as "for": Option[bytes], quiet: bool, level: Level) implements cli.Coded, format.Shown

impl run(n: int) -> bytes:
    mut out: bytes = []
    usual = Options(3, None, false, Low)
    lines: List[List[bytes]] = [
        [],
        ["--count=5", "--for", "x", "--quiet", "--", "rest", "--count=6"],
        ["--count=x"],
        ["--level=low"],
        ["--foo"],
        ["--count"],
    ]
    for line in lines:
        match cli.parseAs(usual, line):
            case Ok(Help): out.append("help\n")
            case Ok(Command(o, arguments)): out.append(f"{format.show(o)} {len(arguments)}\n")
            case Err(why): out.append(f"{why.text()}\n")
    about: List[string] = ["how often", "for whom", "say less", "how loud"]
    out.append(cli.help("tool", usual, about))
    return out
`, `Options(count: 3, for: None, quiet: false, level: Low) 0
Options(count: 5, for: "x", quiet: true, level: Low) 2
--count is not a whole number
--level has no case "low"
there is no option --foo
--count needs a value
Usage: tool [OPTIONS]

Options:
  --count VALUE  how often (default: 3)
  --for VALUE    for whom
  --quiet        say less
  --level VALUE  how loud (default: Low)
  -h, --help     Show this help`)
}

func TestRowsOfATypeRun(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `use std::encoding
use std::sql
use std::sql::driver
use std::text::format

type Color = Red | Green as "green" implements sql.Cell, format.Shown

type User(id: int, mail as "e_mail": Option[bytes], color: Color, on: bool) implements sql.Coded, format.Shown

impl run(n: int) -> bytes:
    mut out: bytes = []
    names: List[bytes] = ["on", "id", "color", "e_mail", "more"]
    for row in [
            [driver.Integer(1), driver.Integer(5), driver.Text("green"), driver.Null, driver.Null],
            [driver.Bool(false), driver.Integer(6), driver.Text("Red"), driver.Text("x"), driver.Null],
            [driver.Bool(false), driver.Null, driver.Text("Red"), driver.Text("x"), driver.Null],
            [driver.Bool(false), driver.Integer(7), driver.Text("Blue"), driver.Text("x"), driver.Null],
        ]:
        if len(row) == len(names):
            match sql.decodeRow[User](names, row):
                case Ok(u): out.append(f"{format.show(u)}\n")
                case Err(why): out.append(f"{why.text()}\n")
    return out
`, `User(id: 5, e_mail: None, color: green, on: true)
User(id: 6, e_mail: "x", color: Red, on: false)
id is not a whole number
color has no case "Blue"`)
}

// The answer of the database has a column with the name of the command, and as many rows
// as the command has values.
func TestRecordsComeFromADatabase(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun+"\nfn f(s: bytes) -> bytes:\n    ensure true\n", fakeDriver+`
use std::encoding

type One(n: int) implements sql.Coded

fn said(mut s: sql.Session[Fake], command: string, most: int) -> bytes:
    ensure true
    match s.records[Fake, One](command, most, [driver.Null, driver.Null, driver.Null]):
        case Ok(found):
            mut out: bytes = []
            for x in found:
                out.append(f"{x.n} ")
            return out
        case Err(why):
            match why:
                case sql.Failed(_): return "failed "
                case sql.Unfit(what): return what.text()

impl run(n: int) -> bytes:
    p = sql.Pool[Fake].new("here")
    match move p.session():
        case Err(_): return "no session"
        case Ok(session):
            mut s = session
            a = said(mut s, "n", 10)
            b = said(mut s, "n", 2)
            c = said(mut s, "m", 2)
            return f"{a}/ {b}/ {c}"
`, "3 2 1 / 3 2 / [0].n is missing")
}

// What is no field, but the whole, has a type of the language or of std::time.
func TestListsAndNumbersAreJSONByThemselves(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `use std::encoding::json
use std::time

type Server(host: string, port: int) implements json.Coded

type Page[T: json.Coded](items: List[T], next: Option[T]) implements json.Coded

fn again[T: json.Coded](mut out: bytes, text: bytes):
    match json.decode[T](text):
        case Ok(x):
            if x.hasJson():
                out.append(json.encode(x))
        case Err(why): out.append(why.text())
    out.push('\n')

fn whole[T: json.Coded](mut out: bytes, xs: List[T]):
    if xs.hasJson():
        out.append(json.encode(xs))

impl run(n: int) -> bytes:
    mut out: bytes = []
    again[List[Server]](mut out, "[{\"port\": 80, \"host\": \"a\"}, {\"host\": \"b\", \"port\": 81}]")
    again[List[Server]](mut out, "[{\"port\": 80, \"host\": \"a\"}, {\"host\": \"b\"}]")
    again[List[Server]](mut out, "[]")
    again[List[Server]](mut out, "{}")
    again[List[List[string]]](mut out, "[[\"x\"], [], [\"y\", 1]]")
    again[int](mut out, " 42 ")
    again[int](mut out, "9223372036854775808")
    again[bool](mut out, "true")
    again[f64](mut out, "2.5e0")
    again[string](mut out, "\"\\u00e9\"")
    again[List[Option[bool]]](mut out, "[null, false]")
    again[Option[int]](mut out, "null")
    again[time.Time](mut out, "\"2026-12-23T19:04:05Z\"")
    again[time.Duration](mut out, "\"90s\"")
    again[time.Duration](mut out, "\"soon\"")
    again[Page[int]](mut out, "{\"items\": [1, 2]}")
    again[List[Page[string]]](mut out, "[{\"items\": [\"a\"], \"next\": \"b\"}]")
    again[List[int]](mut out, "[1, 2]")
    again[List[int]](mut out, "\"ab\"")
    again[string](mut out, "[1, 2]")
    again[Option[List[List[int]]]](mut out, "[[1], []]")
    whole[int](mut out, [97, 98])
    whole[string](mut out, ["ab"])
    out.append(json.encode([Server("c", n)]))
    odd = [0.5, 0.0 / 0.0]
    out.append("bad" if odd.hasJson() else " no JSON")
    return out
`, `[{"host":"a","port":80},{"host":"b","port":81}]
at 28: [1].port is missing
[]
at 0: it is not an array
at 18: [2][1] is not a string
42
at 0: it is not a whole number
true
2.5
"é"
[null,false]
null
"2026-12-23T19:04:05Z"
"1m30s"
at 0: it is not a length of time such as 1m30s
{"items":[1,2]}
[{"items":["a"],"next":"b"}]
[1,2]
at 0: it is not an array
at 0: it is not a string
[[1],[]]
[97,98]["ab"][{"host":"c","port":7}] no JSON`)
}

func TestListsAndNumbersComeBackFromJSON(t *testing.T) {
	t.Parallel()
	for _, of := range []string{"List[Server]", "List[string]", "int", "bool", "f64", "string", "Option[int]", "List[int]", "Option[List[List[int]]]", "time.Time", "time.Duration", "List[Option[Page[int]]]"} {
		t.Run(of, func(t *testing.T) {
			t.Parallel()
			head := "use std::encoding::json\n"
			if strings.Contains(of, "time.") {
				head += "use std::time\n"
			}
			accepted(t, map[string]string{
				"spec.sa": head + `
type Server(host: string, port: int) implements json.Coded

type Page[T: json.Coded](items: List[T]) implements json.Coded

law keeps(x: ` + of + `):
    require x.isKeptInJson() and x.toJson().isValid(json.deepest)
    ensure json.decode[` + of + `](json.encode(x)) == Ok(x)
`,
				"a.sa": head + "\nproof keeps(x: " + of + "):\n    json.isDecoded(x)\n",
			})
		})
	}
}

// The kernel has one sort for bytes and a List[int]. A method of a List[T] that
// were used for bytes would be another one than code runs.
func TestListsThatHaveNoMethodsOfTheirOwn(t *testing.T) {
	t.Parallel()
	const use = "use std::encoding::json\n\n"
	runs := func(of string) string {
		return use + "type Other(n: int)\n\nfn f(s: bytes) -> bool:\n    mut n = false\n    match json.decode[" + of + "](s):\n        case Ok(_): n = true\n        case Err(_): n = false\n    return n\n"
	}
	refusals(t, []refusal{
		{"a.sa:7:15: type: u16 does not implement Coded", runs("Option[List[u16]]")},
		{"u8 does not implement Coded", runs("u8")},
		{"Coded", runs("bytes")},
		{"Coded", runs("List[bytes]")},
		{"u16 does not implement Coded", runs("u16")},
		{"a.sa:7:15: type: Other does not implement Coded", runs("List[Other]")},
		{"only the standard library gives List methods", "interface Named:\n    fn name(self) -> bytes\n\nimpl List[T] implements Named:\n    impl name(self) -> bytes:\n        return \"\"\n"},
	})
}

// What is proved of a List[T] for every T must not come to be said of bytes, in
// whichever way it gets there.
func TestAClaimOfAnyListIsNoneOfAText(t *testing.T) {
	t.Parallel()
	const head = `use std::encoding::json

type Raw = bytes

type Numbers = List[int]

type Box[T: json.Coded](items: List[T])

type Pair[T](left: List[T], right: Option[List[T]])

`
	proof := func(params, body string) string {
		return head + "lemma wrong(" + params + "):\n    ensure true\n    " + body + `

lemma isArray[T: json.Coded](xs: List[T]):
    ensure xs.toJson() is json.Array
    pass

lemma isBox[T: json.Coded](box: Box[T]):
    ensure box.items.toJson() is json.Array
    pass

lemma areArrays[T: json.Coded](xs: List[List[T]]):
    ensure all(x.toJson() is json.Array for x in xs)
    pass

lemma mayBeArray[T: json.Coded](x: Option[List[T]]):
    ensure x is None or x.value.toJson() is json.Array
    pass

lemma isPair[T: json.Coded](x: Pair[T]):
    ensure x.left.toJson() is json.Array
    pass
`
	}
	const elements = "bytes stand for a list here, and their elements do not implement Coded"
	for name, c := range map[string]struct{ params, body, says string }{
		"a text":           {"s: bytes", "isArray(s)", elements},
		"another name":     {"s: Raw", "isArray(s)", elements},
		"a part":           {"s: bytes", "isArray(s[1:])", elements},
		"its elements":     {"s: bytes", "isArray([c for c in s])", elements},
		"in a list":        {"s: List[bytes]", "areArrays(s)", elements},
		"in an Option":     {"s: Option[bytes]", "mayBeArray(s)", elements},
		"in a record":      {"s: bytes", "isBox(Box(s))", "the type T of isBox is not known here"},
		"in another one":   {"s: bytes", "isPair(Pair(s, None))", elements},
		"with the type":    {"s: bytes", "isArray[int](s)", "expected List[int], found bytes"},
		"a typed name":     {"s: Raw", "xs: Numbers = s\n    isArray(xs)", "expected List[int], found bytes"},
		"in a typed field": {"s: bytes", "isBox[int](Box(s))", "expected"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if d := check(t, map[string]string{"a.sa": proof(c.params, c.body)}).Diagnostics; len(d) == 0 || !strings.Contains(d[0].Error(), c.says) {
				t.Errorf("%v", d)
			}
		})
	}
	t.Run("numbers", func(t *testing.T) {
		t.Parallel()
		accepted(t, map[string]string{"a.sa": proof("s: bytes, xs: Numbers, ys: List[Numbers]", `isArray(xs)
    areArrays(ys)
    isBox(Box(xs))
    isPair(Pair(xs, Some(xs)))
    isArray([1, 2])
    same: List[int] = [c for c in s]
    isArray(same)
    back: bytes = [x for x in same]
    assert back == s and same.toJson() is json.Array`)})
	})
}

func TestPromisesTellTextsFromListsOfNumbers(t *testing.T) {
	t.Parallel()
	const mixed = "[x for x in ...] makes one of the other"
	refusals(t, []refusal{
		{"a.sa:2:17: type: expected bytes, found List[int]; " + mixed, "lemma f(s: bytes, xs: List[int]):\n    ensure s == xs\n    pass\n"},
		{"expected List[int], found bytes; " + mixed, "lemma f(s: bytes, xs: List[int]):\n    ensure len(xs + s) >= 0\n    pass\n"},
		{"expected List[int], found bytes; " + mixed, "fn g(xs: List[int]) -> int:\n    return len(xs)\n\nlemma f(s: bytes):\n    ensure g(s) == 0\n    pass\n"},
		{"expected Option[bytes], found Option[List[int]]", "lemma f(s: Option[bytes], xs: Option[List[int]]):\n    ensure s == xs\n    pass\n"},
	})
	for name, says := range map[string]string{
		"xs: List[int]) -> int:\n    return len(xs)|xs: bytes) -> int:\n    return len(xs)":    "parameter xs stands for bytes, its spec says List[int]",
		"xs: bytes) -> List[int]:\n    return []|xs: bytes) -> bytes:\n    return xs.clone()":  "f gives bytes, its spec says List[int]",
		"xs: List[int]) -> int:\n    return len(xs)|xs: List[u8]) -> int:\n    return len(xs)": "parameter xs stands for bytes, its spec says List[int]",
	} {
		promise, code, _ := strings.Cut(name, "|")
		refusedFor(t, map[string]string{"spec.sa": "fn f(" + promise + "\n", "a.sa": "impl f(" + code + "\n"}, "signature", says)
	}
	accepted(t, map[string]string{
		"spec.sa": `fn numbers(s: bytes) -> List[int]:
    return [c for c in s]

fn framed(s: bytes) -> bytes:
    head: bytes = [1, 2]
    return head + s + [len(s) % 256]

fn first[T](xs: List[T], n: int) -> List[T]:
    return xs[:n]

law partsAreTexts(s: bytes, xs: List[int]):
    ensure first(s, 2) + "a" == s[:2] + "a" and first(xs, 1) + [1000] == xs[:1] + [1000]
    ensure [0] + s == "\0" + s and ([1] if len(s) == 0 else s) != []
    ensure numbers(s) == [c for c in s] and [c for c in numbers(s)] == s

law boundsOfAText(s: bytes):
    head: bytes = [0]
    ensure len(head + s) == len(s) + 1
`,
		"a.sa": `impl numbers(s: bytes) -> List[u16]:
    return [c for c in s]

impl framed(s: bytes) -> bytes:
    mut out: bytes = [1, 2]
    out.append(s)
    out.push(len(s) % 256)
    return out

proof partsAreTexts(s: bytes, xs: List[int]):
    pass

proof boundsOfAText(s: bytes):
    pass
`,
	})
}

// The list that takes the numbers of a text stores each with more room.
func TestATextAsNumbersRuns(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `fn wide(s: bytes) -> List[int]:
    ensure result == [c for c in s]
    return [c for c in s]

fn half(s: bytes) -> List[u16]:
    ensure len(result) <= len(s)
    return [c for c in s if c != 'b']

impl run(n: int) -> bytes:
    mut out: bytes = []
    for x in wide("a\xffb"):
        out.append(f"{x} ")
    for x in half("abc"):
        out.append(f"{x} ")
    return out
`, "97 255 98 97 99")
}

// A type parameter that is u8 makes a list of it a text, also within other types,
// while an Option of one is an Option[int] as ever.
func TestTypesOfTheElementsOfAText(t *testing.T) {
	t.Parallel()
	runsAlike(t, `type Box[T](items: List[T], last: Option[T])

type Crate[T](box: Box[T])

fn head(s: bytes) -> Option[int]:
    return Some(s[0]) if len(s) > 0 else None

fn boxed(s: bytes) -> Box[int]:
    ensure true

fn count[T](b: Crate[T]) -> int:
    return len(b.box.items)

fn run(n: int) -> bytes:
    ensure true
`, `impl head(s: bytes) -> Option[u8]:
    if len(s) > 0:
        return Some(s[0])
    return None

impl boxed(s: bytes) -> Box[int]:
    mut xs: List[int] = []
    for c in s:
        xs.push(c)
    return Box(xs, None)

fn kept(s: bytes) -> Crate[u8]:
    ensure result.box.items == s and count(result) == len(s)
    ensure result.box.last == head(s)
    return Crate(Box(s.clone(), head(s)))

impl run(n: int) -> bytes:
    k = kept("abc")
    if count(k) == 3 and k.box.items == "abc":
        return "yes"
    return "no"
`, "yes")
}
