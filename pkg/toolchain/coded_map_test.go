package toolchain

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/std"
)

// The law that a Map comes back is one of the claims, in a file with code, where the
// compiler gives the type a declaration for promises, and in one with promises.
func TestMapsInARecordComeBackFromJSON(t *testing.T) {
	t.Parallel()
	const use = "use std::encoding::json\n\n"
	for name, code := range map[string]string{
		"simple values": "type A(a: Map[string, int], b: Map[string, string], c: Map[string, f64], d: Option[Map[string, bool]]) implements json.Coded",
		"in each other": "type A(a: Map[string, Map[string, int]], b: Map[string, List[Map[string, bool]]], c: List[Map[string, Option[int]]], d: Map[string, json.Value]) implements json.Coded",
		"in a type within another": `type A(b: B, bs: List[B], m: Map[string, B], n: Option[B]) implements json.Coded

type B(m: Map[string, int]) implements json.Coded`,
		"with another name": "type Env = Map[string, string]\n\ntype A(e: Env, more: List[Env]) implements json.Coded",
		"in a choice":       "type A = One(m: Map[string, int]) | Two(m: Map[string, string], a: List[int]) | Three implements json.Coded",
		"with a parameter": `type Box[T: json.Coded](m: Map[string, T], one: Option[T], more: List[T]) implements json.Coded

type A(a: Box[int], b: Box[Map[string, bool]], c: List[Box[List[string]]]) implements json.Coded`,
		"with an invariant": `type A(m: Map[string, int], n: int) implements json.Coded:
    invariant len(self.m) < self.n`,
		"with itself in it":           "type A(name: string, below: Map[string, A]) implements json.Coded",
		"next to itself":              "type A(below: List[A], m: Map[string, int], x: Option[A], y: Map[string, Map[string, List[A]]]) implements json.Coded",
		"in a choice that has itself": "type A = One(n: f64) | Two(m: Map[string, A], more: List[A]) | Three implements json.Coded",
	} {
		for _, file := range []string{"a.sa", "spec.sa"} {
			t.Run(name+" in "+file, func(t *testing.T) {
				t.Parallel()
				accepted(t, map[string]string{file: use + code + "\n"})
			})
		}
	}
	t.Run("in a type of another module", func(t *testing.T) {
		t.Parallel()
		accepted(t, map[string]string{
			"env/spec.sa": use + "pub type Env(of: Map[string, string]) implements json.Coded\n\npub type Names = Map[string, int]\n",
			"a.sa":        "use env\n" + use + "type A(e: env.Env, more: List[env.Env], n: env.Names) implements json.Coded\n",
		})
	})
	t.Run("numbers with less room", func(t *testing.T) {
		t.Parallel()
		accepted(t, map[string]string{"a.sa": use + "type A(m: Map[string, u16], n: Map[string, List[u32]]) implements json.Coded\n"})
		accepted(t, map[string]string{
			"spec.sa": use + "type A(port: int, m: Map[string, int]) implements json.Coded\n",
			"a.sa":    "impl A:\n    port: u16\n    m: Map[string, u16]\n",
		})
	})
}

func TestMapsComeBackFromJSON(t *testing.T) {
	t.Parallel()
	for _, of := range []string{"Map[string, int]", "Map[string, List[string]]", "List[Map[string, Server]]", "Map[string, Map[string, f64]]", "Option[Map[string, bool]]", "Page[Map[string, int]]", "Map[string, Page[Option[int]]]", "Limits"} {
		t.Run(of, func(t *testing.T) {
			t.Parallel()
			accepted(t, map[string]string{
				"spec.sa": `use std::encoding::json

type Server(host: string, port: int) implements json.Coded

type Limits(of: Map[string, int]) implements json.Coded

type Page[T: json.Coded](items: List[T]) implements json.Coded

law keeps(x: ` + of + `):
    require x.isKeptInJson() and x.toJson().isValid(json.deepest)
    ensure json.decode[` + of + `](json.encode(x)) == Ok(x)
`,
				"a.sa": "use std::encoding::json\n\nproof keeps(x: " + of + "):\n    json.isDecoded(x)\n",
			})
		})
	}
}

func TestMapsThatJSONCannotHold(t *testing.T) {
	t.Parallel()
	const use = "use std::encoding::json\n\n"
	const advice = "use string, or for bytes that are no text what base64.encode gives of them"
	record := func(of string) string { return use + "type A(x: " + of + ") implements json.Coded\n" }
	reads := func(of string) string {
		return use + "fn f(s: bytes) -> bool:\n    mut n = false\n    match json.decode[" + of + "](s):\n        case Ok(_): n = true\n        case Err(_): n = false\n    return n\n"
	}
	for i, c := range []refusal{
		{"its field x is a Map with keys of the type int, and only a string can be a name in Value", record("Map[int, int]")},
		{"its field x is a Map with keys of the type bytes, and only a string", record("List[Map[bytes, int]]")},
		{"its field x is bytes, and Value can hold only text; " + advice, record("Map[string, bytes]")},
		{"its field x is bytes, and Value can hold only text; " + advice, record("Option[Map[string, List[bytes]]]")},
		{"its field x has an Option in an Option", record("Map[string, Option[Option[int]]]")},
		{"its field x is a Set, which does not implement json.Coded", record("Map[string, Set[int]]")},
		{"its field x is a Map.Entry, which does not implement json.Coded", record("List[Map.Entry[string, int]]")},
		{"int does not implement StringKey", reads("Map[int, int]")},
		{"bytes does not implement StringKey", reads("Map[bytes, int]")},
		{"bytes does not implement Coded; " + advice, reads("Map[string, bytes]")},
		{"bytes does not implement Coded; " + advice, reads("Map[string, List[bytes]]")},
		{"bytes does not implement Coded; " + advice, reads("List[bytes]")},
		{"bytes does not implement Coded; " + advice, reads("bytes")},
		{"u16 does not implement Coded", reads("Map[string, u16]")},
		{"Map[string, Set[int]] does not implement Coded", reads("Map[string, Set[int]]")},
		// Promises see the list of its entries as the Map, so code must not have such a list there.
		{"Map.Entry[string, int] does not implement Coded", reads("List[Map.Entry[string, int]]")},
		{"Map.Entry[string, int] does not implement Coded", use + `fn whole[T: json.Coded](x: T) -> string:
    require x.hasJson()
    return json.encode(x)

fn g(xs: List[Map.Entry[string, int]]) -> string:
    require xs.hasJson()
    mut x = whole(xs)
    return x
`},
		{"its field x has a Map, and Content cannot hold those", "use std::encoding::xml\n\ntype A(x: Map[string, int]) implements xml.Coded\n"},
		{"its field x has a Map, and OptionValue cannot hold those", "use std::cli\n\ntype A(x: Map[string, int]) implements cli.Coded\n"},
		{"its field x has a Map, and Value cannot hold those", "use std::sql\n\ntype A(x: Map[string, int]) implements sql.Coded\n"},
	} {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			t.Parallel()
			if d := check(t, map[string]string{"a.sa": c.code}).Diagnostics; len(d) == 0 || !strings.Contains(d[0].Error(), c.says) {
				t.Errorf("%v, not %s", d, c.says)
			}
		})
	}
}

const mapsInJSON = `use std::encoding::json

type Shop(name: string, stock: Map[string, u16], notes: Option[Map[string, List[string]]]) implements json.Coded

type Tree(name: string, below: Map[string, Tree]) implements json.Coded

fn again[T: json.Coded](mut out: bytes, text: bytes):
    match json.decode[T](text):
        case Ok(x):
            if x.hasJson():
                out.append(json.encode(x))
        case Err(why): out.append(why.text())
    out.push('\n')

impl run(n: int) -> bytes:
    mut out: bytes = []
    again[Map[string, int]](mut out, "{\"b\": 1, \"a\": 2, \"\\u00e9\": 3, \"\": 4}")
    again[Map[string, int]](mut out, "{}")
    again[Map[string, int]](mut out, "{\"b\": 1, \"a\": 2, \"b\": 1}")
    again[Map[string, int]](mut out, "[]")
    again[Map[string, int]](mut out, "{\"b\": 1, \"a\": null}")
    again[Map[string, Option[int]]](mut out, "{\"b\": 1, \"a\": null}")
    again[List[Map[string, List[int]]]](mut out, "[{}, {\"x\": [1]}, {\"y\": [1, \"z\"]}]")
    again[Shop](mut out, "{\"name\": \"s\", \"stock\": {\"z\": 1, \"a\": 65}, \"notes\": {\"z\": [\"!\"]}}")
    again[Shop](mut out, "{\"name\": \"s\", \"stock\": {}, \"notes\": null}")
    again[Shop](mut out, "{\"name\": \"s\", \"stock\": {\"z\": 1, \"y\": 65536}}")
    again[Shop](mut out, "{\"name\": \"s\", \"stock\": {\"z\": 1, \"\\u007a\": 2}}")
    again[Shop](mut out, "{\"name\": \"s\", \"stock\": [1]}")
    again[Tree](mut out, "{\"name\": \"a\", \"below\": {\"x\": {\"name\": \"b\", \"below\": {}}, \"w\": {\"name\": \"c\", \"below\": {}}}}")
    again[Tree](mut out, "{\"name\": \"a\", \"below\": {\"x\": {\"name\": \"b\", \"below\": 3}}}")
    out.append(json.encode({"ann": n, "bob": 25}))
    odd = {"x": 0.0 / 0.0}
    out.append(" bad" if odd.hasJson() else " no JSON")
    return out
`

const mapsWritten = `{"b":1,"a":2,"é":3,"":4}
{}
at 22: b is there more than once
at 0: it is not an object
at 14: a is not a whole number
{"b":1,"a":null}
at 27: [2].y[1] is not a whole number
{"name":"s","stock":{"z":1,"a":65},"notes":{"z":["!"]}}
{"name":"s","stock":{}}
at 37: stock.y is not a whole number from 0 to 65535
at 42: stock.z is there more than once
at 23: stock is not an object
{"name":"a","below":{"x":{"name":"b","below":{}},"w":{"name":"c","below":{}}}}
at 52: below.x.below is not an object
{"ann":7,"bob":25} no JSON`

func TestMapsInJSONRun(t *testing.T) {
	t.Parallel()
	t.Run("compiled", func(t *testing.T) {
		t.Parallel()
		runsAlike(t, codedRun, mapsInJSON, mapsWritten)
	})
	t.Run("interpreted", func(t *testing.T) {
		t.Parallel()
		prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": codedRun, "a.sa": mapsInJSON}, Shown: true}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		out, err := interp.Run(prog, prog.Fn("run"), []*interp.Value{interp.IntValue(7)})
		if err != nil {
			t.Fatal(err)
		}
		if got, _ := out.Bytes(); got != mapsWritten {
			t.Errorf("%s\nnot\n%s", got, mapsWritten)
		}
	})
}

// Go reads the same names in the same order, with the same values, from a text and from
// what is written of the Map that it gives.
func TestMapsInJSONAreReadByGo(t *testing.T) {
	t.Parallel()
	exe := program(t, `use std::encoding::json

type Doc(many: Map[string, List[Map[string, Option[int]]]], other: Map[string, string]) implements json.Coded

fn again[T: json.Coded](mut out: bytes, text: bytes):
    match json.decode[T](text):
        case Ok(x):
            if x.hasJson():
                out.append(json.encode(x))
        case Err(why): out.append(why.text())

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    again[Map[string, List[Map[string, Option[int]]]]](mut out, s)
    out.push(0)
    mut doc: bytes = "{\"many\": ".clone()
    doc.append(s)
    doc.append(", \"other\": {\"b\": \"\", \"a\": \"x\"}}")
    again[Doc](mut out, doc)
    return out
`, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	random := rand.New(rand.NewPCG(11, 3))
	pieces := []string{"a", "b", "\"", "\\", "\n", "é", "漢", "😀", "\x01", "<"}
	twice := false
	name := func(seen map[string]bool) string {
		s := ""
		for range random.IntN(4) {
			s += pieces[random.IntN(len(pieces))]
		}
		twice = twice || seen[s]
		seen[s] = true
		out, err := json.Marshal(s)
		if err != nil {
			t.Fatal(err)
		}
		return string(out)
	}
	object := func(most int, value func() string) string {
		seen, parts := map[string]bool{}, []string{}
		for range random.IntN(most) {
			parts = append(parts, name(seen)+": "+value())
		}
		return "{" + strings.Join(parts, ", ") + "}"
	}
	tokens := func(s string) (out []string) {
		d := json.NewDecoder(bytes.NewReader([]byte(s)))
		d.UseNumber()
		for {
			x, err := d.Token()
			if err == io.EOF {
				return out
			}
			if err != nil {
				t.Fatalf("%v: %q", err, s)
			}
			out = append(out, fmt.Sprintf("%T %v", x, x))
		}
	}
	refused, kept := 0, 0
	for range 150 {
		twice = false
		text := object(6, func() string {
			var items []string
			for range random.IntN(3) {
				items = append(items, object(4, func() string {
					if random.IntN(4) == 0 {
						return "null"
					}
					return fmt.Sprint(random.Int64() - random.Int64())
				}))
			}
			return "[" + strings.Join(items, ", ") + "]"
		})
		in := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(in, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := output(t, exe, in)
		if err != nil {
			t.Fatal(err)
		}
		whole, field, _ := strings.Cut(out, "\x00")
		if twice {
			refused++
			for _, s := range []string{whole, field} {
				if !strings.HasSuffix(s, " is there more than once") {
					t.Errorf("%s gives %s", text, s)
				}
			}
			continue
		}
		kept++
		if want := tokens(text); !slices.Equal(tokens(whole), want) {
			t.Errorf("%s gives %s", text, whole)
		} else if !slices.Equal(tokens(field), tokens(`{"many":`+text+`,"other":{"b":"","a":"x"}}`)) {
			t.Errorf("%s gives %s", text, field)
		}
	}
	if refused < 10 || kept < 50 {
		t.Errorf("%d with a name that is there twice, and %d without", refused, kept)
	}
}

// What people see of a value, and an element of XML, can be of a type of the language too.
func TestOtherFormatsHoldTypesOfTheLanguage(t *testing.T) {
	t.Parallel()
	runsAlike(t, codedRun, `use std::encoding::xml
use std::text::format
use std::time

type Lamp(on: bool, by: Map[string, List[int]]) implements format.Shown

type Page[T: xml.Coded](items: List[T], last: Option[T]) implements xml.Coded

fn again[T: xml.Coded](mut out: bytes, text: bytes):
    if len(text) < 1000:
        match xml.decode[T](text):
            case Ok(x):
                match xml.encode(x, "c"):
                    case Some(s): out.append(s)
                    case None: out.append("no XML")
            case Err(why): out.append(why.text())
    out.push('\n')

impl run(n: int) -> bytes:
    mut out: bytes = []
    raw: bytes = "\xff"
    numbers: List[Option[int]] = [Some(n), None]
    out.append(f"{format.show([1, 2])} {format.show(numbers)} {format.show(raw)} {format.show("é")} {format.show(0.5)}\n")
    out.append(f"{format.show({"b": true, "a\"": false})} {format.show(time.second)}\n")
    out.append(f"{format.show([Lamp(true, {"x": [n]})])}\n")
    again[List[int]](mut out, "<c><item>1</item><item>2</item></c>")
    again[List[int]](mut out, "<c><item>1</item><item>x</item></c>")
    again[int](mut out, "<c>42</c>")
    again[bool](mut out, "<c>yes</c>")
    again[string](mut out, "<c>&lt;</c>")
    again[Page[f64]](mut out, "<c><items><item>1.5</item></items><last>2</last></c>")
    again[List[Page[List[string]]]](mut out, "<c><item><items><item><item>a</item></item></items></item></c>")
    return out
`, `[1, 2] [7, None] "\xff" "é" 0.5
{"b": true, "a\"": false} 1s
[Lamp(on: true, by: {"x": [7]})]
<c><item>1</item><item>2</item></c>
at 17: [1] is not a whole number
<c>42</c>
at 0: it is not true or false
<c>&lt;</c>
<c><items><item>1.5</item></items><last>2</last></c>
<c><item><items><item><item>a</item></item></items></item></c>`)
}
