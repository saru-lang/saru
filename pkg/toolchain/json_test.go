package toolchain

import (
	"encoding/csv"
	"encoding/json"
	"encoding/xml"
	"fmt"
	"math"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
)

const users = `use std::encoding::json
use std::strconv

type User(name: string, age: int, height: f64, admin: bool, friends: List[User])

fn user(v: json.Value, deep: int) -> Option[User]:
    ensure true
    decreases deep
    mut friends: List[User] = []
    if deep > 0:
        given = json.member(v, "friends")
        if not (given is json.Null):
            items = try json.asList(given)
            for i in range(len(items)):
                friends.push(try user(items[i], deep - 1))
    name = try json.asText(json.member(v, "name"))
    age = try json.asInt(json.member(v, "age"))
    height = try json.asFloat(json.member(v, "height"))
    admin = try json.asBool(json.member(v, "admin"))
    return Some(User(name.clone(), age, height, admin, friends))

fn show(mut out: bytes, u: User, deep: int):
    ensure true
    decreases deep
    out.append(u.name)
    out.push(' ')
    strconv.appendInt(mut out, u.age)
    out.push(' ')
    strconv.appendInt(mut out, f64.bits(u.height) // 2)
    out.push('+' if u.admin else '-')
    if deep > 0:
        for i in range(len(u.friends)):
            out.push('(')
            show(mut out, u.friends[i], deep - 1)
            out.push(')')

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) >= 0x100000000:
        return out
    match json.read(s):
        case Ok(v):
            match user(v, 10):
                case Some(u):
                    show(mut out, u, 10)
                case None:
                    out.append("another")
        case Err(_):
            out.append("bad")
    return out
`

// A type of the program is made of a value as Go's Unmarshal makes one, except
// that nothing is left out in silence.
func TestJSONAsATypeOfTheProgram(t *testing.T) {
	t.Parallel()
	type user struct {
		Name    string
		Age     int
		Height  float64
		Admin   bool
		Friends []user
	}
	var show func(u user) string
	show = func(u user) string {
		sign := "-"
		if u.Admin {
			sign = "+"
		}
		s := fmt.Sprintf("%s %d %d%s", u.Name, u.Age, math.Float64bits(u.Height)/2, sign)
		for _, f := range u.Friends {
			s += "(" + show(f) + ")"
		}
		return s
	}
	exe := program(t, users, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	one := func(name, age, height, more string) string {
		return fmt.Sprintf(`{"name": %s, "age": %s, "height": %s, "admin": true%s}`, name, age, height, more)
	}
	for _, s := range []string{
		one(`"a\u00e9\n"`, "-7", "1.75", ""),
		one(`"b"`, strconv.Itoa(math.MaxInt64), "1e-320", `, "more": [1]`),
		one(`"c"`, strconv.Itoa(math.MinInt64), "17", `, "friends": [`+one(`""`, "0", "0.1", "")+","+one(`"x"`, "1", "-2E5", `, "friends": []`)+`]`),
		one(`"d"`, "9223372036854775808", "1", ""), // these say something else than a user
		one(`"d"`, "1.5", "1", ""),
		one(`"d"`, "1", "1e999", ""),
		one("1", "1", "1", ""),
		one(`"d"`, `"1"`, "1", ""),
		one(`"d"`, "1", "1", `, "friends": 3`),
		`[]`,
	} {
		want := "another"
		var u user
		if err := json.Unmarshal([]byte(s), &u); err == nil {
			want = show(u)
		}
		in := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(in, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
		if got, err := output(t, exe, in); err != nil || got != want {
			t.Errorf("%s: %q, not %q, %v", s, got, want, err)
		}
	}
}

const textsInFormats = `use std::encoding::csv
use std::encoding::json
use std::encoding::xml

type Doc(item: string) implements xml.Coded

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) >= 0x100000000:
        return out
    match json.decode[List[string]](s):
        case Ok(texts):
            row = json.encode(texts)
            out.append(row)
            out.push(0)
            out.append(csv.write([texts.clone()], ';'))
            out.push(0)
            if csv.read(csv.write([texts.clone()], ';'), ';') != Ok([texts.clone()]) and len(texts) > 0:
                out.append("another table")
            for text in texts:
                match xml.encode(Doc(text.clone()), "é"):
                    case Some(doc): out.append(doc)
                    case None: out.append("none")
                out.push(0)
        case Err(why): out.append(json.text(why))
    return out
`

// Texts with characters of every length and all that has a meaning in a format, read by
// Go from what is written, and what is no UTF-8 is refused.
func TestTextsInFormatsAreReadByGo(t *testing.T) {
	t.Parallel()
	exe := program(t, textsInFormats, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f")
	runs := func(s []byte) string {
		in := filepath.Join(t.TempDir(), "in")
		if err := os.WriteFile(in, s, 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := output(t, exe, in)
		if err != nil {
			t.Fatal(err)
		}
		return out
	}
	random := rand.New(rand.NewPCG(5, 7))
	pieces := []string{"a", "\"", "\\", "/", "\n", "\r", "\t", "<", ">", "&", ";", "'", " ", "é", "漢", "😀", "\u07ff", "\ufffd", "\U0010ffff", "\x01", "\x7f"}
	texts := []string{""}
	for range 400 {
		s := ""
		for range random.IntN(9) {
			s += pieces[random.IntN(len(pieces))]
		}
		texts = append(texts, s)
	}
	in, err := json.Marshal(texts)
	if err != nil {
		t.Fatal(err)
	}
	parts := strings.Split(runs(in), "\x00")
	if len(parts) != len(texts)+3 {
		t.Fatalf("%d parts for %d texts", len(parts), len(texts))
	}
	var back []string
	if err := json.Unmarshal([]byte(parts[0]), &back); err != nil || !slices.Equal(back, texts) {
		t.Errorf("JSON: %v, %q", err, parts[0])
	}
	table := csv.NewReader(strings.NewReader(parts[1]))
	table.Comma = ';'
	// Go takes "\r\n" within quotes for "\n".
	plain := func(s string) string { return strings.ReplaceAll(s, "\r\n", "\n") }
	if row, err := table.Read(); err != nil || !slices.EqualFunc(row, texts, func(a, b string) bool { return a == plain(b) }) {
		t.Errorf("CSV: %v, %q", err, parts[1])
	}
	for i, s := range texts {
		var doc struct {
			Item string `xml:"item"`
		}
		if strings.Contains(s, "\x01") {
			if parts[i+2] != "none" {
				t.Errorf("XML has no U+0001, and %q gives %q", s, parts[i+2])
			}
		} else if err := xml.Unmarshal([]byte(parts[i+2]), &doc); err != nil || doc.Item != s {
			t.Errorf("XML: %v, %q for %q", err, parts[i+2], s)
		}
	}
	for s, want := range map[string]string{
		"[\"\xff\"]":                "at 1: this is no JSON",
		"[\"a\", \"é\xc3\"]":        "at 6: this is no JSON",
		"[\"\xed\xa0\x80\"]":        "at 1: this is no JSON",
		"[{\"\xc0\x80\": 1}]":       "at 2: this is no JSON",
		"[\"\\n\xf4\x90\x80\x80\"]": "at 1: this is no JSON",
	} {
		if got := runs([]byte(s)); got != want {
			t.Errorf("%q gives %q, not %q", s, got, want)
		}
	}
}
