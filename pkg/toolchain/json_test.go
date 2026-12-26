package toolchain

import (
	"encoding/json"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strconv"
	"testing"
)

const users = `use std.encoding.json
use std.strconv

type User(name: Bytes, age: int, height: float, admin: bool, friends: List[User])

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

fn show(mut out: Bytes, u: User, deep: int):
    ensure true
    decreases deep
    out.append(u.name)
    out.push(' ')
    strconv.appendInt(mut out, u.age)
    out.push(' ')
    strconv.appendInt(mut out, float.bits(u.height) // 2)
    out.push('+' if u.admin else '-')
    if deep > 0:
        for i in range(len(u.friends)):
            out.push('(')
            show(mut out, u.friends[i], deep - 1)
            out.push(')')

impl f(s: Bytes) -> Bytes:
    mut out: Bytes = []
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
	exe := program(t, users, "fn f(s: Bytes) -> Bytes:\n    ensure true\n", "f")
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
