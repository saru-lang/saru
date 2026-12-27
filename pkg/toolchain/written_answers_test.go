package toolchain

import (
	"fmt"
	"strings"
	"testing"
)

// textsWithValues gives n texts with a value, as the elements of a list.
func textsWithValues(n int) string {
	out := make([]string, n)
	for i := range out {
		out[i] = fmt.Sprintf(`f"n%d {x} {n}"`, i)
	}
	return strings.Join(out, ", ")
}

// A function gives what its own code says, also where that is worked out from texts
// and values written there. Each of these says so of itself without any step.
//
// [spec: proving/what-is-written-out]
func TestAnswersOfWhatIsWrittenOut(t *testing.T) {
	t.Parallel()
	for _, d := range check(t, map[string]string{"a.sa": `
use std::encoding::json

type Pair(name: string, tags: List[string]) implements json.Coded

const written = json.encode(["a", "b"])
const record = json.encode(Pair("x", ["y", "z"]))
const maybe = json.encode(Some("a"))

fn first[T](xs: List[T]) -> List[T]:
    return xs[:1]

fn letter() -> string:
    return "a"

fn list() -> string:
    return json.encode(["a"])

fn named() -> string:
    xs = ["a", "b"]
    return json.encode(xs)

fn nested() -> string:
    return json.encode([["a"], ["b", "c"]])

fn ofRecord() -> string:
    return json.encode(Pair("x", ["y", "z"]))

fn ofMap() -> string:
    return json.encode({"a": "b", "c": "d"})

fn ofOption() -> string:
    return json.encode(Some("a"))

fn ofAnyType() -> List[string]:
    return first(["a", "b"])

fn ofCall() -> string:
    return json.encode([letter()])

fn ofSum() -> string:
    return json.encode(["a" + "b"])

fn ofConstants() -> List[string]:
    return [written.clone(), record.clone(), maybe.clone()]

fn withParameter(x: string) -> string:
    return json.encode(["a", x.clone()])

fn either(b: bool) -> string:
    return json.encode(["a" if b else "b"])

fn formatted(x: string, n: int) -> string:
    return json.encode([f"a{x}", f"{x}a", f"{x}", f"{n}", f"{n} of {x}{n}", f"a{3}"])

fn manyFormatted(x: string, n: int) -> List[string]:
    return [` + textsWithValues(40) + `]
`}).Diagnostics {
		t.Errorf("%s\n goal %s", d, d.Goal)
	}
}

// What a promise says a value is stands in claims in its place, so one that says
// something else is still refused.
//
// [spec: proving/what-is-written-out]
func TestOtherAnswersAreRefused(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"another text": `
fn f() -> string:
    ensure result == json.encode(["b"])
    return json.encode(["a"])`,
		"another constant": `
const a = json.encode(["a"])

fn f() -> string:
    ensure result == json.encode(["b"])
    return a.clone()`,
		"another answer of a call": `
fn g() -> string:
    return "a"

fn f() -> string:
    ensure result == "b"
    return g()`,
		"a call that does not say what it gives": `
fn g() -> string:
    ensure result.countBytes() == 1
    mut s = "a".clone()
    return s

fn f() -> string:
    ensure result == "a"
    return g()`,
		"one of many texts": `
fn f(x: string) -> List[string]:
    ensure result == [f"a{x}", f"b{x}", f"c{x}"]
    return [f"a{x}", f"c{x}", f"c{x}"]`,
		"the parts in another order": `
fn f(x: string, y: string) -> string:
    ensure result == f"{x}{y}"
    return f"{y}{x}"`,
		"a text that grew since": `
fn f(x: string) -> string:
    ensure result == f"a{x}"
    mut s = f"a{x}"
    s.append("b")
    return s`,
		"an empty value": `
fn f(x: string) -> string:
    ensure result == ""
    return f"{x}"`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ds := check(t, map[string]string{"a.sa": "use std::encoding::json\n" + code}).Diagnostics
			if len(ds) != 1 || ds[0].Code != "unproved" && ds[0].Code != "wrong" {
				t.Errorf("%v", ds)
			}
		})
	}
}
