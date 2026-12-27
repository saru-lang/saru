package toolchain

import (
	"strings"
	"testing"
)

// A format can say for which numbers it has something. What the compiler writes to ask
// for that takes numbers with less room as they are stored, wherever they stand, and
// says what the promise does.
func TestNarrowNumbersThatAFormatMayNotHave(t *testing.T) {
	t.Parallel()
	const head = `type Pair(name: string, value: Out)

type Out(n: int):
    fn fromInt(n: int) -> Out:
        return Out(n)

    fn hasInt(n: int) -> bool:
        return n < 100

    fn none() -> Out:
        return Out(0)

    fn fromList(items: List[Out]) -> Out:
        return Out(len(items))

    fn fromMembers(members: List[Pair]) -> Out:
        return Out(len(members))

    fn fromRecord(names: List[string], parts: List[Option[Out]]) -> Out:
        return Out(len(names) - len(parts))

interface Outer by Out:
    fn out(self) -> Out
    fn fits(self) -> bool

`
	const fields = "a: List[NUMBER], b: Option[NUMBER], c: Map[string, NUMBER], d: Map[string, List[NUMBER]], e: List[Map[string, NUMBER]], f: Option[Map[string, NUMBER]], g: List[Option[NUMBER]]"
	const run = `impl run(n: int) -> bytes:
    mut out: bytes = []
    for k in range(2):
        for at in range(8):
            a = made(fn(i) = (100 if k == 1 else 99) if i == at else 1)
            out.append("y" if a.fits() else "n")
        out.push(' ')
    return out

fn made(of: fn(int) -> u16) -> A:
    return A([1, of(0)], Some(of(1)), {"x": 1, "y": of(2)}, {"x": [1, of(3)]}, [{"x": of(4)}], Some({"x": of(5)}), [None, Some(of(6))])
`
	const promise = "fn run(n: int) -> bytes:\n    ensure true\n"
	narrow, wide := strings.ReplaceAll(fields, "NUMBER", "u16"), strings.ReplaceAll(fields, "NUMBER", "int")
	stored := "impl A:\n    " + strings.ReplaceAll(narrow, "], ", "]\n    ") + "\n\n"
	const want = "yyyyyyyy nnnnnnny"
	t.Run("in the code", func(t *testing.T) {
		t.Parallel()
		runsAlike(t, promise, head+"type A("+narrow+") implements Outer\n\n"+run, want)
	})
	t.Run("in the promises", func(t *testing.T) {
		t.Parallel()
		runsAlike(t, head+"type A("+wide+") implements Outer\n\n"+promise, stored+run, want)
	})
	t.Run("in a choice", func(t *testing.T) {
		t.Parallel()
		accepted(t, map[string]string{"a.sa": strings.Replace(head, "interface Outer", `type Case(n: int):
    fn fromCase(name: string, fields: Option[Out]) -> Case:
        return Case(fields.value.n if fields is Some else len(name.bytes))

interface Outer`, 1) + `interface Cased by Case:
    fn told(self) -> Case
    fn may(self) -> bool

type B = No | One(a: Map[string, u16], b: Option[u8]) implements Cased
`})
	})
}
