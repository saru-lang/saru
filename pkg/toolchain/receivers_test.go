package toolchain

import "testing"

// What a promise can say with a method is a matter of the type that has it, whatever other
// types of the program have a method of that name that only code can call, as big.Int has.
func TestMethodsOfOneNameAreApart(t *testing.T) {
	t.Parallel()
	const beside = "use std::math::big\n\nfn two() -> big.Int:\n    return big.Int.from(2)\n\n"
	const mark = "type Mark(n: int):\n    fn sign(self) -> int:\n        return self.n\n\n"
	for name, code := range map[string]string{
		"derived": "use std::encoding::json\n" + beside + "type N(a: u8, b: Option[u32], c: List[u16]) implements json.Coded\n",
		"in a list": beside + mark + `fn first(marks: List[Mark]) -> int:
    require len(marks) > 0
    return marks[0].sign()

fn same(marks: List[Mark]) -> int:
    require len(marks) > 0
    ensure result == first(marks)
    return first(marks)
`,
		"of a case": beside + mark + `fn signOf(mark: Option[Mark]) -> int:
    match mark:
        case Some(one):
            return one.sign()
        case None:
            return 0

fn same(n: int) -> int:
    ensure result == signOf(Some(Mark(n)))
    return n
`,
		"of a Map": "fn known(m: Map[int, int], k: int) -> bool:\n    return m.has(k)\n\nfn same(m: Map[int, int], k: int) -> bool:\n    ensure result == known(m, k)\n    return m.has(k)\n",
		"of a type that only f64 uses": mark + `type Pair[T](first: T, second: int)

fn signOf(pair: Pair[Mark]) -> int:
    return pair.first.sign()

fn same(n: int) -> int:
    ensure result == signOf(Pair(Mark(n), 1))
    return n

fn written(x: f64) -> string:
    return x.text()
`,
	} {
		t.Run(name, func(t *testing.T) { accepted(t, map[string]string{"a.sa": code}) })
	}
}
