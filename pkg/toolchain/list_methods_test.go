package toolchain

import "testing"

// Methods of a list read alike in promises and code, for bytes as for any other list, and
// what code gives is what the promises say. Code for any T gives the same for u8.
//
// [spec: lists/methods-without-a-use-line]
func TestMethodsOfLists(t *testing.T) {
	t.Parallel()
	runsAlike(t, `fn run(n: int) -> bytes:
    ensure true

type Person(name: string, age: int)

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
