package toolchain

import (
	"path/filepath"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// Every value has replace(x), which gives what was there. A string has a method of that name
// with two arguments, so what counts is how many there are, also where a type parameter
// stands for string. In a Map it is how a value changes that nobody can copy.
func TestEveryValueIsReplaced(t *testing.T) {
	t.Parallel()
	dir := write(t, map[string]string{"spec.sa": `fn run(count: int) -> int:
    ensure true
`, "run.sa": `use std::collections::sorted

fn put[T](mut place: T, move value: T) -> T:
    ensure result == old(place) and place == value
    return place.replace(value)

type Secret(word: string)

impl run(count: int) -> int:
    mut word: string = "a.b"
    was = put(mut word, "b.c")
    if was != "a.b":
        return 1
    own = word.replace(was)
    other = word.replace(".", "-")
    if own != "b.c" or word != "a.b" or other != "a-b":
        return 1
    mut names: Map[int, string] = Map.new()
    mut order: sorted.Map[int, string] = sorted.Map.new()
    for i in range(count if 0 < count < 10000 else 0):
        names.put(i, f"value {i}")
        order.put(i, f"value {i}")
    for i in range(count if 0 < count < 10000 else 0):
        if i < names.len() and i < order.len():
            a = names.replaceValue(i, "none")
            b = order.replaceValue(i, "none")
            wanted = f"value {i}"
            if a != wanted or b != wanted:
                return 2
    mut keys: Map[string, Secret] = Map.new()
    keys.put("a", Secret("first"))
    if keys.len() > 0:
        mut one = keys.replaceValue(0, Secret(""))
        one.word.append(" and more")
        blank = keys.replaceValue(0, one)
        again = keys.replaceValue(0, Secret(""))
        if blank.word != "" or again.word != "first and more":
            return 4
    left = "none"
    for _, _, value in names:
        if value != left:
            return 3
    return 0
`})
	exe := filepath.Join(t.TempDir(), "run")
	if r, err := Build(dir, "run", exe, native.Options{CheckMemory: true, Target: tested(t)}); err != nil || !r.OK {
		t.Fatal(err, r)
	}
	if out, err := output(t, exe, "2000"); err != nil || out != "0\n" {
		t.Errorf("%q, %v", out, err)
	}
}
