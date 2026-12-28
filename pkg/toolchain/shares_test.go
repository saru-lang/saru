package toolchain

import (
	_ "embed"
	"fmt"
	"math/rand"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

const shareHead = `
use std::fs
type Table(names: List[bytes], n: int) implements Clone:
    invariant self.n >= 0
type Room(names: List[bytes], n: int) implements Clone
type Wrap(room: Shared[Room], more: List[Shared[Room]])
type Tree = Leaf | Node(left: Shared[Tree], n: int, right: Shared[Tree])
type Pack(file: fs.File, n: int)
fn change(mut names: List[bytes], r: Shared[Room]):
    names.push("x")
`

// What proofs know of shares and places.
func TestRightSharesAreProved(t *testing.T) {
	t.Parallel()
	for name, code := range map[string]string{
		"a share is its value": `
fn f(n: int) -> Shared[Room]:
    ensure result.value.n == n and len(result.value.names) == 1
    return Shared.new(Room(["a"], n))`,
		"nobody sees a change": `
fn f():
    mut a = Shared.new(Room(["a"], 1))
    b = a.clone()
    a.value.n = 2
    a.value.names.push("b")
    change(mut a.value.names, a.clone())
    assert b.value.n == 1 and len(b.value.names) == 1 and a.value.n == 2`,
		"shares in lists and in shares": `
fn f(mut w: Wrap):
    require len(w.more) > 2
    ensure w.more[1].value.n == 5 and w.room == old(w).room and w.more[0] == old(w).more[0]
    w.more[1].value.n = 5`,
		"two parts change": `
type Two(a: List[int], b: List[int]) implements Clone
fn more(mut a: List[int], mut b: List[int]):
    a.push(1)
    b.push(2)
fn f(mut s: Shared[Two]):
    more(mut s.value.a, mut s.value.b)`,
		"a tree": `
fn f(t: Shared[Tree]) -> int:
    decreases size(t)
    match t.value:
        case Leaf:
            return 0
        case Node(l, _, _):
            return f(l)`,
		"what a place has": `
fn f(place: Atomic[Table]) -> int:
    ensure result >= 0
    return place.get().value.n`,
		"a place of several owners": `
fn f(places: Shared[Atomic[Table]]) -> int:
    ensure result >= 0
    places.value.set(Table([], 3))
    return places.value.get().value.n`,
		"a place in a message": `
fn f(out: Sender[Shared[Atomic[Table]]], t: Shared[Atomic[Table]]):
    _ = out.send(t.clone())`,
		"a file for many": `
fn f(p: Shared[Pack]) -> Shared[Pack]:
    return p.clone()`,
	} {
		t.Run(name, func(t *testing.T) {
			if r := check(t, map[string]string{"a.sa": shareHead + code[1:] + "\n"}); !r.OK {
				t.Error(r.Diagnostics)
			}
		})
	}
}

func TestWrongSharesAreRejected(t *testing.T) {
	t.Parallel()
	for _, c := range []struct{ name, code, kind, says string }{
		{"a place keeps nothing", `fn f(place: Atomic[Room]):
    place.set(Room([], 3))
    t = place.get()
    assert t.value.n == 3 #!`, "unproved", ""},
		{"two looks differ", `fn f(place: Atomic[Room]):
    a = place.get()
    b = place.get()
    assert a.value.n == b.value.n #!`, "unproved", ""},
		{"a value that breaks its promise", `fn f(place: Atomic[Table], n: int):
    place.set(Table([], n)) #!`, "unproved", ""},
		{"a view", `fn f(s: Shared[view bytes]): #!
    pass`, "shared", "looks into memory"},
		{"an end of a channel", `fn f(s: Shared[Sender[int]]): #!
    pass`, "shared", "end of a channel"},
		{"an end in a place", `fn f(s: Atomic[List[Sender[int]]]): #!
    pass`, "shared", "end of a channel"},
		{"a coroutine", `fn f(s: Shared[Coroutine[int]]): #!
    pass`, "coroutine", ""},
		{"a place that holds itself", `type Ring(next: List[Shared[Atomic[Ring]]]) #!`, "shared", "hold itself"},
		{"a change that needs another file", `fn f(mut p: Shared[Pack]):
    p.value.n = 3 #!`, "owner", ""},
		{"a second place", `fn f(place: Atomic[Room]) -> Atomic[Room]:
    return place.clone() #!`, "unknown-name", "has no method clone"},
		{"a copy of what has a place", `type Has(place: Atomic[Room])
fn f(h: Has) -> Has:
    return h.clone() #!`, "shared", "one owner"},
		{"places compared", `type Has(place: Atomic[Room])
fn f(a: Has, b: Has) -> bool:
    _ = a.place.get()
    return a == b #!`, "shared", "compared"},
		{"a Shared where the value goes", `fn f(place: Atomic[int]):
    place.set(Shared.new(3)) #!`, "type", ""},
		{"a value without new", `fn f():
    _ = Shared(3) #!`, "syntax", "made with Shared.new(...)"},
		{"a place without new", `fn f():
    _ = Atomic(3) #!`, "syntax", "made with Atomic.new(...)"},
		{"the word before", `fn f():
    _ = Share(3) #!`, "unknown-name", "it is called Shared now"},
		{"the type before", `fn f(place: Latest[int]): #!
    pass`, "unknown-type", "it is called Atomic now"},
		{"moved out", `fn f(move s: Shared[Room]) -> Room:
    return s.value #!`, "moved", ""},
		{"a change while a part is in view", `fn f() -> int:
    mut s = Shared.new(Room(["a"], 1))
    v = s.value.names[0][0:1]
    s.value.n = 2
    s.value.names.clear()
    return len(v) #!`, "ended-view", ""},
		{"another part in view", `fn f() -> int:
    mut s = Shared.new(Room(["a"], 1))
    v = s.value.names[0][0:1]
    s.value.n = 2
    return len(v) #!`, "ended-view", ""},
		{"another part in view of a list", `fn f(mut w: Wrap) -> int:
    require len(w.more) > 0
    v = w.more[0].value.names[:0]
    w.more[0].value.n = 2
    return len(v) #!`, "ended-view", ""},
		{"a part read and another changed", `type Two(a: List[int], b: List[int]) implements Clone
fn more(mut a: List[int], b: List[int]):
    a.append(b)
fn f(mut s: Shared[Two]):
    more(mut s.value.a, s.value.b) #!`, "aliasing", ""},
		{"a list added to itself", `fn f(mut s: Shared[List[int]]):
    s.value.append(s.value) #!`, "aliasing", ""},
		{"its name", `type Shared.new(n: int) #!`, "reserved", ""},
		{"a nameless function", `fn apply(g: fn(int) -> int) -> int:
    return g(1)
fn f(place: Atomic[Room]) -> int:
    return apply(fn(x) = x + place.get().value.n) #!`, "shared", ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			code := shareHead + c.code + "\n"
			ds := check(t, map[string]string{"a.sa": code}).Diagnostics
			if len(ds) == 0 {
				t.Fatal("accepted")
			}
			line := 0
			for i, l := range strings.Split(code, "\n") {
				if strings.HasSuffix(l, "#!") {
					line = i + 1
				}
			}
			if d := ds[0]; d.Code != c.kind || !strings.Contains(d.Message, c.says) || d.Pos.Line != line {
				t.Errorf("got %v, not %s: %s at line %d", ds, c.kind, c.says, line)
			}
		})
	}
}

// What a place has is nothing that a function may depend on whose results promises
// speak of.
func TestPlacesGiveNoSteadyAnswer(t *testing.T) {
	t.Parallel()
	const reads = `
fn look(n: int) -> int:
    place = Atomic.new(n)
    return place.get().value
`
	r := check(t, map[string]string{"spec.sa": "fn g(n: int) -> int:\n    ensure true\nlaw same(n: int):\n    ensure g(n) == g(n)\n", "a.sa": reads + "impl g(n: int) -> int:\n    return look(n)\nproof same(n: int):\n    pass\n"})
	if len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != "effect" {
		t.Errorf("in a promise: %v", r.Diagnostics)
	}
}

// Kind 0 has readers and one that replaces the value, 1 two places with the same
// value, 2 shares that other coroutines give up, 3 more places than marks, 4 copies
// that change, and 5 trees with parts in common.
//
//go:embed testdata/places.sa
var placesCode string

// Races show seldom, so the same program runs many times.
func TestLatest(t *testing.T) {
	t.Parallel()
	exe := program(t, placesCode, "fn places(kind: int, n: int) -> int:\n    ensure true\n", "places")
	for kind := range 6 {
		for _, n := range []string{"40", "2000"} {
			t.Run(fmt.Sprint(kind, " ", n), func(t *testing.T) {
				for range 60 {
					if got, err := output(t, exe, fmt.Sprint(kind), n); err != nil || strings.TrimSpace(got) != "6" {
						t.Fatalf("got %s, %v", got, err)
					}
				}
			})
		}
	}
}

// Neither a type nor a coroutine has to say that a program makes a place.
func TestPlaceAlone(t *testing.T) {
	t.Parallel()
	exe := program(t, `
impl f(n: int) -> int:
    place = Atomic.new(n)
    first = place.get()
    place.set(7)
    second = place.get()
    return 6 if first.value == n and second.value == 7 else 0
`, "fn f(n: int) -> int:\n    ensure true\n", "f")
	if got, err := output(t, exe, "5"); err != nil || strings.TrimSpace(got) != "6" {
		t.Errorf("got %s, %v", got, err)
	}
}

const randomShares = `
type Room(names: List[bytes], n: int, next: List[Shared[Room]]) implements Clone
fn text(n: int) -> bytes:
    mut out: bytes = []
    for i in range(n % 7 if n > 0 else 0):
        out.push('a' + i)
    return out
fn room(n: int) -> Shared[Room]:
    return Shared.new(Room([text(n)], n, []))
fn name(mut names: List[bytes], from: Shared[Room], n: int):
    names.push(text(from.value.n))
    names.push(text(n))
fn hang(mut r: Room, move other: Shared[Room]):
    if len(r.next) < 3:
        r.next.push(other)
fn show(r: Shared[Room], mut out: List[int], deep: int):
    decreases deep
    if deep <= 0:
        return
    out.push(r.value.n)
    for i in range(len(r.value.names)):
        out.push(len(r.value.names[i]))
    for i in range(len(r.value.next)):
        show(r.value.next[i], mut out, deep - 1)
`

// Whatever is done to shares, each keeps its own value, all are freed, and a
// coroutine that runs out of memory on the way frees them as well.
func TestRandomShares(t *testing.T) {
	t.Parallel()
	target := tested(t)
	for seed := range 60 {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			r := rand.New(rand.NewSource(int64(seed)))
			var b strings.Builder
			b.WriteString(randomShares + "\nimpl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n")
			vars := []string{"a", "b", "c", "d"}
			for i, v := range vars {
				fmt.Fprintf(&b, "    mut %s = room(%d)\n", v, i)
			}
			for i := range 5 + r.Intn(40) {
				x, y := vars[r.Intn(4)], vars[r.Intn(4)]
				in := x + ".value"
				if r.Intn(3) == 0 {
					fmt.Fprintf(&b, "    if len(%s.next) > 0:\n    ", in)
					in += ".next[0].value"
				}
				line := []string{
					fmt.Sprintf("%s = %s.clone()", x, y),
					fmt.Sprintf("%s.n = %d", in, 1000+i),
					fmt.Sprintf("%s.names.push(text(%d))", in, i),
					fmt.Sprintf("name(mut %s.names, %s.clone(), %d)", in, x, i),
					fmt.Sprintf("hang(mut %s, %s.clone())", in, y),
					fmt.Sprintf("%s.names[0] = text(%d)", in, 100000+i),
					fmt.Sprintf("%s.next.clear()", in),
					fmt.Sprintf("%s.next.push(%s.clone())", in, x),
					fmt.Sprintf("out.push(1 if %s == %s else 0)", x, y),
				}[r.Intn(9)]
				fmt.Fprintf(&b, "    %s\n", line)
			}
			for _, v := range vars {
				fmt.Fprintf(&b, "    show(%s, mut out, 4)\n", v)
			}
			b.WriteString("    return out\n")
			exe := filepath.Join(t.TempDir(), "f")
			for _, starves := range []bool{false, true} {
				if wrong, ran := unlike(t, exe, b.String(), nil, starves, native.Options{CheckMemory: true, Target: target, Starve: starves}); wrong != "" || !ran {
					t.Errorf("seed %d: %s\n%s", seed, wrong, b.String())
				}
			}
		})
	}
}
