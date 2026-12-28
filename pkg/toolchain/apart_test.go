package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

// What is changed behind a Shared may first be copied, as others own it too, and then the Shared
// has another address. This gave 1 up to 0.6.0: who called change went on with the old one.
func TestAChangeBehindASharedIsSeen(t *testing.T) {
	t.Parallel()
	runsAlike(t, `type Room(xs: List[int]) implements Clone
fn change(mut rooms: List[Shared[Room]], size: int, depth: int):
    require len(rooms) == 1 and len(rooms[0].value.xs) == 1
    ensure len(rooms) == 1 and rooms[0].value.xs == [size]
    decreases depth
fn run(n: int) -> int:
    ensure result == 5
`, `impl change(mut rooms: view List[Shared[Room]], size: int, depth: int):
    decreases depth
    if depth > 0:
        change(mut rooms, size, depth - 1)
    else:
        rooms[0].value.xs[0] = size
impl run(n: int) -> int:
    mut rooms = [Shared.new(Room([1]))]
    other = rooms[0].clone()
    before = rooms[0].value.xs[0]
    change(mut rooms, 5, n)
    return rooms[0].value.xs[0] if before == other.value.xs[0] else 5
`, "5")
}

const rooms = `type Shelf(xs: List[int], n: int) implements Clone:
    fn grow(mut self, k: int):
        self.xs[0] = k
        self.n = k

type Room(xs: List[int], n: int, more: List[Shelf]) implements Clone:
    fn grow(mut self, k: int):
        self.xs[0] = k
        self.n = k

type Has(s: PART, n: int) implements Clone

type Lists(ss: List[PART], n: int) implements Clone

type Whole(n: int, has: Has) implements Clone

type Table(list: List[HELD], n: int) implements Clone

fn room() -> Room:
    return Room([1, 2], 3, [Shelf([4], 5)])

fn put(mut xs: List[int], k: int):
    xs[0] = k
    xs.push(k)

fn fill(mut xs: view List[int], k: int, d: int):
    decreases d
    if d > 0:
        fill(mut xs, k, d - 1)
    else:
        xs[0] = k

fn saw(room: Room) -> int:
    first = room.xs[0] if len(room.xs) > 0 else 9
    shelf: view Shelf = room.more[0]
    return (((first * 10 + len(room.xs)) * 10 + room.n) * 10 + shelf.xs[0]) * 10 + shelf.n

fn seen(a: List[HELD]) -> int:
    return saw(ROOM)
`

// Whoever calls a function has to hear of all that it changes, on whichever way the place is
// reached and whatever is done there. Each change is in a function that calls itself, so that it is
// not put in the place of the call. It is lent a view, so the caller goes on with the address that
// it has.
func TestChangesOnEachWay(t *testing.T) {
	t.Parallel()
	does := []string{
		"ROOM.xs[0] = 7",
		"ROOM.xs[0] += 7",
		"ROOM.n = 7",
		"ROOM.xs.push(7)",
		"ROOM.xs.append([7, 7])",
		"_ = ROOM.xs.pop()",
		"ROOM.xs.clear()",
		"ROOM.xs.truncate(1)",
		"ROOM.xs.swap(0, 1)",
		"_ = ROOM.xs.replace([7])",
		"ROOM.xs = [7]",
		"ROOM = Room([7], 7, [Shelf([7], 7)])",
		"PART = NEW",
		"_ = PART.replace(NEW)",
		"ROOM.more[0].n = 7",
		"ROOM.more[0].xs[0] = 7",
		"ROOM.more[0].xs.push(7)",
		"ROOM.more[0] = Shelf([7], 7)",
		"put(mut ROOM.xs, 7)",
		"put(mut ROOM.more[0].xs, 7)",
		"fill(mut ROOM.xs, 7, d)",
		"fill(mut ROOM.more[0].xs, 7, d)",
		"ROOM.grow(7)",
		"ROOM.more[0].grow(7)",
	}
	for _, part := range []struct{ name, kind, new, room string }{
		{"a Shared", "Shared[Room]", "Shared.new(room())", "PART.value"},
		{"a Shared in a Shared", "Shared[Shared[Room]]", "Shared.new(Shared.new(room()))", "PART.value.value"},
		{"a record", "Room", "room()", "PART"},
	} {
		for _, way := range []struct{ name, held, made, to string }{
			{"an element", "PART", "NEW", "a[0]"},
			{"a field", "Has", "Has(NEW, 1)", "a[0].s"},
			{"a field of a field", "Whole", "Whole(1, Has(NEW, 1))", "a[0].has.s"},
			{"a list", "List[PART]", "[NEW]", "a[0][0]"},
			{"a list in a field", "Lists", "Lists([NEW], 1)", "a[0].ss[0]"},
			{"in a Shared", "Shared[Has]", "Shared.new(Has(NEW, 1))", "a[0].value.s"},
			{"in a list in a Shared", "Shared[Lists]", "Shared.new(Lists([NEW], 1))", "a[0].value.ss[0]"},
		} {
			t.Run(part.name+", "+way.name, func(t *testing.T) {
				t.Parallel()
				// Each of these may have the ones behind it in what it stands for.
				names := []string{"HELD", way.held, "MADE", way.made, "ROOM", part.room, "NEW", part.new}
				write := func(s string) string {
					for i := 0; i < len(names); i += 2 {
						s = strings.ReplaceAll(s, names[i], names[i+1])
					}
					return s
				}
				kinds := strings.NewReplacer("PART,", part.kind+",", "PART]", part.kind+"]", "[HELD]", "["+strings.ReplaceAll(way.held, "PART", part.kind)+"]")
				place := func(s string) string { return strings.ReplaceAll(write(s), "PART", way.to) }
				var code, calls strings.Builder
				code.WriteString(place(kinds.Replace(rooms)))
				for i, do := range does {
					name := "change" + string(rune('A'+i))
					code.WriteString(place(kinds.Replace(`
fn ` + name + `(mut a: view List[HELD], d: int):
    decreases d
    if d > 0:
        ` + name + `(mut a, d - 1)
    else:
        ` + do + "\n")))
					calls.WriteString(place(kinds.Replace(strings.ReplaceAll(`    if len(xs) >= 0:
        mut a: List[HELD] = [MADE]
        b = a.clone()
        out.push(seen(a))
        CHANGE(mut a, len(xs))
        out.push(seen(a))
        out.push(seen(b))
        mut table = Table(b, 1)
        c = table.list.clone()
        out.push(seen(table.list))
        CHANGE(mut table.list, len(xs))
        out.push(seen(table.list))
        out.push(seen(c))
`, "CHANGE", name))))
				}
				code.WriteString("\nimpl f(xs: List[int]) -> List[int]:\n    mut out: List[int] = []\n" + calls.String() + "    return out\n")
				if wrong, ran := unlike(t, filepath.Join(t.TempDir(), "f"), code.String(), nil, false, native.Options{CheckMemory: true, Target: tested(t)}); wrong != "" || !ran {
					t.Error(wrong)
				}
			})
		}
	}
}
