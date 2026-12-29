package toolchain

import (
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

const sparedHead = `type Room(names: List[bytes], n: int) implements Clone
type Hall(front: Shared[Room], back: Shared[Room], names: List[bytes]) implements Clone
type Part = Nothing | One(room: Shared[Room]) | Two(left: Shared[Room], right: Shared[Room]) implements Clone

fn newRoom(n: int) -> Shared[Room]:
    return Shared.new(Room([], n))

fn see(r: Shared[Room]) -> int:
    return r.value.n % 100 + len(r.value.names) % 100

fn seeAll(rs: List[Shared[Room]]) -> int:
    mut out = 0
    for r in rs:
        out = (out + see(r)) % 1000
    return out

fn seePart(p: Part) -> int:
    match p:
        case Nothing: return 0
        case One(r): return see(r)
        case Two(a, b): return see(a) + see(b)

fn spend(move r: Shared[Room]) -> int:
    return see(r)

fn named(move r: Shared[Room]) -> Shared[Room]:
    mut out = r
    out.value.n = 7
    return out

`

const sparedSpec = "fn run(n: int) -> int:\n    ensure true\n"

// spares gives how often a program copies in its own lines, by clone() and by a change of what a
// Shared has, and what it prints. With asWritten each copy is made that the text asks for.
func spares(t *testing.T, code string, n int, asWritten bool) (clones, changes int64, out string) {
	t.Helper()
	prog, target := loaded(t, code, sparedSpec), tested(t)
	for _, all := range []bool{true, false} {
		got, err := copiesWith(prog, prog.Fn("run"), t.TempDir(), []string{strconv.Itoa(n)}, nil, ir.Trial{Clones: all, Copies: asWritten})
		if err != nil {
			t.Fatal(err)
		}
		for _, c := range got {
			if all && strings.HasPrefix(c.Pos.File, "a.sa") {
				clones += c.Times
			} else if !all {
				changes += c.Times
			}
		}
	}
	exe := filepath.Join(t.TempDir(), "run")
	made, err := executable(prog, prog.Fn("run"), native.Options{CheckMemory: true, Target: target, Trial: ir.Trial{Copies: asWritten}})
	if err != nil {
		t.Fatal(err)
	}
	if err := writeProgram(exe, made); err != nil {
		t.Fatal(err)
	}
	if out, err = output(t, exe, strconv.Itoa(n)); err != nil {
		t.Fatal(err)
	}
	return clones - changes, changes, out
}

// Each program copies a few times for each of its rounds as it is written. It has to do without,
// and each of them needs one step of ir.spare for that.
func TestCopiesThatNobodyNeeds(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		code            string // in a loop of 100 rounds, i is the number of the round
		clones, changes int64  // of a round, as it is written
		left, still     int64  // of a round, as it is made
	}{
		"the last use": {`
fn step(i: int) -> int:
    a = newRoom(i)
    b = a.clone()
    return spend(b)`, 1, 0, 0, 0},
		"the last of several in one expression": {`
fn three(a: int, b: int, move c: Shared[Room]) -> int:
    return a + b + see(named(c))
fn step(i: int) -> int:
    a = newRoom(i)
    return three(spend(a.clone()), spend(a.clone()), a.clone())`, 3, 1, 2, 0},
		"a value that the expression still reads": {`
fn both(move a: Shared[Room], b: Shared[Room]) -> int:
    return see(named(a)) + see(b)
fn step(i: int) -> int:
    a = newRoom(i)
    return both(a.clone(), a)`, 1, 1, 1, 1},
		"a field": {`
fn step(i: int) -> int:
    hall = Hall(newRoom(i), newRoom(1), [])
    front = hall.front.clone()
    back = hall.back.clone()
    return see(named(front)) + see(named(back))`, 2, 2, 0, 0},
		"a part that a match gives": {`
fn step(i: int) -> int:
    part = Two(newRoom(i), newRoom(1))
    match part:
        case Two(a, b): return see(named(a.clone())) + see(named(b.clone()))
        case _: return 0`, 2, 2, 0, 0},
		"a part of a part": {`
fn step(i: int) -> int:
    parts: List[Part] = [Two(newRoom(i), newRoom(1)), One(newRoom(2))]
    mut out = 0
    for part in parts:
        match part:
            case Two(a, _): out += see(named(a.clone()))
            case One(a): out += see(named(a.clone()))
            case Nothing: pass
    return out % 100`, 2, 2, 0, 0},
		"the elements of a list": {`
fn step(i: int) -> int:
    rooms = [newRoom(i), newRoom(1), newRoom(2)]
    mut out = 0
    for room in rooms:
        if out > 1000:
            break
        out += see(named(room.clone())) % 100
    return out`, 3, 3, 0, 0},
		"one element of a list": {`
fn step(i: int) -> int:
    rooms = [newRoom(i), newRoom(1), newRoom(2)]
    room = rooms[1].clone()
    return see(named(room))`, 1, 1, 0, 0},
		"what is in an Ok": {`
fn made(i: int) -> Result[Shared[Room], int]:
    if i < 0:
        return Err(1)
    return Ok(newRoom(i))
type Got(room: Option[Shared[Room]], names: List[bytes])
fn step(i: int) -> int:
    room = made(i)
    if room is Err:
        return 0
    got = Got(Some(newRoom(i)), ["a"])
    if got.room is None:
        return 0
    return see(named(room.value.clone())) + see(named(got.room.value.clone())) + len(got.names)`, 2, 2, 0, 0},
		"a view": {`
fn step(i: int) -> int:
    hall = Hall(newRoom(i), newRoom(1), [])
    front: view Shared[Room] = hall.front
    room = front.clone()
    return see(named(room))`, 1, 1, 0, 0},
		"where only one way needs it later": {`
fn way(n: int) -> int:
    a = newRoom(n)
    if n > 0:
        return see(named(a.clone()))
    b = named(a.clone())
    return see(b) + see(a)
fn step(i: int) -> int:
    return way(0) + way(i + 1)`, 2, 2, 1, 1},
		"on one of two ways": {`
fn step(i: int) -> int:
    a = newRoom(i)
    if i >= 0:
        return see(named(a.clone()))
    return see(a)`, 1, 1, 0, 0},
		"a small function that is lent it": {`
fn kept(r: Shared[Room]) -> Shared[Room]:
    if r.value.n < 0:
        return newRoom(1)
    return r.clone()
fn step(i: int) -> int:
    a = newRoom(i)
    b = kept(a)
    return see(named(b))`, 1, 1, 0, 0},
		"a function that always copies": {`
fn grown(r: Shared[Room], n: int) -> Shared[Room]:
    mut out = r.clone()
    for i in range(n % 3):
        out.value.n = i
    out.value.n = n
    return out
fn step(i: int) -> int:
    mut a = newRoom(i)
    a = grown(a, i)
    return see(grown(a, 3)) + see(a) % 2`, 2, 2, 1, 1},
		"a large function that always copies": {`
fn grown(r: Shared[Room], n: int) -> Shared[Room]:
    mut sum = 0
    for i in range(n % 3):
        sum = (sum * 7 + i * 3 + n % 11) % 1009
        if sum % 5 == 1:
            sum = (sum + n % 13 * 5 + i) % 1009
        else:
            sum = (sum * 3 + n % 17 * 2 + i * 5) % 1009
    mut out = r.clone()
    out.value.n = sum
    return out
fn step(i: int) -> int:
    mut a = newRoom(i)
    a = grown(a, i)
    b = grown(a, 3)
    return see(grown(b, 5)) + see(a)`, 3, 3, 1, 1},
		"a small function that others lend theirs": {`
fn kept(r: Shared[Room]) -> Shared[Room]:
    if r.value.n < 0:
        return newRoom(1)
    return r.clone()
fn step(i: int) -> int:
    a = newRoom(i)
    b = named(kept(a))
    c = named(kept(b))
    return see(a) + see(c)`, 2, 2, 1, 1},
		"an owner that nobody needs": {`
fn step(i: int) -> int:
    mut a = newRoom(i)
    was = a.clone()
    out = see(was)
    a.value.n = 3
    return out + see(a)`, 1, 1, 0, 0},
		"an owner from the round before": {`
fn step(i: int) -> int:
    mut a = newRoom(i)
    mut was = newRoom(0)
    mut out = 0
    for k in range(3):
        out = (out + see(was)) % 100
        a.value.n = k
        was = a.clone()
    return out + see(a)`, 3, 2, 3, 0},
		"what a function was given": {`
fn changed(move was: Shared[Room], mut now: Shared[Room]) -> int:
    out = see(was)
    now.value.n = 3
    return out
fn step(i: int) -> int:
    mut a = newRoom(i)
    b = a.clone()
    out = changed(b, mut a)
    return out + see(a)`, 1, 1, 1, 0},
		"a copy that is only read": {`
fn step(i: int) -> int:
    hall = Hall(newRoom(i), newRoom(1), ["a", "b"])
    return lookAt(hall)
fn lookAt(hall: Hall) -> int:
    names = hall.names.clone()
    mut out = 0
    for name in names:
        out = (out + len(name)) % 100
    return out + see(hall.front.clone())`, 2, 0, 0, 0},
		"a copy that is only read beside the other": {`
fn step(i: int) -> int:
    hall = Hall(newRoom(i), newRoom(1), ["a", "b"])
    names = hall.names.clone()
    mut out = len(hall.names)
    for name in names:
        out = (out + len(name)) % 100
    return out + len(names) + len(hall.names)`, 1, 0, 0, 0},
		"a copy that is only read while the other changes": {`
fn step(i: int) -> int:
    mut hall = Hall(newRoom(i), newRoom(1), ["a", "b"])
    names = hall.names.clone()
    hall.names.push("c")
    return len(names) + len(hall.names)`, 1, 0, 1, 0},
		"one that is needed": {`
fn step(i: int) -> int:
    a = newRoom(i)
    b = named(a.clone())
    return see(a) + see(b)`, 1, 1, 1, 1},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			const rounds = 100
			code := sparedHead + strings.TrimPrefix(c.code, "\n") + `

impl run(n: int) -> int:
    mut out = 0
    for i in range(n if n < 1000 else 0):
        out = (out * 31 + step(i) % 1000) % 100003
    return out
`
			clones, changes, want := spares(t, code, rounds, true)
			if clones != c.clones*rounds || changes != c.changes*rounds {
				t.Errorf("as it is written it makes %d copies and changes %d, not %d and %d", clones, changes, c.clones*rounds, c.changes*rounds)
			}
			clones, changes, got := spares(t, code, rounds, false)
			if clones != c.left*rounds || changes != c.still*rounds {
				t.Errorf("it makes %d copies and changes %d, not %d and %d", clones, changes, c.left*rounds, c.still*rounds)
			}
			if got != want {
				t.Errorf("it gives %s, not %s", got, want)
			}
		})
	}
}

// This is how jiku 0.4.0 ran reduce range(N) as $i ({}; .["\($i)"] = $i), down to the names. Each
// round copied the object made so far, because nested still had its input while replacements
// changed another owner of it.
const foldOfJiku = `type Value = Null | Number(n: int) | Text(s: string) | Object(members: Members) implements Clone

type Members(shared: Shared[Map[string, Value]]) implements Clone:
    fn taken(move self) -> Map[string, Value]:
        mut whole = self
        return whole.shared.value.replace(Map.new())

type Filter = Identity | Constant(value: Value) | Variable | SetPath(path: Part, new: Part) implements Clone

type Part(shared: Shared[Filter]) implements Clone

type Outcome(values: List[Value], failure: Option[Value]) implements Clone

fn one(move given: Value) -> Outcome:
    return Outcome([given], None)

fn runs(program: Filter, move input: Value, variable: Value) -> Outcome:
    match program:
        case Identity: return one(input)
        case Constant(constant): return one(constant.clone())
        case Variable: return one(variable.clone())
        case SetPath(path, new): return replacements(input.clone(), simple(path.shared.value, input.clone(), variable), simple(new.shared.value, input.clone(), variable))

fn simple(program: Filter, move input: Value, variable: Value) -> Outcome:
    match program:
        case Constant(constant): return one(constant.clone())
        case Variable: return one(variable.clone())
        case _: return one(input)

fn replacements(move input: Value, move paths: Outcome, news: Outcome) -> Outcome:
    if len(paths.values) == 1 and paths.failure is None and len(news.values) == 1 and news.failure is None:
        path = paths.values[0].clone()
        new = news.values[0].clone()
        return one(withMember(input, path, new))
    return Outcome([], None)

fn withMember(move given: Value, path: Value, move new: Value) -> Value:
    match path:
        case Number(n):
            match move given:
                case Object(members):
                    mut out = members.taken()
                    out.put(f"{n}", new)
                    return Object(Members(Shared.new(out)))
                case other: return other
        case _: return given

fn lastOf(move values: List[Value]) -> Value:
    mut rest = values
    if len(rest) == 0:
        return Null
    return rest.pop()

fn steps(program: Filter, items: List[Value], start: Value) -> Value:
    mut state = start.clone()
    for item in items:
        found = runs(program, state, item.clone())
        match move found:
            case Outcome(values, _): state = lastOf(values)
    return state

impl run(n: int) -> int:
    mut items: List[Value] = []
    for i in range(n if n < 100000 else 0):
        items.push(Number(i))
    program = SetPath(Part(Shared.new(Variable)), Part(Shared.new(Variable)))
    match steps(program, items, Object(Members(Shared.new(Map.new())))):
        case Object(members): return len(members.shared.value)
        case _: return -1
`

func TestFoldsAreLinear(t *testing.T) {
	t.Parallel()
	if _, changes, got := spares(t, foldOfJiku, 300, true); changes < 300 || strings.TrimSpace(got) != "300" {
		t.Errorf("as it is written, it gives %s and copies %d times", got, changes)
	}
	for _, n := range []int{300, 1200} {
		if _, changes, got := spares(t, foldOfJiku, n, false); changes > 1 || strings.TrimSpace(got) != strconv.Itoa(n) {
			t.Errorf("for %d it gives %s and copies %d times what a Shared has", n, got, changes)
		}
	}
}
