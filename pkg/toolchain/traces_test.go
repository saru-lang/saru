package toolchain

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

// The prover says by pkg/core/leaves.go where values end, and pkg/ir ends them. These tests hold
// the two against each other: a Door writes its letter when it is given up and adds it to
// effects, and what a program writes has to be what is proved of it, in the same order.
const traced = `use std::fs::disk
use std::internal::syscall

type Door(name: int, note: bytes)

impl Door:
    name: int
    note: bytes

    fn new(name: int) -> Door:
        require 0 <= name < 256
        ensure result.name == name and effects == []
        return Door(name, [name])

    fn drop(self):
        ensure effects == [mark(self.name)]
        _ = syscall.put(1, self.note)
        proof:
            effects += [mark(self.name)]

type Room(door: Door, other: Option[Door])

type Thing = One(door: Door) | Two(left: Door, right: Option[Door]) | Nought

fn mark(name: int) -> effects.Effect:
    return effects.FileAccessed(disk.Closed(name))

fn say(name: int):
    require 0 <= name < 256
    ensure effects == [mark(name)]
    note: bytes = [name]
    _ = syscall.put(1, note)
    proof:
        effects += [mark(name)]

fn look(door: Door) -> int:
    ensure effects == []
    return door.name

fn lookIn(room: Room) -> int:
    ensure effects == []
    return room.door.name

fn lookAt(thing: Thing) -> int:
    ensure effects == []
    return 1 if thing is Nought else 2

fn lookFor(door: Option[Door]) -> int:
    ensure effects == []
    return 1 if door is None else 2

fn keep(move door: Door):
    ensure effects == [mark(door.name)]
    pass

fn keepRoom(move room: Room):
    ensure effects == ofRoom(room)
    pass

fn ofRoom(room: Room) -> List[effects.Effect]:
    return [mark(room.door.name)] + ofMaybe(room.other)

fn ofMaybe(door: Option[Door]) -> List[effects.Effect]:
    return [mark(door.value.name)] if door is Some else []

impl run(n: int) -> int:
    return shape(3)

`

// told gives the letters as the list of effects.
func told(letters string) string {
	var out []string
	for _, l := range letters {
		out = append(out, fmt.Sprintf("mark('%c')", l))
	}
	return "effects == [" + strings.Join(out, ", ") + "]"
}

// shaped is the program whose function shape has this body, with a promise.
func shaped(more, promise, body string) map[string]string {
	return map[string]string{
		"spec.sa": "fn run(n: int) -> int:\n    ensure true\n",
		"a.sa":    traced + more + "fn shape(n: int) -> int:\n    require n == 3\n    ensure " + promise + "\n" + body,
	}
}

// leavesTrace gives the letters that such a program writes.
func leavesTrace(t *testing.T, files map[string]string) string {
	t.Helper()
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatalf("%v\n%s", d, files["a.sa"][len(traced):])
	}
	code, err := executable(prog, prog.Fn("run"), native.Options{CheckMemory: true, Target: tested(t)})
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "run")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, "1")
	if err != nil {
		t.Fatalf("%v\n%s", err, files["a.sa"][len(traced):])
	}
	return strings.Trim(out, "0123456789-\n")
}

// proves says whether all that such a program promises is proved.
func proves(t *testing.T, files map[string]string) (bool, string) {
	t.Helper()
	prog, d := frontend.Load(&frontend.Package{Files: files, Std: true, Shown: true}, std.Module)
	if d != nil {
		t.Fatalf("%v\n%s", d, files["a.sa"][len(traced):])
	}
	r, err := verify.Verify(prog, verify.Options{Proofs: t.TempDir(), StdProved: true, Only: "shape"})
	if err != nil {
		t.Fatal(err)
	}
	return len(r.Failures) == 0, fmt.Sprint(r.Failures)
}

func TestWhatIsGivenUpIsWhatIsProved(t *testing.T) {
	t.Parallel()
	for name, c := range map[string]struct {
		more, body, trace string
		// open says that a proof knows nothing of what is done, and says what else it knows.
		open bool
		says string
	}{
		"at the end":             {body: "    a = Door.new('a')\n    b = Door.new('b')\n    return look(a) + look(b)\n", trace: "ab"},
		"fields in their order":  {body: "    room = Room(Door.new('a'), Some(Door.new('b')))\n    return lookIn(room)\n", trace: "ab"},
		"an Option with nothing": {body: "    room = Room(Door.new('a'), None)\n    return lookIn(room)\n", trace: "a"},
		"a choice":               {body: "    thing = Two(Door.new('a'), Some(Door.new('b')))\n    other = One(Door.new('c'))\n    nought: Thing = Nought\n    return lookAt(thing) + lookAt(other) + lookAt(nought)\n", trace: "cab"},
		"an early return":        {body: "    a = Door.new('a')\n    if n > 2:\n        b = Door.new('b')\n        return look(b)\n    c = Door.new('c')\n    return look(a) + look(c)\n", trace: "ab"},
		"the other way":          {body: "    a = Door.new('a')\n    if n > 3:\n        b = Door.new('b')\n        return look(b)\n    c = Door.new('c')\n    return look(a) + look(c)\n", trace: "ac"},
		"the end of a branch":    {body: "    if n > 2:\n        b = Door.new('b')\n        _ = look(b)\n    say('s')\n    return 1\n", trace: "bs"},
		"a break":                {body: "    a = Door.new('a')\n    while true:\n        invariant effects == []\n        decreases 0\n        b = Door.new('b')\n        if look(b) > 0:\n            c = Door.new('c')\n            _ = look(c)\n            break\n        return 2\n    say('s')\n    return look(a)\n", trace: "bcsa"},
		"rounds with a continue": {body: "    mut i = 0\n    while i < 3:\n        invariant 0 <= i <= 3 and effects == [mark('a' + k) for k in range(i)]\n        decreases 3 - i\n        door = Door.new('a' + i)\n        i += 1\n        if look(door) == 'b':\n            continue\n        _ = look(door)\n    assert effects == [mark('a'), mark('b'), mark('c')]\n    return i\n",
			trace: "abc"},
		"a value replaced":          {body: "    mut a = Door.new('a')\n    _ = look(a)\n    a = Door.new('b')\n    say('s')\n    return look(a)\n", trace: "asb"},
		"a field replaced":          {body: "    mut room = Room(Door.new('a'), Some(Door.new('b')))\n    room.other = Some(Door.new('c'))\n    say('s')\n    room.door = Door.new('d')\n    room.other = None\n    say('t')\n    return lookIn(room)\n", trace: "bsactd"},
		"replaced by itself, moved": {body: "    mut a = Door.new('a')\n    b = a\n    a = Door.new('c')\n    say('s')\n    return look(a) + look(b)\n", trace: "sca"},
		"moved to a function":       {body: "    a = Door.new('a')\n    b = Door.new('b')\n    keep(a)\n    say('s')\n    return look(b)\n", trace: "asb"},
		"moved on one way":          {body: "    a = Door.new('a')\n    if n > 3:\n        keep(a)\n    say('s')\n    return 1\n", trace: "as"},
		"a part moved out":          {body: "    room = Room(Door.new('a'), Some(Door.new('b')))\n    door = room.door\n    say('s')\n    return look(door)\n", trace: "sab"},
		"a part given away":         {body: "    room = Room(Door.new('a'), Some(Door.new('b')))\n    keep(room.door)\n    say('s')\n    return 1\n", trace: "asb"},
		"taken apart by a match":    {body: "    thing = Two(Door.new('a'), Some(Door.new('b')))\n    match move thing:\n        case One(door):\n            return look(door)\n        case Two(left, _):\n            say('s')\n            return look(left)\n        case Nought:\n            return 0\n", trace: "sba"},
		"parts without a name in two that are within each other": {body: "    thing = One(Door.new('a'))\n    maybe = Some(Door.new('b'))\n    match move thing:\n        case One(_):\n            match move maybe:\n                case Some(_): say('s')\n                case None: say('t')\n            say('u')\n        case _: pass\n    return 1\n", trace: "sbua"},
		"nobody names it":                          {body: "    _ = Door.new('a')\n    say('s')\n    _ = Room(Door.new('b'), Some(Door.new('c')))\n    say('t')\n    return 1\n", trace: "stabc"},
		"within an expression":                     {body: "    x = look(Door.new('a')) + look(Door.new('b'))\n    say('s')\n    return x\n", trace: "bas"},
		"taken out of an Option":                   {body: "    mut held = Some(Door.new('a'))\n    first = held.replace(None)\n    say('s')\n    held = Some(Door.new('b'))\n    return lookFor(first) + lookFor(held)\n", trace: "sab"},
		"given back":                               {more: "fn give(name: int) -> Door:\n    require 0 <= name < 256\n    ensure result.name == name and effects == [mark('x')]\n    door = Door.new(name)\n    _ = Door.new('x')\n    return door\n\n", body: "    a = give('a')\n    say('s')\n    return look(a)\n", trace: "xsa"},
		"changed by a function":                    {more: "fn change(mut room: Room):\n    ensure room.door == old(room).door and room.other is None and effects == ofMaybe(old(room).other)\n    room.other = None\n\n", body: "    mut room = Room(Door.new('a'), Some(Door.new('b')))\n    change(mut room)\n    say('s')\n    return lookIn(room)\n", trace: "bsa"},
		"by a coroutine":                           {body: "    t = spawn keep(Door.new('a'))\n    t.wait()\n    return 1\n", trace: "a", says: "effects == [effects.CoroutineStarted]"},
		"made by a coroutine, and never asked for": {more: "fn give(name: int) -> Door:\n    require 0 <= name < 256\n    ensure result.name == name and effects == []\n    return Door.new(name)\n\n", body: "    t = spawn give('a')\n    say('s')\n    _ = t.wait()\n    return 1\n", trace: "sa"},
		"a list":                   {body: "    row = [Door.new('a'), Door.new('b')]\n    return len(row)\n", trace: "ab", open: true},
		"a list emptied":           {body: "    mut row = [Door.new('a'), Door.new('b')]\n    row.clear()\n    say('s')\n    return len(row)\n", trace: "abs", open: true},
		"a list made shorter":      {body: "    mut row = [Door.new('a'), Door.new('b'), Door.new('c')]\n    row.truncate(1)\n    say('s')\n    return len(row)\n", trace: "bcsa", open: true},
		"an element replaced":      {body: "    mut row = [Door.new('a'), Door.new('b')]\n    row[1] = Door.new('c')\n    say('s')\n    return len(row)\n", trace: "bsac", open: true},
		"the last of a Shared":     {body: "    one = Shared.new(Door.new('a'))\n    two = one.clone()\n    return look(one.value) + look(two.value)\n", trace: "a", open: true},
		"an Atomic":                {body: "    now = Atomic.new(Shared.new(Door.new('a')))\n    now.set(Shared.new(Door.new('b')))\n    say('s')\n    return 1\n", trace: "asb", open: true},
		"a message nobody takes":   {body: "    out, inbox = Channel[Door].new(2)\n    _ = out.send(Door.new('a'))\n    out.close()\n    inbox.close()\n    say('s')\n    return 1\n", trace: "as", open: true},
		"a message that cannot go": {body: "    out, inbox = Channel[Door].new(2)\n    inbox.close()\n    _ = out.send(Door.new('a'))\n    say('s')\n    return 1\n", trace: "as", open: true},
		"a message sent":           {body: "    out, inbox = Channel[Door].new(2)\n    went = out.send(Door.new('a')) is Ok\n    say('s')\n    if went:\n        came = inbox.receive()\n        say('t')\n        return lookFor(came)\n    return 1\n", trace: "sta", open: true},
		"a value of any type":      {more: "fn hold[T](move held: T) -> int:\n    return 1\n\n", body: "    return hold(Door.new('a'))\n", trace: "a", open: true},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			if got := leavesTrace(t, shaped(c.more, "true", c.body)); got != c.trace {
				t.Errorf("the program writes %q, not %q", got, c.trace)
			}
			right := told(c.trace)
			if c.says != "" {
				right = c.says
			}
			ok, why := proves(t, shaped(c.more, right, c.body))
			if ok == c.open {
				t.Errorf("%q proved %v, not %v: %s", c.trace, ok, !c.open, why)
			}
			// What is not so must not be proved, also where little is known.
			for _, wrong := range []string{"effects == []", "not (" + right + ")"} {
				if ok, _ := proves(t, shaped(c.more, wrong, c.body)); ok {
					t.Errorf("proved, and the program writes %q: %s", c.trace, wrong)
				}
			}
		})
	}
}

// Programs that nobody thought of end their values where the proof says. PROGRAMS and SEED are
// as those of TestRandomPrograms.
func TestRandomTraces(t *testing.T) {
	t.Parallel()
	count, first := 24, 1
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	for i := range count {
		t.Run(strconv.Itoa(first+i), func(t *testing.T) {
			t.Parallel()
			g := &tracing{Rand: rand.New(rand.NewSource(int64(first + i)))}
			_, ends := g.block(1, nil, 7)
			body := g.text.String()
			if !ends {
				body += "    return 1\n"
			}
			trace := leavesTrace(t, shaped("", "true", body))
			t.Logf("%d doors, %q", g.doors, trace)
			if ok, why := proves(t, shaped("", told(trace), body)); !ok {
				t.Errorf("the program writes %q, and that is not proved: %s\n%s", trace, why, body)
			}
			if ok, _ := proves(t, shaped("", "not ("+told(trace)+")", body)); ok {
				t.Errorf("the program writes %q, and that it does not is proved\n%s", trace, body)
			}
		})
	}
}

// tracing makes such programs. Each value that has a name is looked at once, as nobody may
// leave one unread.
type tracing struct {
	*rand.Rand
	text  strings.Builder
	names int
	doors int
}

type tracedValue struct{ name, kind string }

const mostDoors = 9

func (g *tracing) line(depth int, form string, args ...any) {
	g.text.WriteString(strings.Repeat("    ", depth) + fmt.Sprintf(form, args...) + "\n")
}

func (g *tracing) door() string {
	g.doors++
	return fmt.Sprintf("Door.new('%c')", 'a'+g.doors-1)
}

func (g *tracing) maybe() string {
	if g.Intn(3) == 0 {
		return "None"
	}
	return "Some(" + g.door() + ")"
}

func (g *tracing) value(kind string) string {
	switch kind {
	case "Door":
		return g.door()
	case "Room":
		return "Room(" + g.door() + ", " + g.maybe() + ")"
	case "Thing":
		switch g.Intn(4) {
		case 0:
			return "Nought"
		case 1:
			return "One(" + g.door() + ")"
		}
		return "Two(" + g.door() + ", " + g.maybe() + ")"
	}
	return g.maybe()
}

var lookAts = map[string]string{"Door": "look", "Room": "lookIn", "Thing": "lookAt", "Option[Door]": "lookFor"}

func (g *tracing) declare(depth int, kind, value string) tracedValue {
	g.names++
	// The order in which the values of a block end goes by their names, so these come in any.
	v := tracedValue{fmt.Sprintf("%s%d", pickOf(g, "one", "two", "all", "some"), g.names), kind}
	g.line(depth, "mut %s: %s = %s", v.name, kind, value)
	g.line(depth, "_ = %s(%s)", lookAts[kind], v.name)
	return v
}

// block writes some statements about the values that it is given. It gives the names of those
// that it has moved, and says whether it returned on every way.
func (g *tracing) block(depth int, held []tracedValue, most int) (moved map[string]bool, ends bool) {
	moved, held = map[string]bool{}, slices.Clone(held)
	lose := func(more map[string]bool) {
		for n := range more {
			moved[n] = true
		}
		held = slices.DeleteFunc(held, func(v tracedValue) bool { return more[v.name] })
	}
	for range most/2 + 1 + g.Intn(most) {
		if g.doors >= mostDoors {
			break
		}
		var v tracedValue // that something is done with, if there is one
		if len(held) > 0 {
			v = held[g.Intn(len(held))]
		}
		move := func() { lose(map[string]bool{v.name: true}) }
		switch what := g.Intn(12); {
		case what < 3 || v.name == "" && what > 5 && what < 10:
			kind := pickOf(g, "Door", "Room", "Thing", "Option[Door]")
			held = append(held, g.declare(depth, kind, g.value(kind)))
		case what == 3:
			g.line(depth, "_ = %s", g.value(pickOf(g, "Door", "Room")))
		case what == 4:
			g.line(depth, "_ = look(%s)", g.door())
		case what == 5:
			g.line(depth, "say('%c')", 'n'+g.Intn(12))
		case what == 6: // another value takes the place of one, or of a part of one
			switch part := g.Intn(3); {
			case v.kind == "Room" && part == 0:
				g.line(depth, "%s.door = %s", v.name, g.door())
			case v.kind == "Room" && part == 1:
				g.line(depth, "%s.other = %s", v.name, g.maybe())
			case v.kind == "Option[Door]" && part == 0:
				held = append(held, g.declare(depth, v.kind, v.name+".replace("+g.maybe()+")"))
			default:
				g.line(depth, "%s = %s", v.name, g.value(v.kind))
			}
		case what == 7 || what == 8: // it goes to a function, or to another name
			switch part := g.Intn(3); {
			case v.kind == "Door" && part == 0:
				g.line(depth, "keep(%s)", v.name)
				move()
			case v.kind == "Room" && part == 0:
				g.line(depth, "keepRoom(%s)", v.name)
				move()
			case v.kind == "Room" && part == 1:
				move()
				held = append(held, g.declare(depth, "Door", v.name+".door"))
			default:
				move()
				held = append(held, g.declare(depth, v.kind, v.name))
			}
		case what == 9:
			if v.kind == "Door" || v.kind == "Room" {
				continue
			}
			move()
			more, all := g.match(depth, v, held)
			if lose(more); all {
				return nil, true
			}
		case what == 10:
			g.line(depth, "if n > %d:", 2+g.Intn(2))
			some, first := g.block(depth+1, held, 3)
			other, second := map[string]bool(nil), false
			if g.Intn(2) == 0 {
				g.line(depth, "else:")
				other, second = g.block(depth+1, held, 3)
			}
			lose(some)
			if lose(other); first && second {
				return nil, true
			}
		default: // a round that ends the loop, or the function, wherever it stops
			g.names++
			name := fmt.Sprintf("before%d", g.names)
			g.line(depth, "proof:")
			g.line(depth+1, "%s = effects", name)
			g.line(depth, "while true:")
			g.line(depth+1, "invariant effects == %s", name)
			g.line(depth+1, "decreases 0")
			if _, all := g.block(depth+1, nil, 3); all {
				return nil, true
			}
			g.line(depth+1, "break")
		}
		if depth > 1 && g.Intn(8) == 0 {
			g.line(depth, "return %d", g.Intn(9))
			return nil, true
		}
	}
	if depth > 1 {
		g.line(depth, "say('z')")
	}
	return moved, false
}

// match takes a value apart. A part that nobody names is given up as well.
func (g *tracing) match(depth int, v tracedValue, held []tracedValue) (moved map[string]bool, ends bool) {
	moved, ends = map[string]bool{}, true
	arm := func(form string, kinds ...string) {
		mine := slices.Clone(held)
		var names []any
		for _, k := range kinds {
			g.names++
			name := "_"
			if g.Intn(3) > 0 {
				name = fmt.Sprintf("%s%d", pickOf(g, "one", "two", "all", "some"), g.names)
				mine = append(mine, tracedValue{name, k})
			}
			names = append(names, name)
		}
		g.line(depth+1, "case "+form+":", names...)
		for _, x := range mine[len(held):] {
			g.line(depth+2, "_ = %s(%s)", lookAts[x.kind], x.name)
		}
		more, all := g.block(depth+2, held, 2)
		for n := range more {
			moved[n] = true
		}
		ends = ends && all
	}
	g.line(depth, "match move %s:", v.name)
	if v.kind == "Thing" {
		arm("One(%s)", "Door")
		arm("Two(%s, %s)", "Door", "Option[Door]")
		arm("Nought")
	} else {
		arm("Some(%s)", "Door")
		arm("None")
	}
	return moved, ends
}
