package toolchain

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/saru-lang/saru/pkg/native"
)

const lookout = `type Thing(name: bytes, parts: List[bytes]) implements Clone
type Item = Lent(thing: view Thing) | Own(thing: Thing)
type Slot(held: view bytes, own: bytes) implements Clone
type Nest(slots: List[Slot], last: Option[view bytes])
type Keeper(run: fn(int) -> int)
fn thing(n: int) -> Thing:
    return Thing(n.decimal(), ["part".clone()])
fn said(x: view bytes) -> int:
    mut out = 0
    for c in x:
        invariant 0 <= out < 1000
        out = (out * 7 + c) % 1000
    return out
fn made(given: view Thing) -> List[Item] from given:
    return [Lent(given)]
fn again(given: view Thing) -> List[Item] from given:
    inside = made(given)
    mut out: List[Item] = []
    for item in inside:
        match item:
            case Lent(one): out.push(Lent(one))
            case Own(one): out.push(Own(one.clone()))
    return out
fn first(slots: List[Slot]) -> Option[view bytes] from slots:
    for slot in slots:
        return Some(slot.held)
    return None
fn firstOwn(slots: List[Slot]) -> Option[view bytes] from slots:
    for slot in slots:
        return Some(slot.own)
    return None
fn put(mut to: List[view bytes], x: view bytes):
    to.push(x)
fn putOwn(mut to: List[view bytes], slot: Slot):
    to.push(slot.own)
fn putHeld(mut to: List[view bytes], slot: Slot):
    to.push(slot.held)
fn handed[T](move x: T) -> T from x:
    return x
fn head[T: Clone](xs: List[T]) -> Option[T] from xs:
    for x in xs:
        return Some(x.clone())
    return None
fn heldBy(slots: List[Slot], n: int) -> Option[view bytes] from slots:
    decreases n
    return first(slots) if n <= 0 else heldOr(slots, n - 1)
fn heldOr(slots: List[Slot], n: int) -> Option[view bytes] from slots:
    decreases n
    return first(slots) if n <= 0 else heldBy(slots, n - 1)
fn ownBy(slots: List[Slot], n: int) -> Option[view bytes] from slots:
    decreases n
    return first(slots) if n <= 0 else ownOr(slots, n - 1)
fn ownOr(slots: List[Slot], n: int) -> Option[view bytes] from slots:
    decreases n
    return firstOwn(slots) if n <= 0 else ownBy(slots, n - 1)
fn fill(mut to: List[view bytes], slot: Slot, n: int):
    decreases n
    if n > 0:
        fill(mut to, slot, n - 1)
    else:
        to.push(slot.own)
fn crossed(a: view bytes, b: view bytes, n: int) -> view bytes from a, b:
    decreases n
    return a if n <= 0 else crossed(b, a, n - 1)
fn turn[T](mut xs: List[T]):
    if len(xs) > 1:
        xs.swap(0, 1)
`

// A view that is read out of something looks where it did before, and one that is
// made of a part of something ends with that.
func TestViewsThatEndWithTheirOwner(t *testing.T) {
	t.Parallel()
	for name, body := range map[string]string{
		"an owned part of a choice": `
    given = thing(n)
    mut out: List[view bytes] = []
    if n > 0:
        inside = [Own(given.clone())]
        for item in inside:
            match item:
                case Lent(one): out.push(one.name)
                case Own(one): out.push(one.name)
    return said(out[0]) if len(out) > 0 else 0`,
		"an owned part of an element": `
    s = thing(n)
    mut keep: Option[view bytes] = None
    if n > 0:
        slots = [Slot(s.name, "mine".clone())]
        for slot in slots:
            keep = Some(slot.own)
    return said(keep.value) if keep is Some else 0`,
		"a view of an element": `
    s = thing(n)
    mut slots = [Slot(s.name, "mine".clone())]
    if len(slots) == 0:
        return 0
    slot: view Slot = slots[0]
    slots.clear()
    return said(slot.held)`,
		"what a view looks at changes": `
    mut s = thing(n)
    slots = [Slot(s.name, "mine".clone())]
    held = first(slots)
    s.name = "other".clone()
    return said(held.value) if held is Some else 0`,
		"what a view of a view looks at goes": `
    mut keep: Option[view bytes] = None
    if n > 0:
        s = thing(n)
        slots = [Slot(s.name, "mine".clone())]
        keep = first(slots)
    return said(keep.value) if keep is Some else 0`,
		"put in further down in a loop": `
    s = thing(n)
    mut slots: List[view bytes] = [s.name]
    mut keep: Option[view bytes] = None
    for i in range(3):
        mut t = thing(i)
        for x in slots:
            keep = Some(x)
        t.name.push('a')
        slots.push(t.name)
    return said(keep.value) if keep is Some else 0`,
		"put in after it was read in a loop": `
    s = thing(n)
    mut t = thing(4)
    mut slots: List[view bytes] = [s.name]
    mut keep: Option[view bytes] = None
    for i in range(3):
        for x in slots:
            keep = Some(x)
        slots.clear()
        slots.push(t.name)
        if i == 2:
            break
    t.name = "x".clone()
    return said(keep.value) if keep is Some else 0`,
		"appended from another list": `
    s = thing(n)
    mut out: List[view bytes] = [s.name]
    if n > 0:
        t = thing(3)
        more: List[view bytes] = [t.name]
        out.append(more)
    return said(out[0]) if len(out) > 0 else 0`,
		"put by a call": `
    s = thing(n)
    mut out: List[view bytes] = [s.name]
    if n > 0:
        t = thing(3)
        put(mut out, t.name)
    return said(out[0]) if len(out) > 0 else 0`,
		"put by a call from an owned part": `
    s = thing(n)
    mut out: List[view bytes] = []
    if n > 0:
        slot = Slot(s.name, "mine".clone())
        putOwn(mut out, slot)
    return said(out[0]) if len(out) > 0 else 0`,
		"a field that is set": `
    s = thing(n)
    mut slot = Slot(s.name, "mine".clone())
    if n > 0:
        t = thing(3)
        slot.held = t.name
    return said(slot.held)`,
		"a call that looks at an owned part": `
    s = thing(n)
    mut keep: Option[view bytes] = None
    if n > 0:
        slots = [Slot(s.name, "mine".clone())]
        keep = firstOwn(slots)
    return said(keep.value) if keep is Some else 0`,
		"functions that call each other": `
    s = thing(n)
    mut keep: Option[view bytes] = None
    if n > 0:
        slots = [Slot(s.name, "mine".clone())]
        keep = ownBy(slots, 3)
    return said(keep.value) if keep is Some else 0`,
		"put by a function that calls itself": `
    s = thing(n)
    mut out: List[view bytes] = []
    if n > 0:
        slot = Slot(s.name, "mine".clone())
        fill(mut out, slot, 3)
    return said(out[0]) if len(out) > 0 else 0`,
		"parameters that change places": `
    s = thing(n)
    mut keep = s.name[0:0]
    if n > 0:
        t = thing(3)
        keep = crossed(s.name, t.name, 3)
    return said(keep)`,
		"a clone of a view": `
    mut s = thing(n)
    v: view bytes = s.name
    w = head([v])
    s.name.push('a')
    return said(w.value) if w is Some else 0`,
		"through a generic call": `
    mut s = thing(n)
    v: view bytes = s.name
    w = handed(v)
    s.name.push('a')
    return said(w)`,
		"what replace gives": `
    mut s = thing(n)
    t = thing(3)
    mut slot = Slot(s.name, "mine".clone())
    was = slot.held.replace(t.name)
    s.name.push('a')
    return said(was)`,
		"out of a nest": `
    mut s = thing(n)
    nest = Nest([Slot(s.name, "mine".clone())], Some(s.name))
    last = nest.last
    s.name.push('a')
    return said(last.value) if last is Some else 0`,
		"an owned part out of a nest": `
    s = thing(n)
    mut out: List[view bytes] = []
    if n > 0:
        nest = Nest([Slot(s.name, "mine".clone())], None)
        for slot in nest.slots:
            out.push(slot.own)
    return said(out[0]) if len(out) > 0 else 0`,
		"views in lists of lists": `
    s = thing(n)
    mut out: List[view bytes] = []
    if n > 0:
        t = thing(2)
        every: List[List[view bytes]] = [[s.name], [t.name]]
        for some in every:
            for x in some:
                out.push(x)
    return said(out[0]) if len(out) > 0 else 0`,
		"a list of views as a view": `
    s = thing(n)
    mut keep: Option[view List[view bytes]] = None
    if n > 0:
        list: List[view bytes] = [s.name]
        keep = Some(list)
    return len(keep.value) if keep is Some else 0`,
		"a map": `
    s = thing(n)
    mut every: Map[bytes, view bytes] = Map.new()
    every.put("a", s.name)
    if n > 0:
        t = thing(3)
        every.put("b", t.name)
    got = every.get("a")
    return said(got.value) if got is Some else 0`,
		"a variable that another one has": `
    s = thing(n)
    mut a: List[view bytes] = [s.name]
    mut b: List[view bytes] = []
    if n > 0:
        t = thing(3)
        a.push(t.name)
        b = a.replace([])
    return said(b[0]) if len(b) > 0 else 0`,
		"popped": `
    s = thing(n)
    mut a: List[view bytes] = [s.name]
    mut keep = s.name[0:0]
    if n > 0:
        t = thing(3)
        a.push(t.name)
        if len(a) > 0:
            keep = a.pop()
    return said(keep)`,
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			r := check(t, map[string]string{"a.sa": lookout + "fn f(n: int) -> int:\n    ensure true" + body + "\n"})
			if len(r.Diagnostics) == 0 || r.Diagnostics[0].Code != "ended-view" {
				t.Errorf("%v", r.Diagnostics)
			}
		})
	}
	const start = lookout
	refusals(t, []refusal{
		{"slot would look into memory that belongs to its value until now", start + `fn f(n: int) -> int:
    ensure true
    s = thing(n)
    mut slot = Slot(s.name, "mine".clone())
    slot = Slot(slot.own, "x".clone())
    return said(slot.held)
`},
		{"this returns a view of inside, whose memory is freed here", start + `fn f(given: view Thing) -> Option[view bytes] from given:
    inside = [Own(given.clone())]
    for item in inside:
        match item:
            case Lent(one): return Some(one.name)
            case Own(one): return Some(one.name)
    return None
`},
		{"this returns a view of slots, which f does not say", start + `fn f(slots: List[Slot], other: view bytes) -> Option[view bytes] from other:
    for slot in slots:
        return Some(slot.held)
    return None
`},
		{"to would keep a view of t, whose memory is freed here", start + `fn f(mut to: List[view bytes]):
    t = thing(3)
    put(mut to, t.name)
`},
	})
}

const lookoutRuns = lookout + `fn owned(given: view Thing) -> Option[view bytes] from given:
    inside = again(given)
    for item in inside:
        match item:
            case Lent(one): return Some(one.name)
            case Own(_): pass
    return None
fn nested(given: view Thing) -> List[view bytes] from given:
    nest = Nest([Slot(given.name, "mine".clone())], Some(given.parts[0]) if len(given.parts) > 0 else None)
    mut out: List[view bytes] = []
    for slot in nest.slots:
        putHeld(mut out, slot)
    match nest.last:
        case Some(x): out.push(x)
        case None: pass
    turn(mut out)
    return out
fn joined(given: view Thing) -> List[view bytes] from given:
    mut out: List[view bytes] = []
    for i in range(3):
        some = nested(given)
        out.append(some)
        if i > 0:
            for x in nested(given):
                put(mut out, x)
    return out
fn mapped(given: view Thing) -> Option[view bytes] from given:
    mut every: Map[bytes, view bytes] = Map.new()
    every.put("a", given.name)
    return every.get("a")
fn stays(n: int) -> int:
    s = thing(n)
    mut slots = [Slot(s.name, "mine".clone())]
    held = first(slots)
    deep = heldBy(slots, 3)
    slots.clear()
    return said(held.value) if held is Some and deep is Some and held.value == deep.value else 0
impl run(n: int) -> bytes:
    given = thing(n)
    mut out: bytes = []
    name = owned(given)
    out.append(name.value if name is Some else "none")
    for x in nested(given):
        out.append(" ")
        out.append(x)
    out.append(f" {min(len(joined(given)), 99)}")
    got = mapped(given)
    out.append(got.value if got is Some else "none")
    out.append(f" {stays(n)}")
    return out
`

func TestViewsOutliveWhatHeldThem(t *testing.T) {
	t.Parallel()
	runsAlike(t, "fn run(n: int) -> bytes:\n    ensure true\n", lookoutRuns, "7 part 7 107 55")
}

// watching writes programs that pass views around without a thought for what they
// look into, so that many are refused.
type watching struct {
	*rand.Rand
	strings.Builder
	names                                    int
	loops                                    int
	bytes, views, lists, maybes, slots, rows []string
}

func (w *watching) of(names []string) string { return names[w.Intn(len(names))] }

func (w *watching) name() string { w.names++; return fmt.Sprintf("v%d", w.names) }

func (w *watching) line(depth int, form string, args ...any) {
	fmt.Fprintf(w, strings.Repeat("    ", depth)+form+"\n", args...)
}

func (w *watching) view() string {
	switch w.Intn(5) {
	case 0, 1:
		return w.of(w.bytes)
	case 2:
		return w.of(w.slots) + pickOf(w, ".held", ".own")
	case 3:
		x := w.of(w.bytes)
		return x + "[0:min(1, len(" + x + "))]"
	}
	return w.of(w.views)
}

// each writes a list of views that is made with for.
func (w *watching) each() string {
	x := w.name()
	made := pickOf(w,
		"["+x+" for "+x+" in "+w.of(w.lists)+"]",
		"["+x+"[0:min(1, len("+x+"))] for "+x+" in "+w.of(w.lists)+"]",
		"["+x+pickOf(w, ".held", ".own")+" for "+x+" in more]",
		"["+x+pickOf(w, ".held", ".own")+" for "+x+" in [Slot("+w.view()+", \"temporary\".clone())]]",
		"["+w.view()+" for _ in range("+fmt.Sprint(w.Intn(4))+")]",
		"["+x+" if len("+x+") > 1 else "+w.view()+" for "+x+" in "+w.of(w.lists)+"]",
	)
	if w.Intn(3) == 0 {
		made = made[:len(made)-1] + " if len(out) % 2 == 0]"
	}
	return made
}

// block writes statements that may also use the views given.
func (w *watching) block(depth, n int, more ...string) {
	outer := []*[]string{&w.bytes, &w.views, &w.lists, &w.maybes, &w.slots, &w.rows}
	for _, names := range outer {
		*names = slices.Clip(*names)
		defer func(was []string) { *names = was }(*names)
	}
	w.views = append(w.views, more...)
	for range n {
		w.statement(depth)
	}
}

func (w *watching) statement(depth int) {
	list, more := w.of(w.lists), w.of(w.lists)
	some := func(from string) {
		x := w.name()
		w.line(depth, "for %s in %s:", x, from)
		w.block(depth+1, 1+w.Intn(2), x)
	}
	switch k := w.Intn(26); {
	case k < 2:
		x := w.name()
		w.line(depth, "mut %s = text(%d)", x, w.Intn(20))
		w.bytes = append(w.bytes, x)
	case k == 2:
		w.line(depth, pickOf(w, "%s.push('q')", "%[1]s = text(9)", "%[1]s.clear()"), w.of(w.bytes))
	case k == 3:
		x := w.name()
		w.line(depth, "mut %s: List[view bytes] = %s", x, pickOf(w, "["+w.view()+"]", w.each()))
		w.lists = append(w.lists, x)
	case k == 4:
		x := w.name()
		w.line(depth, "mut %s = Slot(%s, text(%d))", x, w.view(), w.Intn(9))
		w.slots = append(w.slots, x)
	case k == 5:
		w.line(depth, "%s.push(%s)", list, w.view())
	case k == 6:
		w.line(depth, pickOf(w, "put(mut %s, %s)", "put(mut %s, crossed("+w.view()+", %s, 1))"), list, w.view())
	case k == 7:
		w.line(depth, pickOf(w, "putOwn", "putHeld")+"(mut %s, %s)", list, w.of(w.slots))
	case k == 8 && list != more:
		w.line(depth, "%s.append(%s)", list, more)
	case k == 24:
		w.line(depth, pickOf(w, "%s = %s", "%s.append(%s)", "rows.push(%[2]s)"), list, w.each())
	case k == 25:
		w.line(depth, "rows = [%s for each in %s]", pickOf(w, "[one for one in each]", "[each[i] for i in range(min(len(each), 2))]"), w.of(w.rows))
	case k == 9:
		w.line(depth, "more = [%s.clone()]", w.of(w.slots))
		w.line(depth, "%s = %s", w.of(w.maybes), pickOf(w, "head("+list+")", "Some("+w.view()+")", pickOf(w, "first", "firstOwn")+"(more)", "heldBy(more, 2)", "ownBy(more, 1)", "None"))
	case k == 10:
		w.line(depth, "turn(mut %s)", list)
	case k == 11:
		w.line(depth, pickOf(w, "%s.held = "+w.view(), "%s.own = text(3)", "%s = Slot("+w.view()+", text(4))"), w.of(w.slots))
	case k == 12:
		w.line(depth, "%s = %s.clone()", list, more)
	case k == 13:
		w.line(depth, "%s = %s.replace([])", list, more)
	case k == 14:
		w.line(depth, "%s.push(%s.clone())", w.of(w.rows), list)
	case k == 15 && depth < 4:
		x := w.name()
		w.line(depth, "for %s in %s:", x, w.of(w.rows))
		w.line(depth+1, "for %sy in %s:", x, x)
		w.block(depth+2, 1+w.Intn(2), x+"y")
	case k == 16:
		w.line(depth, "%s.clear()", pickOf(w, list, w.of(w.rows)))
	case k == 17 && depth < 4:
		w.line(depth, "if len(xs) %% %d == 0:", 1+w.Intn(3))
		w.block(depth+1, 1+w.Intn(4))
	case k == 18 && depth < 4 && w.loops < 2:
		w.loops++
		w.line(depth, "for _ in range(%d):", 2+w.Intn(2))
		w.block(depth+1, 1+w.Intn(5))
		w.loops--
	case k < 21 && depth < 4:
		some(list)
	case k == 21 && depth < 4:
		x := w.name()
		w.line(depth, "match %s:", w.of(w.maybes))
		w.line(depth+1, "case Some(%s):", x)
		w.block(depth+2, 1+w.Intn(2), x)
		w.line(depth+1, "case None: pass")
	case k == 22:
		w.line(depth, "%s = %s", w.of(w.views[:2]), w.view())
	default:
		w.line(depth, "out.push(said(%s))", w.view())
	}
}

var refusedForMemory = regexp.MustCompile(`: (ended-view|aliasing|borrowed|moved): `)

// Whatever the compiler accepts gives what the interpreter does, which copies what a
// view looks at. A view of memory that was freed gives something else, since that
// is overwritten.
func TestRandomViews(t *testing.T) {
	t.Parallel()
	target := tested(t)
	count, first := 40, 0
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	var accepted atomic.Int32
	long := allowTooLong(t, count)
	t.Run("seed", func(t *testing.T) {
		for seed := first; seed < first+count; seed++ {
			t.Run(fmt.Sprint(seed), func(t *testing.T) {
				t.Parallel()
				r := rand.New(rand.NewSource(int64(seed)))
				w := &watching{Rand: r, bytes: []string{"a", "b"}, views: []string{"p", "q"}, lists: []string{"l", "m"}, maybes: []string{"o"}, slots: []string{"c"}, rows: []string{"rows"}}
				w.WriteString(lookout + `fn text(n: int) -> bytes:
    mut out: bytes = []
    for i in range(n % 5 + 1):
        out.push('a' + (n + i) % 20)
    return out
impl f(xs: List[int]) -> List[int]:
    mut out: List[int] = []
    mut a = text(1)
    mut b = text(12)
    mut p: view bytes = a
    mut q: view bytes = b
    mut l: List[view bytes] = [a]
    mut m: List[view bytes] = []
    mut o: Option[view bytes] = Some(b)
    mut c = Slot(a, text(5))
    mut more = [c.clone()]
    mut rows: List[List[view bytes]] = [[b]]
`)
				for range 4 + r.Intn(9) {
					w.statement(1)
				}
				for _, end := range []string{"    out.push(said(p) + said(q))\n", "    for x in l:\n        out.push(said(x))\n", "    for x in m:\n        out.push(said(x))\n", "    if o is Some:\n        out.push(said(o.value))\n", "    out.push(said(c.held) + len(more))\n", "    for row in rows:\n        for x in row:\n            out.push(said(x))\n"} {
					if r.Intn(2) == 0 {
						w.WriteString(end)
					}
				}
				w.WriteString("    return out\n")
				code := readAll(w.String())
				wrong, ran := unlike(t, filepath.Join(t.TempDir(), "f"), code, make([]int64, r.Intn(4)), false, native.Options{CheckMemory: true, Target: target, Spills: spilled(int64(seed))})
				if long.is(wrong, ran) {
					return // its lists double in each round
				}
				if ran {
					accepted.Add(1)
				}
				if ran && wrong != "" || !ran && !refusedForMemory.MatchString(wrong) {
					t.Errorf("seed %d: %s\n%s", seed, wrong, code)
				}
			})
		}
	})
	if n := accepted.Load(); int(n) < count/6 {
		t.Errorf("only %d of %d programs were accepted, so the test says little", n, count)
	} else {
		t.Logf("%d of %d programs were accepted", n, count)
	}
}
