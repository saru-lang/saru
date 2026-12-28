package toolchain

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
)

// A type that contains itself is stored as it is declared, also where a part on the
// way there, such as a Map, stands for something else than it stores.
func TestTypesThatHoldThemselvesInOthers(t *testing.T) {
	t.Parallel()
	const count = "\nfn count(a: A) -> int:\n    ensure result == len(a.of)\n"
	const more = "use std::collections::deque\nuse std::collections::sorted\n\n"
	for name, types := range map[string]string{
		"a Map":                  "type A(of: Map[string, A]) implements Clone",
		"a Set":                  "type A(of: Set[A]) implements Clone",
		"keys":                   "type A(of: Map[A, int]) implements Clone",
		"an Option beside a Map": "type A(of: Map[string, int], next: Option[A]) implements Clone",
		"a List beside a Set":    "type A(of: Set[int], below: List[A]) implements Clone",
		"a Map in a List":        "type A(of: List[Map[string, A]]) implements Clone",
		"each other":             "type A(of: Map[string, B]) implements Clone\ntype B = End | More(back: List[A], one: Option[A]) implements Clone",
		"a type for any type":    "type A(of: Map[string, Tree[A]]) implements Clone\ntype Tree[T](value: T, below: Map[string, Tree[T]], beside: List[Tree[T]]) implements Clone",
		"two for any type":       "type A(of: Map[string, Tree[Set[int]]]) implements Clone\ntype Tree[T](value: T, below: List[Leaf[T]]) implements Clone\ntype Leaf[T](value: T, back: List[Tree[T]], one: Option[Tree[T]]) implements Clone",
		"others of the library":  more + "type A(of: Deque[A], by: sorted.Map[string, A]) implements Clone",
	} {
		types = strings.ReplaceAll(types, "Deque[", "deque.Deque[")
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			code := "impl count(a: A) -> int:\n    return a.of.len()\n"
			if strings.Contains(types, "of: List") {
				code = strings.Replace(code, "a.of.len()", "len(a.of)", 1)
			}
			for _, stores := range []string{"", "impl A:\n    pub of: OF\n\n"} {
				if of, one := strings.CutPrefix(types, "type A(of: "); stores != "" {
					if !one || !strings.HasSuffix(of, ") implements Clone") || strings.ContainsAny(of, "\n") || strings.Contains(of, ": ") {
						continue
					}
					stores = strings.Replace(stores, "OF", strings.TrimSuffix(of, ") implements Clone"), 1)
				}
				for _, d := range check(t, map[string]string{"spec.sa": types + "\n" + count, "a.sa": stores + code}).Diagnostics {
					t.Errorf("%s\n goal %s", d, d.Goal)
				}
			}
		})
	}
}

// No value has infinitely many parts, and what a value stands for is told from
// smaller ones, wherever the impl that says it is met.
func TestTypesThatCannotHoldThemselves(t *testing.T) {
	t.Parallel()
	const node = "type A(below: %s, seen: Set[int])\ntype Bag(items: List[A])\n"
	const bag = "impl Bag:\n    kept: List[A]\n    taken: int\n\n    represents %s\n    invariant 0 <= self.taken <= len(self.kept)\n"
	const rest, parts = "Bag(self.kept[self.taken:])", "is made from its parts alone"
	for name, c := range map[string]struct{ spec, code, says string }{
		"directly":                                  {"type A(of: Map[string, A], seen: Set[int], one: A)", "", "always contains another one"},
		"through another":                           {"type A(seen: Set[int], one: B)\ntype B(back: A)", "", "always contains another one"},
		"in every case":                             {"type A(seen: Set[int], one: B)\ntype B = One(next: A) | Two(next: B)", "", "always contains another one"},
		"in ever larger types":                      {"type A(seen: Set[int], of: Map[string, B[int]])\ntype B[T](x: T, next: Map[string, B[Set[T]]])", "", "needs itself for ever larger types"},
		"an impl of itself":                         {"type A(seen: Set[int], bag: Bag)\ntype Bag(items: List[Bag])", strings.ReplaceAll(fmt.Sprintf(bag, "Bag(self.kept)"), "[A]", "[Bag]"), "is made from what others of its kind stand for"},
		"what is not known to be smaller":           {fmt.Sprintf(node, "Bag"), fmt.Sprintf(bag, rest), parts},
		"what is not known to be smaller in a Map":  {fmt.Sprintf(node, "Map[string, Bag]"), fmt.Sprintf(bag, rest), parts},
		"what is not known to be smaller in a List": {fmt.Sprintf(node, "List[Bag]"), fmt.Sprintf(bag, rest), parts},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ds := check(t, map[string]string{"spec.sa": c.spec + "\nfn f(a: A) -> int:\n    ensure result == len(a.seen)\n", "a.sa": c.code + "\nimpl f(a: A) -> int:\n    return a.seen.len()\n"}).Diagnostics
			if len(ds) == 0 {
				t.Fatal("accepted")
			}
			if !slices.ContainsFunc(ds, func(d *core.Diagnostic) bool { return strings.Contains(d.Message, c.says) }) {
				t.Error(ds[0])
			}
		})
	}
}

// Such values are made, copied, compared, changed and freed as any others.
func TestValuesThatHoldThemselvesRun(t *testing.T) {
	t.Parallel()
	got := numbered(t, `type Value = Null | Number(n: int) | Array(items: List[Value]) | Object(members: Map[string, Value]) implements Clone

fn deep(n: int) -> Value:
    mut value = Number(n)
    for i in range(n):
        mut members: Map[string, Value] = Map.new()
        members.put("next", value)
        members.put("beside", Array([Null, Number(i)]))
        value = Object(members)
    return value

fn total(value: Value) -> int:
    decreases size(value)
    ensure true
    match value:
        case Null:
            return 0
        case Number(n):
            return n % 1000
        case Array(items):
            mut sum = 0
            for item in items:
                sum = (sum + total(item)) % 1000000
            return sum
        case Object(members):
            mut sum = 0
            for _, _, member in members:
                sum = (sum + total(member)) % 1000000
            return sum

impl results() -> List[int]:
    value = deep(2000)
    copy = value.clone()
    mut out: List[int] = []
    out.push(total(value))
    out.push(1 if copy == value else 0)
    out.push(1 if deep(3) == deep(4) else 0)
    match move copy:
        case Object(members):
            mut changed = members
            changed.put("next", Null)
            out.push(total(Object(changed)))
        case _:
            out.push(-1)
    out.push(total(value))
    return out
`)
	if s := strings.Join(got, " "); s != "999000 1 0 999 999000" {
		t.Error(s)
	}
}

// The spec of an impl is known in its proof by name, and what has to be shown is what it says. An
// equation that is known has to be enough, however many fields a value has, and also where what is
// stored is taken apart field by field, since a part of it stands for something else.
func TestAnEquationIsEnoughForAnImpl(t *testing.T) {
	t.Parallel()
	const fields = 12
	var spec, options, ways, code strings.Builder
	for i := range fields {
		fmt.Fprintf(&options, "    has%d: bool,\n", i)
		fmt.Fprintf(&ways, "    if args[0] == \"-%d\":\n        return read(args[1:], options.with(has%d = true))\n", i, i)
	}
	fmt.Fprintf(&spec, "type Options(\n%s    names: Map[string, Value]\n) implements Clone\n\ntype Value = Null | Array(items: Items) implements Clone\n\n", &options)
	spec.WriteString("type Items = List[Value] implements Clone:\n    fn of(items: List[Value]) -> Items:\n        ensure result == items\n\n")
	fmt.Fprintf(&spec, "fn read(args: List[bytes], options: Options) -> Option[Options]:\n    decreases len(args)\n    if len(args) == 0:\n        return Some(options)\n%s    return None\n", &ways)
	code.WriteString("impl Items:\n    shared: Shared[List[Value]]\n\n    represents self.shared.value\n\n    impl of(move items: List[Value]) -> Items:\n        return Items(Shared.new(items))\n\n" +
		"impl read(args: List[bytes], options: Options) -> Option[Options]:\n    return given(args, options)\n\n" +
		"fn given(args: List[bytes], options: Options) -> Option[Options]:\n    ensure result == read(args, options)\n    decreases len(args)\n    if len(args) == 0:\n        return Some(options.clone())\n")
	code.WriteString(strings.NewReplacer("return read(", "return given(", "options.with", "options.clone().with").Replace(ways.String()) + "    return None\n")
	r := check(t, map[string]string{"spec.sa": spec.String(), "a.sa": code.String()})
	for _, d := range r.Diagnostics {
		t.Errorf("%s", d)
	}
	for _, c := range r.Costliest {
		if c.Function == "read" && c.Steps > 20000 {
			t.Errorf("the proof of %s takes %d steps", c.Function, c.Steps)
		}
	}
}
