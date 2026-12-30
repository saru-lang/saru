package toolchain

import (
	"cmp"
	"fmt"
	"math"
	"strings"
)

// The types and values of the programs that known_test.go describes, as Go has them. Nothing here
// asks what Saru is written in, so a mistake there cannot be here too.

// A knownType is a type of such a program.
type knownType struct {
	form  string // int, f64, bool, char, string, bytes, List, Map, Set, Shared, fn, Seen, or cases
	name  string // as the program says it
	id    int    // see3 is the function that tells what a value of type 3 is
	bits  int    // of the stored numbers u8 to u64, and 0 of int
	of    []*knownType
	cases []knownCase // of a record, which has one, of a choice, an Option and a Result
	lone  bool        // it cannot be copied or compared, as what holds a function
}

type knownCase struct {
	name   string
	fields []string
	of     []*knownType
}

func (t *knownType) isRecord() bool { return t.form == "cases" && len(t.cases) == 1 }

// isPlain says that a value is copied where it is used again.
func (t *knownType) isPlain() bool {
	switch t.form {
	case "int", "f64", "bool", "char":
		return true
	}
	return false
}

func (t *knownType) isOrdered() bool {
	return t.form == "int" && t.bits == 0 || t.form == "string" || t.form == "char"
}

// Numbers are an int64, and a uint64 in a u64. A char is a rune, and a string and bytes are a string
// of Go. Lists, sets and what a Channel gave are a []any, which nobody changes, a Map is a table, and
// all others are a tagged, with a Shared as what is in it.
type tagged struct {
	tag   int
	parts []any
}

func (v *tagged) size() int {
	n := 1
	for _, p := range v.parts {
		if p, ok := p.(*tagged); ok {
			n += p.size()
		}
	}
	return n
}

type table struct{ keys, values []any }

type knownFn func(any) any

func isTheSame(a, b any) bool {
	switch a := a.(type) {
	case float64:
		return math.Float64bits(a) == math.Float64bits(b.(float64))
	case []any:
		return areSame(a, b.([]any))
	case *tagged:
		b := b.(*tagged)
		return a.tag == b.tag && areSame(a.parts, b.parts)
	case *table:
		b := b.(*table)
		return areSame(a.keys, b.keys) && areSame(a.values, b.values)
	}
	return a == b
}

func areSame(a, b []any) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !isTheSame(a[i], b[i]) {
			return false
		}
	}
	return true
}

func ordered(a, b any) int {
	switch a := a.(type) {
	case int64:
		return cmp.Compare(a, b.(int64))
	case uint64:
		return cmp.Compare(a, b.(uint64))
	case rune:
		return cmp.Compare(a, b.(rune))
	case float64:
		return cmp.Compare(a, b.(float64))
	}
	return strings.Compare(a.(string), b.(string))
}

func indexOfSame(xs []any, x any) int {
	for i := range xs {
		if isTheSame(xs[i], x) {
			return i
		}
	}
	return -1
}

func (t *table) with(key, value any) *table {
	out := &table{append([]any(nil), t.keys...), append([]any(nil), t.values...)}
	if at := indexOfSame(out.keys, key); at >= 0 {
		out.values[at] = value
	} else {
		out.keys, out.values = append(out.keys, key), append(out.values, value)
	}
	return out
}

// The last one takes the place of what goes.
func (t *table) without(key any) *table {
	at := indexOfSame(t.keys, key)
	if at < 0 {
		return t
	}
	return &table{withoutAt(t.keys, at), withoutAt(t.values, at)}
}

func withoutAt(xs []any, at int) []any {
	out := append([]any(nil), xs...)
	out[at] = out[len(out)-1]
	return out[:len(out)-1]
}

// elements gives those of a list, a set or bytes, and listOf makes one of them again.
func elements(v any) []any {
	if s, ok := v.(string); ok {
		out := make([]any, len(s))
		for i := range len(s) {
			out[i] = int64(s[i])
		}
		return out
	}
	return v.([]any)
}

func listOf(t *knownType, xs []any) any {
	if t.form != "bytes" {
		return xs
	}
	out := make([]byte, len(xs))
	for i, x := range xs {
		out[i] = byte(x.(int64))
	}
	return string(out)
}

const seenMost = 1000003

func mod(a, b int64) int64 {
	if a %= b; a < 0 {
		a += b
	}
	return a
}

func floorDiv(a, b int64) int64 {
	if a%b < 0 {
		return a/b - 1
	}
	return a / b
}

// seen folds a value into one number, as the function see of its type does in the program.
func seen(t *knownType, v any) int64 {
	for t.form == "Shared" {
		t = t.of[0]
	}
	fold := func(sum int64, t *knownType, v any) int64 { return (sum*31 + seen(t, v)) % seenMost }
	switch v := v.(type) {
	case int64:
		return mod(v, seenMost)
	case uint64:
		return int64(v % seenMost)
	case float64:
		return int64(math.Float64bits(v) % seenMost)
	case bool:
		if v {
			return 1
		}
		return 0
	case rune:
		return int64(v)
	case string:
		sum := int64(len(v))
		for i := range len(v) {
			sum = (sum*31 + int64(v[i])) % seenMost
		}
		return sum
	case []any:
		sum := int64(len(v))
		for _, x := range v {
			sum = fold(sum, t.of[0], x)
		}
		return sum
	case *table:
		sum := int64(len(v.keys))
		for i := range v.keys {
			sum = fold(fold(sum, t.of[0], v.keys[i]), t.of[1], v.values[i])
		}
		return sum
	case knownFn:
		return mod(v(int64(3)).(int64), seenMost)
	case *tagged:
		if t.form == "Seen" {
			return seenBy(v, 3)
		}
		sum := int64(v.tag + 1)
		for i, x := range v.parts {
			sum = fold(sum, t.cases[v.tag].of[i], x)
		}
		return sum
	}
	panic(fmt.Sprintf("a value of type %T", v))
}

// seenBy does what the types do that implement Seen.
func seenBy(v *tagged, n int64) int64 {
	if v.tag == 0 {
		return mod(v.parts[0].(int64)%1001-n%1001, 1001)
	}
	return mod(int64(len(v.parts[0].([]any)))*(n%1001), 1001)
}

const seenTypes = `interface Seen:
    fn seen(self, n: int) -> int
type Leaf(n: int) implements Clone, Seen:
    fn seen(self, n: int) -> int:
        return (self.n % 1001 - n % 1001) % 1001
type Many(of: List[int]) implements Clone, Seen:
    fn seen(self, n: int) -> int:
        return len(self.of) * (n % 1001) % 1001
`

// seeing writes the function see of a type.
func (t *knownType) seeing() string {
	head := fmt.Sprintf("fn see%d(x: %s) -> int:\n", t.id, t.name)
	fold := func(depth int, t *knownType, x string) string {
		return fmt.Sprintf("%ssum = (sum * 31 + see%d(%s)) %% %d\n", strings.Repeat("    ", depth), t.id, x, seenMost)
	}
	switch t.form {
	case "int":
		return head + fmt.Sprintf("    return x %% %d\n", seenMost)
	case "f64":
		return head + fmt.Sprintf("    return f64.bits(x) %% %d\n", seenMost)
	case "bool":
		return head + "    return 1 if x else 0\n"
	case "char":
		return head + "    return x.code\n"
	case "string":
		return head + fmt.Sprintf("    mut sum = x.countBytes()\n    for b in x.bytes:\n        sum = (sum * 31 + b) %% %d\n    return sum\n", seenMost)
	case "bytes":
		return head + fmt.Sprintf("    mut sum = len(x)\n    for b in x:\n        sum = (sum * 31 + b) %% %d\n    return sum\n", seenMost)
	case "List":
		return head + "    mut sum = len(x)\n    for y in x:\n" + fold(2, t.of[0], "y") + "    return sum\n"
	case "Set":
		return head + "    mut sum = x.len()\n    for i in range(x.len()):\n" + fold(2, t.of[0], "x.at(i)") + "    return sum\n"
	case "Map":
		return head + "    mut sum = x.len()\n    for _, k, v in x:\n" + fold(2, t.of[0], "k") + fold(2, t.of[1], "v") + "    return sum\n"
	case "Shared":
		return head + fmt.Sprintf("    return see%d(x.value)\n", t.of[0].id)
	case "fn":
		return head + fmt.Sprintf("    return x(3) %% %d\n", seenMost)
	case "Seen":
		return head + "    return x.seen(3)\n"
	}
	var out strings.Builder
	if t.name == "Tree" { // the only one that holds itself
		head += "    decreases size(x)\n"
	}
	out.WriteString(head + "    match x:\n")
	for i, c := range t.cases {
		var names []string
		for k := range c.of {
			names = append(names, fmt.Sprintf("p%d", k))
		}
		if len(names) == 0 {
			fmt.Fprintf(&out, "        case %s: return %d\n", c.name, i+1)
			continue
		}
		fmt.Fprintf(&out, "        case %s(%s):\n            mut sum = %d\n", c.name, strings.Join(names, ", "), i+1)
		for k, of := range c.of {
			out.WriteString(fold(3, of, names[k]))
		}
		out.WriteString("            return sum\n")
	}
	return out.String()
}
