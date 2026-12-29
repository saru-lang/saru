package verify

import (
	"fmt"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

const (
	// longText is how many terms a formula may have to be written in full.
	longText = 2000
	// deepest is how far the values in a longer one are written out.
	deepest = 4
	// shortText is how many terms a value may have to be written at any depth.
	shortText = 8
)

// writer writes formulas the way the languages write them, for people and
// agents who look at a claim that failed.
type writer struct {
	*kernel.Env
	sizes map[*kernel.Term]int
	// left is how many more values may be written inside each other.
	left int
	// exact writes calls with their type arguments, and texts as lists of numbers.
	exact bool
	// names has what stands for a variable, if that is not its own name, binds the names that
	// claims about all gave on the way here, and used those that these cannot take. Without
	// names the text is one that a program can take apart again.
	names map[string]string
	binds []string
	used  map[string]bool
	// outsider replaces what a value stands for by the value, and inside says that a field
	// was written that the function at hand cannot name.
	outsider *outsider
	inside   bool
	// words has the text of some terms by their keys.
	words map[int]string
}

// show leaves out the inner parts of long values. A list after a few updates
// speaks of the list before each of them many times over, so that its text
// would fill gigabytes.
func show(env *kernel.Env, t *kernel.Term) string { return (&writer{Env: env}).write(t) }

func (e *writer) write(t *kernel.Term) string {
	e.sizes, e.left = map[*kernel.Term]int{}, math.MaxInt
	if e.size(t) > longText {
		e.left = deepest
	}
	return e.show(t)
}

// size counts the terms in the text of t, up to one more than longText.
func (e *writer) size(t *kernel.Term) int {
	n, ok := e.sizes[t]
	if !ok {
		n = 1
		for _, a := range t.Args {
			n = min(n+e.size(a), longText+1)
		}
		e.sizes[t] = n
	}
	return n
}

// sides writes what is compared. The same call for two types can read alike, as the
// kernel has one sort for a text and a list of numbers, and then it says more.
func (e *writer) sides(a, b *kernel.Term) (string, string) {
	x, y := e.beside(a), e.beside(b)
	if x != y || e.exact || a.Key() == b.Key() {
		return x, y
	}
	e.exact = true
	defer func() { e.exact = false }()
	return e.show(a), e.show(b)
}

func (e *writer) show(t *kernel.Term) string {
	if text := e.words[t.Key()]; text != "" {
		return text
	}
	if x := e.outsider.of(t); x != nil {
		return e.show(x)
	}
	if t.Sort != kernel.Bool && e.size(t) > shortText {
		if e.left == 0 {
			return "…"
		}
		e.left--
		defer func() { e.left++ }()
	}
	s := func(i int) string { return e.show(t.Args[i]) }
	join := func(ts []*kernel.Term, sep string) string {
		parts := make([]string, len(ts))
		for i, a := range ts {
			// Each part is written once, as in sum.
			if sep == ", " {
				parts[i] = e.alone(a)
			} else {
				parts[i] = e.show(a)
			}
		}
		return strings.Join(parts, sep)
	}
	infix := func(op string) string { return s(0) + " " + op + " " + s(1) }
	upTo := func(a, b *kernel.Term, op string) string { return e.beside(a) + op + e.beside(b) }
	switch t.Op {
	case kernel.OpTrue, kernel.OpFalse:
		if e.names != nil {
			return strings.ToLower(t.String())
		}
	case kernel.OpAdd:
		return "(" + e.sum(t) + ")"
	case kernel.OpMul:
		if n := t.Args[0]; n.Op == kernel.OpNum && n.Num.Cmp(big.NewInt(-1)) == 0 {
			return "-" + s(1)
		}
		return infix("*")
	case kernel.OpDiv:
		return "(" + infix("//") + ")"
	case kernel.OpMod:
		return "(" + infix("%") + ")"
	case kernel.OpIte:
		return "(" + s(1) + " if " + s(0) + " else " + s(2) + ")"
	case kernel.OpApp:
		if e.names != nil && !e.exact && strings.HasPrefix(t.Name, core.Meaning) {
			return s(0) // programs have one name for both
		}
		if e.names != nil && !e.exact {
			if text, ok := e.gathered(t); ok {
				return text
			}
			if text, ok := e.method(t); ok {
				return text
			}
		}
		name, args := untyped(t.Name), t.Args
		if e.exact {
			name = core.PlainName(t.Name)
		}
		if strings.HasSuffix(name, ".call") && strings.Contains(name, "fn(") {
			name, args = s(0), args[1:]
			if t.Args[0].Op == kernel.OpCon {
				name = "(" + name + ")"
			}
		}
		return name + "(" + join(args, ", ") + ")"
	case kernel.OpVar:
		if n := e.names[t.Name]; n != "" {
			return n
		}
		return untyped(t.Name)
	case kernel.OpLe:
		if a, ok := less(t.Args[0]); ok {
			return upTo(a, t.Args[1], " < ")
		}
		return upTo(t.Args[0], t.Args[1], " <= ")
	case kernel.OpEq:
		if tag, n := t.Args[0], t.Args[1]; tag.Op == kernel.OpTag && n.Op == kernel.OpNum {
			return e.show(tag.Args[0]) + " is " + e.Data[tag.Args[0].Sort].Variants[n.Num.Int64()].Name
		}
		a, b := e.sides(t.Args[0], t.Args[1])
		return a + " == " + b
	case kernel.OpNot:
		switch in := t.Args[0]; in.Op {
		case kernel.OpEq:
			if in.Args[0].Op != kernel.OpTag {
				a, b := e.sides(in.Args[0], in.Args[1])
				return a + " != " + b
			}
		case kernel.OpLe:
			if a, ok := less(in.Args[0]); ok {
				return upTo(in.Args[1], a, " <= ")
			}
			return upTo(in.Args[1], in.Args[0], " < ")
		case kernel.OpForall:
			if e.names != nil {
				return e.quantified(in, true)
			}
		}
		return "not " + s(0)
	case kernel.OpAnd, kernel.OpOr:
		if none := map[kernel.Op]kernel.Op{kernel.OpAnd: kernel.OpTrue, kernel.OpOr: kernel.OpFalse}[t.Op]; e.names != nil {
			said := slices.DeleteFunc(slices.Clone(t.Args), func(a *kernel.Term) bool { return a.Op == none })
			if len(said) > 0 && len(said) < len(t.Args) { // a call that was opened has told that part
				return e.show(&kernel.Term{Op: t.Op, Sort: t.Sort, Args: said})
			}
		}
		word := map[kernel.Op]string{kernel.OpAnd: " and ", kernel.OpOr: " or "}[t.Op]
		if len(t.Args) == 1 {
			return s(0)
		}
		if t.Op == kernel.OpOr && e.names != nil {
			return e.either(t.Args)
		}
		return "(" + join(t.Args, word) + ")"
	case kernel.OpForall:
		if e.names != nil {
			return e.quantified(t, false)
		}
		return "all(" + s(1) + " for " + s(0) + ")"
	case kernel.OpLen:
		return "len(" + e.alone(t.Args[0]) + ")"
	case kernel.OpAt:
		return s(0) + "[" + e.alone(t.Args[1]) + "]"
	case kernel.OpSet:
		return "set(" + join(t.Args, ", ") + ")"
	case kernel.OpSlice:
		if e.names != nil {
			return s(0) + e.bounds(t)
		}
		return s(0) + "[" + s(1) + ":" + s(2) + "]"
	case kernel.OpRank:
		return "size(" + s(0) + ")"
	case kernel.OpCon:
		name := core.Written(e.Data[t.Sort].Variants[t.Variant].Name)
		if e.names != nil && !e.exact && t.Sort == core.StringName {
			if text, ok := readable(t.Args[0]); ok {
				return strconv.Quote(text)
			}
		}
		if len(t.Args) > 0 && strings.HasPrefix(name, "fn(") {
			if text, ok := e.function(t); ok {
				return text
			}
		}
		in := join(t.Args, ", ")
		if len(t.Args) == 0 || in == core.Void { // Ok alone is how programs write it
			return name
		}
		return name + "(" + in + ")"
	case kernel.OpField:
		e.inside = e.inside || e.outsider.hides(t)
		return s(0) + "." + e.Data[t.Args[0].Sort].Variants[t.Variant].Names[t.Index]
	case kernel.OpEmpty, kernel.OpPush, kernel.OpConcat:
		return e.list(t)
	}
	return t.String()
}

// function writes a nameless function with what it holds in the places where its body reads that.
func (e *writer) function(t *kernel.Term) (string, bool) {
	for name, d := range e.Defs {
		if d.Body == nil || len(d.Params) == 0 || d.Params[0].Sort != t.Sort || !strings.HasPrefix(name, "fn") || !strings.Contains(name, ".call") {
			continue
		}
		in, given := map[string]*kernel.Term{}, []string{}
		for i, a := range t.Args {
			in[heldName(i)] = a
		}
		for _, p := range d.Params[1:] {
			own := core.PlainName(p.Name)
			for t.Free()[own] {
				own += "'"
			}
			in[p.Name], given = kernel.Var(own, p.Sort), append(given, own)
		}
		return "fn(" + strings.Join(given, ", ") + ") = " + e.alone(inHeld(d.Body, d.Params[0].Name).Subst(in)), true
	}
	return "", false
}

// inHeld puts a variable of its own where t reads a field of the variable with the name.
func inHeld(t *kernel.Term, name string) *kernel.Term {
	if t.Op == kernel.OpField && t.Args[0].Op == kernel.OpVar && t.Args[0].Name == name {
		return kernel.Var(heldName(t.Index), t.Sort)
	}
	if !t.Free()[name] {
		return t
	}
	args := make([]*kernel.Term, len(t.Args))
	for i, a := range t.Args {
		args[i] = inHeld(a, name)
	}
	return &kernel.Term{Op: t.Op, Sort: t.Sort, Name: t.Name, Num: t.Num, Args: args, Variant: t.Variant, Index: t.Index}
}

// manyParts is how many pieces of a list are looked at. Of one that has more, as many as are shown are
// taken at each end.
const manyParts = 2000

// ends gives the pieces of a list, and says whether these are all.
func ends(t *kernel.Term) (parts []*kernel.Term, whole bool) {
	been := map[*kernel.Term]int{}
	var count func(t *kernel.Term) int
	count = func(t *kernel.Term) int {
		n, known := been[t]
		if !known {
			switch n = 1; t.Op {
			case kernel.OpEmpty:
				n = 0
			case kernel.OpPush:
				n += count(t.Args[0])
			case kernel.OpConcat:
				n = count(t.Args[0]) + count(t.Args[1])
			}
			n = min(n, manyParts+1)
			been[t] = n
		}
		return n
	}
	all := count(t)
	// some takes up to most pieces from one end on.
	var some func(t *kernel.Term, most int, last bool) []*kernel.Term
	some = func(t *kernel.Term, most int, last bool) []*kernel.Term {
		if most == 0 || been[t] == 0 {
			return nil
		}
		second := func(most int) []*kernel.Term {
			if most == 0 {
				return nil
			}
			return []*kernel.Term{kernel.Push(kernel.Empty(t.Sort), t.Args[1])}
		}
		switch t.Op {
		case kernel.OpConcat:
			second = func(most int) []*kernel.Term { return some(t.Args[1], most, last) }
		case kernel.OpPush:
		default:
			return []*kernel.Term{t}
		}
		if last {
			end := second(most)
			return append(some(t.Args[0], most-len(end), last), end...)
		}
		start := some(t.Args[0], most, last)
		return append(start, second(most-len(start))...)
	}
	if all <= manyParts {
		return some(t, all, false), true
	}
	return append(some(t, shown, false), some(t, shown, true)...), false
}

// readable gives a list of bytes that all can be read.
func readable(t *kernel.Term) (string, bool) {
	var text []byte
	parts, whole := ends(t)
	if !whole {
		return "", false
	}
	for _, p := range parts {
		if p.Op != kernel.OpPush || p.Args[1].Op != kernel.OpNum || !p.Args[1].Num.IsInt64() {
			return "", false
		}
		n := p.Args[1].Num.Int64()
		if n < 32 || n > 126 || len(text) == shown {
			return "", false
		}
		text = append(text, byte(n))
	}
	return string(text), true
}

// untyped leaves out the type arguments at the end of a name.
func untyped(name string) string {
	at := strings.LastIndexByte(name, '@')
	if at < 0 {
		at = len(name)
	}
	if strings.HasPrefix(name, "[") || !strings.HasSuffix(name[:at], "]") {
		return core.PlainName(name)
	}
	depth := 0
	for i := at - 1; i > 0; i-- {
		switch name[i] {
		case ']':
			depth++
		case '[':
			if depth--; depth == 0 {
				return core.PlainName(name[:i] + name[at:])
			}
		}
	}
	return core.PlainName(name)
}

// less finds the a in a + 1.
func less(t *kernel.Term) (*kernel.Term, bool) {
	if n := len(t.Args); t.Op == kernel.OpAdd && n == 2 && t.Args[1].Op == kernel.OpNum && t.Args[1].Num.Cmp(big.NewInt(1)) == 0 {
		return t.Args[0], true
	}
	return nil, false
}

func (e *writer) sum(t *kernel.Term) string {
	var b strings.Builder
	for i, a := range t.Args {
		// Each part is written once. A second time at each level would double the work.
		var text string
		minus := false
		switch {
		case a.Op == kernel.OpAdd:
			text = e.sum(a)
		case a.Op == kernel.OpMul && a.Args[0].Op == kernel.OpNum && a.Args[0].Num.Cmp(big.NewInt(-1)) == 0:
			text, minus = e.show(a.Args[1]), true
		case a.Op == kernel.OpNum && a.Num.Sign() < 0:
			text, minus = e.show(a)[1:], true
		default:
			text = e.show(a)
		}
		switch {
		case minus && i > 0:
			b.WriteString(" - ")
		case minus:
			b.WriteString("-")
		case i > 0:
			b.WriteString(" + ")
		}
		b.WriteString(text)
	}
	return b.String()
}

// shown is how many elements of a long list are written out, of which the last
// few are those at its end.
const shown, ending = 40, 4

// list writes elements that follow each other as one list or one text.
func (e *writer) list(t *kernel.Term) string {
	var out []string
	var run []*kernel.Term
	flush := func() {
		if len(run) == 0 {
			return
		}
		var text []byte
		parts := make([]string, len(run))
		for i, x := range run {
			parts[i] = e.alone(x)
			if x.Op == kernel.OpNum && x.Num.IsInt64() && x.Num.Int64() >= 0 && x.Num.Int64() < 128 {
				text = append(text, byte(x.Num.Int64()))
			}
		}
		if n := len(run); n > shown && len(text) == n && !e.exact {
			out = append(out, fmt.Sprintf("%q...%q", text[:shown-ending], text[n-ending:]))
		} else if n > shown {
			parts = append(append(parts[:shown-ending:shown-ending], "..."), parts[n-ending:]...)
			out = append(out, "["+strings.Join(parts, ", ")+"]")
		} else if n > 1 && len(text) == n && !e.exact {
			out = append(out, fmt.Sprintf("%q", text))
		} else {
			out = append(out, "["+strings.Join(parts, ", ")+"]")
		}
		run = nil
	}
	parts, whole := ends(t)
	elements := !slices.ContainsFunc(parts, func(p *kernel.Term) bool { return p.Op != kernel.OpPush })
	for i, p := range parts {
		if !whole && !elements && i == len(parts)/2 {
			flush()
			out = append(out, "...")
		}
		if p.Op == kernel.OpPush {
			run = append(run, p.Args[1])
			continue
		}
		flush()
		out = append(out, e.show(p))
	}
	flush()
	switch len(out) {
	case 0:
		return "[]"
	case 1:
		return out[0]
	}
	return "(" + strings.Join(out, " + ") + ")"
}
