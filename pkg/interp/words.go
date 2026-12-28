package interp

import (
	"math/big"
	"regexp"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
)

// How strongly the parts of an expression hold together, the loosest first.
const (
	byCond = iota
	byImplies
	byOr
	byAnd
	byNot
	byOrder
	bySum
	byProduct
	bySign
	byDot
)

var operators = map[core.Kind]struct {
	says  string
	holds int
}{
	core.Or: {" or ", byOr}, core.And: {" and ", byAnd},
	core.Eq: {" == ", byOrder}, core.Ne: {" != ", byOrder}, core.Lt: {" < ", byOrder}, core.Le: {" <= ", byOrder},
	core.Add: {" + ", bySum}, core.Sub: {" - ", bySum}, core.Concat: {" + ", bySum},
	core.Mul: {" * ", byProduct}, core.Div: {" // ", byProduct}, core.Mod: {" % ", byProduct},
}

var plainName = regexp.MustCompile(`^[A-Za-z]\w*$`)

// inWords writes an expression as a program has it, or gives "" for one that it has other
// words for. home is the module that it is for.
func inWords(e *core.Expr, home string) (out string) {
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(tooLong); !ok {
				panic(r)
			}
			out = ""
		}
	}()
	return (&speaker{home}).say(e, byCond)
}

type speaker struct{ home string }

func (w *speaker) name(n string) string {
	if !plainName.MatchString(n) {
		panic(tooLong{})
	}
	return n
}

func (w *speaker) list(es []*core.Expr) string {
	parts := make([]string, len(es))
	for i, e := range es {
		parts[i] = w.say(e, byCond)
	}
	return strings.Join(parts, ", ")
}

// say writes an expression, in brackets if what is around it holds more strongly.
func (w *speaker) say(e *core.Expr, around int) string {
	says, holds := w.parts(e)
	if holds < around {
		return "(" + says + ")"
	}
	return says
}

func (w *speaker) parts(e *core.Expr) (string, int) {
	switch e.Kind {
	case core.Num:
		return grouped(e.Num), byDot
	case core.Truth:
		return strings.ToLower(e.Name), byDot
	case core.Var:
		return w.name(e.Name), byDot
	case core.Old:
		return "old(" + w.name(e.Name) + ")", byDot
	case core.Set:
		return "set(" + w.list(e.Args) + ")", byDot
	case core.Neg:
		return "-" + w.say(e.Args[0], bySign), bySign
	case core.Shown, core.Model, core.Fit:
		return w.parts(e.Args[0])
	case core.Not:
		switch of := e.Args[0]; of.Kind {
		case core.Lt:
			return w.say(of.Args[1], bySum) + " <= " + w.say(of.Args[0], bySum), byOrder
		case core.Le:
			return w.say(of.Args[1], bySum) + " < " + w.say(of.Args[0], bySum), byOrder
		case core.Eq:
			return w.say(of.Args[0], bySum) + " != " + w.say(of.Args[1], bySum), byOrder
		case core.Is:
			return w.say(of.Args[0], byDot) + " is not " + w.name(core.Plain(of.Name)), byOrder
		}
		return "not " + w.say(e.Args[0], byNot), byNot
	case core.Is:
		return w.say(e.Args[0], byDot) + " is " + w.name(core.Plain(e.Name)), byOrder
	case core.Or:
		if e.Args[0].Kind == core.Not {
			return w.say(e.Args[0].Args[0], byOr) + " implies " + w.say(e.Args[1], byImplies), byImplies
		}
	case core.And:
		// 0 <= i and i < n is written as one.
		first := e.Args[0]
		for first.Kind == core.And {
			first = first.Args[1]
		}
		if next := e.Args[1]; ordered(first) && ordered(next) {
			a, b := w.say(first.Args[1], bySum), w.say(next.Args[0], bySum)
			if a == b {
				return w.say(e.Args[0], byAnd) + operators[next.Kind].says + w.say(next.Args[1], bySum), byAnd
			}
		}
	case core.Cond:
		return w.say(e.Args[1], byImplies) + " if " + w.say(e.Args[0], byImplies) + " else " + w.say(e.Args[2], byCond), byCond
	case core.Len:
		return "len(" + w.say(e.Args[0], byCond) + ")", byDot
	case core.Index:
		return w.say(e.Args[0], byDot) + "[" + w.say(e.Args[1], byCond) + "]", byDot
	case core.SliceOf:
		return w.say(e.Args[0], byDot) + "[" + w.say(e.Args[1], byCond) + ":" + w.say(e.Args[2], byCond) + "]", byDot
	case core.ListOf:
		return "[" + w.list(e.Args) + "]", byDot
	case core.Field:
		return w.say(e.Args[0], byDot) + "." + w.name(e.Name), byDot
	case core.All, core.Any:
		word, n := "all(", len(e.Args)-1
		if e.Kind == core.Any {
			word = "any("
		}
		over := w.say(e.Args[0], byImplies)
		if n == 2 {
			if over = "range(" + over + ", " + w.say(e.Args[1], byCond) + ")"; e.Args[0].Kind == core.Num && e.Args[0].Num.Sign() == 0 {
				over = "range(" + w.say(e.Args[1], byCond) + ")"
			}
		}
		return word + w.say(e.Args[n], byImplies) + " for " + w.name(e.Name) + " in " + over + ")", byDot
	case core.Call:
		name := core.PlainName(e.Name)
		if i := strings.LastIndex(name, "."); i >= 0 {
			// A method is called on its value, and a function of another module by the name
			// of that.
			module, own := name[:i], name[i+1:]
			if j := strings.LastIndexAny(module, "./"); len(e.Args) > 0 && module != "" && module[j+1] >= 'A' && module[j+1] <= 'Z' {
				return w.say(e.Args[0], byDot) + "." + w.name(own) + "(" + w.list(e.Args[1:]) + ")", byDot
			}
			if strings.ReplaceAll(module, ".", "/") == w.home {
				return w.name(own) + "(" + w.list(e.Args) + ")", byDot
			}
			return w.name(module[strings.LastIndexAny(module, "./")+1:]) + "." + w.name(own) + "(" + w.list(e.Args) + ")", byDot
		}
		return w.name(name) + "(" + w.list(e.Args) + ")", byDot
	}
	if op, ok := operators[e.Kind]; ok {
		right := op.holds + 1
		if op.holds == byOrder {
			return w.say(e.Args[0], bySum) + op.says + w.say(e.Args[1], bySum), byOrder
		}
		if e.Kind == core.And || e.Kind == core.Or {
			right = op.holds
		}
		return w.say(e.Args[0], op.holds) + op.says + w.say(e.Args[1], right), op.holds
	}
	panic(tooLong{})
}

func ordered(e *core.Expr) bool { return e.Kind == core.Lt || e.Kind == core.Le }

// grouped writes a number, a long one in groups of three digits.
func grouped(n *big.Int) string {
	s := n.String()
	digits := strings.TrimPrefix(s, "-")
	if len(digits) < 5 {
		return s
	}
	var out strings.Builder
	out.WriteString(s[:len(s)-len(digits)])
	for i, c := range digits {
		if i > 0 && (len(digits)-i)%3 == 0 {
			out.WriteByte('_')
		}
		out.WriteRune(c)
	}
	return out.String()
}
