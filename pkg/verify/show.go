package verify

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

// show writes a formula the way the languages write it, for people and agents
// who look at a claim that failed.
func show(e *kernel.Env, t *kernel.Term) string {
	s := func(i int) string { return show(e, t.Args[i]) }
	join := func(ts []*kernel.Term, sep string) string {
		parts := make([]string, len(ts))
		for i, a := range ts {
			parts[i] = show(e, a)
		}
		return strings.Join(parts, sep)
	}
	infix := func(op string) string { return s(0) + " " + op + " " + s(1) }
	switch t.Op {
	case kernel.OpAdd:
		return "(" + sum(e, t) + ")"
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
		name, args := untyped(t.Name), t.Args
		if f, ok := strings.CutSuffix(name, ".call"); ok && strings.HasPrefix(name, "fn") {
			name, args = "("+f+")", args[1:]
		}
		return name + "(" + join(args, ", ") + ")"
	case kernel.OpVar:
		return core.Plain(untyped(t.Name))
	case kernel.OpLe:
		if a, ok := less(t.Args[0]); ok {
			return show(e, a) + " < " + s(1)
		}
		return infix("<=")
	case kernel.OpEq:
		if tag, n := t.Args[0], t.Args[1]; tag.Op == kernel.OpTag && n.Op == kernel.OpNum {
			return show(e, tag.Args[0]) + " is " + e.Data[tag.Args[0].Sort].Variants[n.Num.Int64()].Name
		}
		return infix("==")
	case kernel.OpNot:
		switch in := t.Args[0]; in.Op {
		case kernel.OpEq:
			if in.Args[0].Op != kernel.OpTag {
				return show(e, in.Args[0]) + " != " + show(e, in.Args[1])
			}
		case kernel.OpLe:
			if a, ok := less(in.Args[0]); ok {
				return show(e, in.Args[1]) + " <= " + show(e, a)
			}
			return show(e, in.Args[1]) + " < " + show(e, in.Args[0])
		}
		return "not " + s(0)
	case kernel.OpAnd, kernel.OpOr:
		word := map[kernel.Op]string{kernel.OpAnd: " and ", kernel.OpOr: " or "}[t.Op]
		if len(t.Args) == 1 {
			return s(0)
		}
		return "(" + join(t.Args, word) + ")"
	case kernel.OpForall:
		return "all(" + s(1) + " for " + s(0) + ")"
	case kernel.OpLen:
		return "len(" + s(0) + ")"
	case kernel.OpAt:
		return s(0) + "[" + s(1) + "]"
	case kernel.OpSet:
		return "set(" + join(t.Args, ", ") + ")"
	case kernel.OpSlice:
		return s(0) + "[" + s(1) + ":" + s(2) + "]"
	case kernel.OpRank:
		return "size(" + s(0) + ")"
	case kernel.OpCon:
		name := core.Plain(e.Data[t.Sort].Variants[t.Variant].Name)
		in := join(t.Args, ", ")
		if len(t.Args) == 0 || in == core.Nothing { // Ok alone is how programs write it
			return name
		}
		return name + "(" + in + ")"
	case kernel.OpField:
		return s(0) + "." + e.Data[t.Args[0].Sort].Variants[t.Variant].Names[t.Index]
	case kernel.OpEmpty, kernel.OpPush, kernel.OpConcat:
		return list(e, t)
	}
	return t.String()
}

// untyped leaves out the type arguments at the end of a name.
func untyped(name string) string {
	at := strings.LastIndexByte(name, '@')
	if at < 0 {
		at = len(name)
	}
	if strings.HasPrefix(name, "[") || !strings.HasSuffix(name[:at], "]") {
		return core.Plain(name)
	}
	depth := 0
	for i := at - 1; i > 0; i-- {
		switch name[i] {
		case ']':
			depth++
		case '[':
			if depth--; depth == 0 {
				return core.Plain(name[:i] + name[at:])
			}
		}
	}
	return core.Plain(name)
}

// less finds the a in a + 1.
func less(t *kernel.Term) (*kernel.Term, bool) {
	if n := len(t.Args); t.Op == kernel.OpAdd && n == 2 && t.Args[1].Op == kernel.OpNum && t.Args[1].Num.Cmp(big.NewInt(1)) == 0 {
		return t.Args[0], true
	}
	return nil, false
}

func sum(e *kernel.Env, t *kernel.Term) string {
	var b strings.Builder
	for i, a := range t.Args {
		text, minus := show(e, a), false
		if a.Op == kernel.OpAdd {
			text = sum(e, a)
		}
		if a.Op == kernel.OpMul && a.Args[0].Op == kernel.OpNum && a.Args[0].Num.Cmp(big.NewInt(-1)) == 0 {
			text, minus = show(e, a.Args[1]), true
		} else if a.Op == kernel.OpNum && a.Num.Sign() < 0 {
			text, minus = text[1:], true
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
func list(e *kernel.Env, t *kernel.Term) string {
	var out []string
	var run []*kernel.Term
	flush := func() {
		if len(run) == 0 {
			return
		}
		var text []byte
		parts := make([]string, len(run))
		for i, x := range run {
			parts[i] = show(e, x)
			if x.Op == kernel.OpNum && x.Num.IsInt64() && x.Num.Int64() >= 0 && x.Num.Int64() < 128 {
				text = append(text, byte(x.Num.Int64()))
			}
		}
		if n := len(run); n > shown && len(text) == n {
			out = append(out, fmt.Sprintf("%q...%q", text[:shown-ending], text[n-ending:]))
		} else if n > shown {
			parts = append(append(parts[:shown-ending:shown-ending], "..."), parts[n-ending:]...)
			out = append(out, "["+strings.Join(parts, ", ")+"]")
		} else if n > 1 && len(text) == n {
			out = append(out, fmt.Sprintf("%q", text))
		} else {
			out = append(out, "["+strings.Join(parts, ", ")+"]")
		}
		run = nil
	}
	for _, p := range kernel.Parts(t) {
		if p.Op == kernel.OpPush {
			run = append(run, p.Args[1])
			continue
		}
		flush()
		out = append(out, show(e, p))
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
