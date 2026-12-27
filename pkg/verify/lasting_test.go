package verify

import (
	"fmt"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/kernel"
	"github.com/saru-lang/saru/std"
)

const boxes = `
interface Low:
    fn low(self) -> int

type Plain(n: int) implements Low:
    fn low(self) -> int:
        return self.n

type Closed(n: int) implements Low:
    invariant self.n > 0

    opaque fn low(self) -> int:
        return self.n

type One[T: Low](x: T):
    invariant self.x.low() < 10

type Several[T: Low](x: T, y: T):
    invariant self.x.low() < self.y.low()
    invariant isClosed(self.x.low())
    invariant self.y.low() > 3

type Maybe[T: Low](x: Option[T]):
    invariant self.x is Some implies self.x.value.low() < 10

type All[T: Low](xs: List[T]):
    invariant all(x.low() < 10 for x in self.xs) and len(self.xs) > 0

type Inside[T: Low](one: One[T]):
    invariant self.one.x.low() > 0

opaque fn isClosed(n: int) -> bool:
    return n > 0
`

// The proof of a generic lemma or law assumes something of its parameters, and whoever uses
// it for particular types has to show that. So each use asks for what was assumed with the
// types put in, or for more, be the methods of these types open or closed.
func TestInstancesAskForWhatTheProofAssumed(t *testing.T) {
	t.Parallel()
	code, calls, takes := "", "", []string{}
	for _, of := range []string{"One", "Several", "Maybe", "All", "Inside"} {
		for depth := range 3 {
			at := func(t string) string {
				return strings.Repeat("List[", depth) + of + "[" + t + "]" + strings.Repeat("]", depth)
			}
			name := fmt.Sprintf("same%s%d", of, depth)
			code += fmt.Sprintf("lemma %s[T: Low](a: %s):\n    ensure a == a\n    pass\n\n", name, at("T"))
			for _, with := range []string{"Plain", "Closed"} {
				p := strings.ToLower(of+with) + strconv.Itoa(depth)
				takes = append(takes, p+": "+at(with))
				calls += "    " + name + "(" + p + ")\n"
			}
		}
	}
	code += "lemma each(" + strings.Join(takes, ", ") + "):\n    ensure 1 == 1\n" + calls
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": boxes, "a.sa": code}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	g := &gen{prog: prog, bound: map[*core.Expr]*kernel.Term{}}
	proofs := map[core.Pos]*core.Fn{}
	for _, f := range prog.Fns {
		if f.Proof && !f.Instance {
			proofs[f.Pos] = f
		}
	}
	compared, says := 0, 0
	for _, f := range prog.Fns {
		if !f.Proof || !f.Instance || proofs[f.Pos] == nil {
			continue
		}
		assumed, asked := g.ofTypes(proofs[f.Pos]), g.ofTypes(f)
		compared, says = compared+1, says+len(assumed)
		for _, a := range assumed {
			if !slices.Contains(asked, a) {
				t.Errorf("the proof of %s assumed\n  %s\nand %s asks for\n  %s", proofs[f.Pos].Name, a, f.Name, strings.Join(asked, "\n  "))
			}
		}
	}
	if len(takes) != compared || says < 6*compared/5 {
		t.Errorf("%d facts of %d uses were compared", says, compared)
	}
}

var typeNames = regexp.MustCompile(`[\w:~' ]+\.([a-zA-Z]\w*\()`)

// ofTypes writes what is asked by the types of the parameters, without the names of types.
func (g *gen) ofTypes(f *core.Fn) (out []string) {
	in := env{}
	for _, p := range f.Params {
		in[p.Name] = kernel.Var(p.Name, sortOf(p.Type))
	}
	for _, c := range g.requires(f, in) {
		if !c.lasting {
			continue
		}
		var plain strings.Builder
		deep := 0
		for _, r := range c.f.String() {
			switch {
			case r == '[':
				deep++
			case r == ']':
				deep--
			case deep == 0:
				plain.WriteRune(r)
			}
		}
		out = append(out, typeNames.ReplaceAllString(plain.String(), "$1"))
	}
	return out
}
