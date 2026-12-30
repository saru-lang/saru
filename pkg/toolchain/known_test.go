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
	"time"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// Random programs with nearly all that the language has give what Go computes from the same tree,
// so a mistake that the interpreter shares with the compiler shows too. Each is written in two ways
// that mean the same: one is plain, and the other has other names, a helper where the first has a
// block or a list with for, statements in another order, and code that nothing needs. PROGRAMS, SEED
// and PART are those of TestRandomPrograms.
//
// [spec: building/optimizations-keep-the-meaning]
func TestRandomAnswers(t *testing.T) {
	t.Parallel()
	target := tested(t)
	count, first := 20, 1
	if n, err := strconv.Atoi(os.Getenv("PROGRAMS")); err == nil {
		count = n
	}
	if n, err := strconv.Atoi(os.Getenv("SEED")); err == nil {
		first = n
	}
	of, parts, err := partOf(os.Getenv("PART"))
	if err != nil {
		t.Fatal(err)
	}
	for i := of; i < count; i += parts {
		t.Run(strconv.Itoa(first+i), func(t *testing.T) {
			t.Parallel()
			tryKnown(t, int64(first+i), target, count < 40)
		})
	}
}

// A knownTry is one way to write a program and to compile it.
type knownTry struct {
	seed    uint64 // of the way to write it
	without []string
	spills  int
}

// tryKnown compares one program with what Go says. In a hurry, it compiles two of its three forms.
func tryKnown(t *testing.T, seed int64, target string, hurries bool) {
	r := rand.New(rand.NewSource(seed))
	var inputs [][]int64
	for n := range 6 {
		xs := make([]int64, []int{0, 1, 3, 5, 9, 17}[n])
		for i := range xs {
			if xs[i] = r.Int63n(9) - 2; r.Intn(3) == 0 {
				xs[i] = pickOf(r, knownInts...)
			}
		}
		inputs = append(inputs, xs)
	}
	var p *knownProgram
	var wants [][]any
	var loaded *core.Program
	for loaded == nil {
		var ok bool
		p = newKnownProgram(r)
		if wants, ok = p.mends(inputs); ok && len(p.write(0, false)) < 40000 {
			var says string
			// A few forms are refused in some places, which is no fault.
			if loaded, says = p.load(0); loaded == nil {
				t.Logf("seed %d is refused: %s", seed, says)
			}
		}
	}
	var some []string
	for _, pass := range ir.Passes {
		if r.Intn(3) == 0 {
			some = append(some, pass)
		}
	}
	dir := t.TempDir()
	for i, try := range []knownTry{{0, nil, 0}, {uint64(2*seed + r.Int63n(2)), nil, spilled(seed)}, {uint64(2*seed + 1 + r.Int63n(2)), some, spilled(seed / 6)}} {
		if i == 1 && hurries {
			continue
		}
		if i > 0 {
			var says string
			if loaded, says = p.load(try.seed); loaded == nil {
				t.Logf("seed %d is refused as %d: %s", seed, try.seed, says)
				if os.Getenv("DUMP") != "" {
					os.WriteFile(os.Getenv("DUMP")+fmt.Sprint(seed)+".sa", []byte(says+"\n"+p.text), 0o644)
				}
				continue
			}
		}
		wrong := p.differs(loaded, dir, target, try, inputs, wants)
		if wrong == "" {
			continue
		}
		again := func() string {
			wants, ok := p.mends(inputs)
			if !ok {
				return ""
			}
			loaded, _ := p.load(try.seed)
			if loaded == nil {
				return ""
			}
			return p.differs(loaded, dir, target, try, inputs, wants)
		}
		first := p.text
		p.shorten(func() bool {
			word, _, _ := strings.Cut(wrong, " ")
			return strings.HasPrefix(again(), word)
		})
		says := again()
		if says == "" { // what it was does not come again
			says, p.text = "once "+wrong, first
		}
		t.Fatalf("seed %d, written as %d, without %v, spills %d: %s\n%s", seed, try.seed, try.without, try.spills, says, p.text)
	}
}

// load gives what the compiler makes from the program, written in one way, or says why it refuses it.
func (p *knownProgram) load(seed uint64) (*core.Program, string) {
	says := ""
	for _, exact := range []bool{false, true} {
		if p.isExact && !exact {
			continue // it was refused so when it was written in another way
		}
		p.text = p.write(seed, exact)
		prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"a.sa": p.text, "spec.sa": randomSpec}, Shown: true}, std.Module)
		if d == nil {
			p.isExact = exact
			return prog, ""
		}
		says = d.Message + "\n        " + strings.TrimSpace(strings.Split(p.text+"\n", "\n")[d.Pos.Line-1]) + fmt.Sprint(" at ", d.Pos.Col)
	}
	return nil, says
}

// differs says how the program, compiled in one way, does something else than Go.
func (p *knownProgram) differs(prog *core.Program, dir, target string, try knownTry, inputs [][]int64, wants [][]any) (wrong string) {
	defer func() {
		if why := recover(); why != nil {
			wrong = fmt.Sprintf("panic: %v", why)
		}
	}()
	f := prog.Fn("f")
	made, err := executable(prog, f, native.Options{CheckMemory: true, Target: target, Without: try.without, Spills: try.spills})
	if err != nil {
		return "uncompiled: " + err.Error()
	}
	exe := filepath.Join(dir, "f")
	if err := install(exe, made); err != nil {
		return "uninstalled: " + err.Error()
	}
	for i, xs := range inputs {
		var args, want []string
		for _, x := range xs {
			args = append(args, fmt.Sprint(x))
		}
		for _, x := range wants[i] {
			want = append(want, fmt.Sprint(x))
		}
		out, err := starting.run(false, exe, args...)
		if got := strings.TrimSpace(out); err != nil || got != strings.Join(want, " ") {
			says := ""
			if v, err := interp.Run(prog, f, []*interp.Value{interp.ListValue(xs...)}); err != nil {
				says = err.Error()
			} else {
				for _, p := range v.Parts {
					says += p.String() + " "
				}
			}
			return fmt.Sprintf("wrong: f(%v) gives %q, %v\n%s\nand the interpreter %s", xs, got, err, strings.Join(want, " "), says)
		}
	}
	return ""
}

// shorten leaves out statements, and puts parts of expressions in the place of the whole, as long as
// the program stays wrong.
func (p *knownProgram) shorten(wrong func() bool) {
	until := time.Now().Add(40 * time.Second)
	if p.isShort = true; !wrong() {
		p.isShort = false
	}
	for changed := true; changed; {
		changed = false
		var steps []*stmt
		p.each(func(b *knownBlock) { b.walk(func(*expr) {}, func(s *stmt) { steps = append(steps, s) }) })
		slices.Reverse(steps)
		for _, s := range steps {
			if time.Now().After(until) {
				return
			}
			if s.gone || p.needs(s) {
				continue
			}
			if s.gone = true; wrong() {
				changed = true
			} else {
				s.gone = false
			}
		}
		var parts []*expr
		p.each(func(b *knownBlock) { b.walk(func(x *expr) { parts = append(parts, x) }, nil) })
		for _, x := range parts {
			if len(x.args) == 0 || x.place || len(x.binds) > 0 && x.args[0] == nil {
				continue
			}
			was := *x
			for _, less := range append([]*expr{p.g.closed(x.t, 0)}, x.args...) {
				if time.Now().After(until) {
					return
				}
				if less.t != x.t || less.place && !x.t.isPlain() || less.size() >= was.size() || p.lacks(&was, less) {
					continue
				}
				if *x = *less; wrong() {
					changed = true
					break
				}
				*x = was
			}
		}
	}
}

func (x *expr) size() (n int) {
	x.walk(func(*expr) { n++ })
	return n
}

// lacks says that a part reads a name that only the whole makes.
func (p *knownProgram) lacks(whole, part *expr) bool {
	return slices.ContainsFunc(part.outer(), func(v *knownVar) bool { return slices.Contains(whole.binds, v) })
}

// needs says that something else reads what a statement makes, or that a function ends with it.
func (p *knownProgram) needs(s *stmt) (needed bool) {
	for _, r := range p.routines {
		if r.body.list[len(r.body.list)-1] == s {
			return true
		}
	}
	s.gone = true
	defer func() { s.gone = false }()
	p.each(func(b *knownBlock) {
		b.walk(func(x *expr) { needed = needed || x.v != nil && slices.Contains(s.declares, x.v) }, func(o *stmt) {
			for _, v := range s.declares {
				needed = needed || slices.Contains(o.writes, v) || slices.Contains(o.moves, v)
			}
		})
	})
	return needed
}
