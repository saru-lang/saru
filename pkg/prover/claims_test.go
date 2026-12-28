package prover

import (
	"compress/gzip"
	"encoding/gob"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/kernel"
)

// kept is a claim of the library as testdata/written has it: all that was known there, the defs
// that this leads to, and the steps that somebody would write.
type kept struct {
	ID, From, Fn, What, Pos string
	Hyps                    []int
	Goal                    int
	Texts                   []string
	Terms                   []struct {
		Op             uint8
		Sort, Name     int
		Num            string
		Args           []int
		Variant, Index int
	}
	Defs []struct {
		Name               string
		Params             []int
		Sort               string
		Body, Promise, Out int
		Lemmas             []struct {
			Params     []int
			Claim, Arg int
			Form       uint8
			Tail       bool
			Tells      bool
			Whole      bool
			List       string
		}
		Shut, Means bool
	}
	Data   map[string]*kernel.Data
	Opaque []string
	Steps  []struct {
		Kind, Name string // unfold, promise, lemma or inst, and whose
		Nth, Fact  int
		Args       []int
	}
}

// readClaim gives a claim with the facts of its steps, each of which the kernel gives.
func readClaim(t *testing.T, path string) (*kernel.Env, kernel.Sequent, []string) {
	t.Helper()
	r, err := os.Open(path)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Close()
	z, err := gzip.NewReader(r)
	if err != nil {
		t.Fatal(err)
	}
	var k kept
	if err := gob.NewDecoder(z).Decode(&k); err != nil {
		t.Fatal(err)
	}
	terms := make([]*kernel.Term, len(k.Terms))
	at := func(i int) *kernel.Term {
		if i < 0 {
			return nil
		}
		return terms[i]
	}
	list := func(is []int) (out []*kernel.Term) {
		for _, i := range is {
			out = append(out, terms[i])
		}
		return out
	}
	for i, x := range k.Terms {
		terms[i] = &kernel.Term{Op: kernel.Op(x.Op), Sort: kernel.Sort(k.Texts[x.Sort]), Name: k.Texts[x.Name], Args: list(x.Args), Variant: x.Variant, Index: x.Index}
		if terms[i].Op == kernel.OpNum {
			terms[i].Num, _ = new(big.Int).SetString(x.Num, 10)
		}
	}
	env := &kernel.Env{Defs: map[string]*kernel.Def{}, Data: map[kernel.Sort]*kernel.Data{}, Opaque: map[kernel.Sort]bool{}}
	for s, d := range k.Data {
		env.Data[kernel.Sort(s)] = d
	}
	for _, s := range k.Opaque {
		env.Opaque[kernel.Sort(s)] = true
	}
	for _, d := range k.Defs {
		def := &kernel.Def{Name: d.Name, Params: list(d.Params), Sort: kernel.Sort(d.Sort), Body: at(d.Body), Promise: at(d.Promise), Out: at(d.Out), Shut: d.Shut, Means: d.Means, Nameless: strings.HasPrefix(d.Name, "[")}
		for _, l := range d.Lemmas {
			def.Lemmas = append(def.Lemmas, &kernel.Lemma{Params: list(l.Params), Claim: at(l.Claim), Arg: l.Arg, Form: kernel.Op(l.Form), Tail: l.Tail, Tells: l.Tells, Whole: l.Whole, List: l.List})
		}
		env.Defs[d.Name] = def
	}
	sq := kernel.Sequent{Hyps: list(k.Hyps), Goal: at(k.Goal)}
	var written []string
	for _, s := range k.Steps {
		step := &kernel.Step{Rule: map[string]kernel.Rule{"unfold": kernel.Unfold, "promise": kernel.Promised, "lemma": kernel.Known, "inst": kernel.Inst}[s.Kind]}
		scope := map[int]*kernel.Term{}
		switch d := env.Defs[s.Name]; s.Kind {
		case "inst":
			scope[0], step.Hyps, step.Terms = at(s.Fact), []int{0}, list(s.Args)
			written = append(written, fmt.Sprint("inst ", step.Terms))
		case "lemma":
			call := kernel.App(s.Name, d.Sort)
			for _, p := range d.Params {
				call.Args = append(call.Args, kernel.Var("any "+p.Name, p.Sort))
			}
			step.Terms = append([]*kernel.Term{call, kernel.Num(int64(s.Nth))}, list(s.Args)...)
			written = append(written, fmt.Sprint(s.Name, " ", list(s.Args)))
		default:
			step.Terms = []*kernel.Term{kernel.App(s.Name, d.Sort, list(s.Args)...)}
			written = append(written, fmt.Sprint(s.Kind, " ", step.Terms[0]))
		}
		facts, err := kernel.Apply(env, scope, step)
		if err != nil {
			t.Fatal(path, s.Kind, s.Name, err)
		}
		sq.Hyps = append(sq.Hyps, facts[0]...)
	}
	return env, sq, written
}

// stillOpen has the claims that need more to be written. In m0010-14 two numbers are each known to
// be 0 or 1, and nobody has written the cases.
var stillOpen = map[string]bool{"m0010-14": true}

func TestWrittenClaims(t *testing.T) {
	files, err := filepath.Glob("testdata/written/*.claim")
	if err != nil || len(files) == 0 {
		t.Fatal("no claims", err)
	}
	for _, f := range files {
		name := strings.TrimSuffix(filepath.Base(f), ".claim")
		t.Run(name, func(t *testing.T) {
			env, sq, written := readClaim(t, f)
			start := time.Now()
			p := Written(env, sq)
			took := time.Since(start)
			if p == nil {
				if !stillOpen[name] {
					t.Errorf("not shown after %v with %d facts by %q", took, len(sq.Hyps), written)
				}
				return
			}
			if err := kernel.Check(env, sq, p); err != nil {
				t.Error(err)
			}
			if stillOpen[name] {
				t.Error("this is shown now")
			}
			t.Log(took, len(sq.Hyps), "facts")
		})
	}
}
