package prover

import (
	"compress/gzip"
	"encoding/gob"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"slices"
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

// byCases has the claims that also need cases to be written, and the facts that these are the
// cases of. In m0010-14 two numbers are each known to be 0 or 1, which nothing tries by itself.
var byCases = map[string][]int{"m0010-14": {27, 28}}

// inCases gives a claim once for each way in which the cases of the facts can come together.
func inCases(sq kernel.Sequent, facts []int) []kernel.Sequent {
	out := []kernel.Sequent{sq}
	for _, f := range facts {
		var next []kernel.Sequent
		for _, sq := range out {
			for _, c := range sq.Hyps[f].Args {
				next = append(next, kernel.Sequent{Hyps: append(slices.Clone(sq.Hyps), c), Goal: sq.Goal})
			}
		}
		out = next
	}
	return out
}

func TestWrittenClaims(t *testing.T) {
	files, err := filepath.Glob("testdata/written/*.claim")
	if err != nil || len(files) == 0 {
		t.Fatal("no claims", err)
	}
	for _, f := range files {
		name := strings.TrimSuffix(filepath.Base(f), ".claim")
		t.Run(name, func(t *testing.T) {
			env, sq, written := readClaim(t, f)
			facts := byCases[name]
			for _, i := range facts {
				if sq.Hyps[i].Op != kernel.OpOr {
					t.Fatalf("%v has no cases", sq.Hyps[i])
				}
			}
			if len(facts) > 0 && withoutLimit(env, sq) != nil {
				t.Error("this is shown without its cases")
			}
			for i, sq := range inCases(sq, facts) {
				start := time.Now()
				p := withoutLimit(env, sq)
				took := time.Since(start)
				if p == nil {
					t.Errorf("case %d is not shown after %v with %d facts by %q", i, took, len(sq.Hyps), written)
					continue
				}
				if err := kernel.Check(env, sq, p); err != nil {
					t.Error(err)
				}
				t.Log(took, len(sq.Hyps), "facts")
			}
		})
	}
}

// withoutLimit is Written for as long as it takes, so that what is shown is no matter of the limit.
func withoutLimit(env *kernel.Env, sq kernel.Sequent) *kernel.Step {
	p, _ := writtenWithin(newSaid(), env, sq, nil, boundless)
	return p
}

// These claims of the library once led Written on without end: a fact that all of a list are those
// of another at the places next to them, one that there is a place for each, all for the numbers of
// a range, lists of eight elements that are each in several lists, products, and fractions of a
// thousand bits.
func TestWrittenEnds(t *testing.T) {
	files, err := filepath.Glob("testdata/ends/*.claim")
	if err != nil || len(files) == 0 {
		t.Fatal("no claims", err)
	}
	const most = 200000
	for _, f := range files {
		t.Run(strings.TrimSuffix(filepath.Base(f), ".claim"), func(t *testing.T) {
			t.Parallel()
			env, sq, _ := readClaim(t, f)
			if _, worked := writtenWithin(newSaid(), env, sq, nil, most); worked >= most {
				t.Errorf("no end after %d steps with %d facts", worked, len(sq.Hyps))
			} else {
				t.Log(worked, "steps")
			}
		})
	}
}

// These claims of the library were lost to the search when Written was changed, though most of them
// are shown in a fraction of its limit. They stand for the functions that a setting broke, which only a
// proof of all of std shows otherwise:
//
//   - compressNamed, windowTable and clean-129 where the nearest of 40 to 100 facts did not come first
//   - clean-120 and poolSend where the cases of a claim got too few steps before all facts were there
//   - countFacts where each term with a part that takes too long to compute was paid for in full
func TestWrittenKeepsToItsLimit(t *testing.T) {
	files, err := filepath.Glob("testdata/tight/*.claim")
	if err != nil || len(files) == 0 {
		t.Fatal("no claims", err)
	}
	for _, f := range files {
		t.Run(strings.TrimSuffix(filepath.Base(f), ".claim"), func(t *testing.T) {
			t.Parallel()
			env, sq, _ := readClaim(t, f)
			p, worked := writtenWithin(newSaid(), env, sq, nil, writtenMost)
			if p == nil {
				t.Fatalf("not shown after %d of %d steps, with %d facts", worked, writtenMost, len(sq.Hyps))
			}
			if err := kernel.Check(env, sq, p); err != nil {
				t.Error(err)
			}
			t.Log(worked, "steps")
		})
	}
}

func TestWrittenGivesUp(t *testing.T) {
	env, sq, _ := readClaim(t, "testdata/ends/m0184-3.claim")
	if p, worked := writtenWithin(newSaid(), env, sq, nil, 5); p != nil || worked < 5 || worked > 5000 {
		t.Errorf("a limit of 5 steps: shown %v after %d", p != nil, worked)
	}
}
