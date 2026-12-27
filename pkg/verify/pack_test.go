package verify

import (
	"bytes"
	"encoding/gob"
	"math/big"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/kernel"
)

// updated is a list after n updates that each read it twice. Its text has more
// than 2^n terms.
func updated(n int64) *kernel.Term {
	list := kernel.Var("xs", kernel.ListOf(kernel.Int))
	for i := range n {
		list = kernel.Set(list, kernel.Num(i), kernel.At(list, kernel.Num(i+1)))
	}
	return list
}

func TestPackedProofs(t *testing.T) {
	list := updated(60)
	proof := &kernel.Step{
		Rule: kernel.Split, Hyps: []int{3}, Terms: []*kernel.Term{list, kernel.Num(0)}, Out: 7,
		Next: []*kernel.Step{
			{Rule: kernel.Linear, Coefs: []kernel.Coef{{Hyp: 2, By: big.NewRat(-1, 3)}}},
			{Rule: kernel.ListLen, Terms: []*kernel.Term{list}},
		},
	}
	data, err := pack(proof)
	if err != nil {
		t.Fatal(err)
	}
	if len(data) > 10000 {
		t.Errorf("the proof takes %d bytes", len(data))
	}
	got, err := unpack(data)
	if err != nil {
		t.Fatal(err)
	}
	if got.Rule != proof.Rule || got.Hyps[0] != 3 || got.Out != 7 || len(got.Next) != 2 {
		t.Errorf("the first step became %+v", got)
	}
	if got.Terms[0].Key() != list.Key() || got.Terms[1].Key() != kernel.Num(0).Key() {
		t.Error("the terms are not the same")
	}
	if got.Next[1].Terms[0] != got.Terms[0] {
		t.Error("two steps no longer share a term")
	}
	if c := got.Next[0].Coefs[0]; c.Hyp != 2 || c.By.Cmp(big.NewRat(-1, 3)) != 0 {
		t.Errorf("a factor became %v", c)
	}
}

func TestDamagedProofsAreRefused(t *testing.T) {
	itself := []entry{{Op: kernel.OpNot, Sort: kernel.Bool, Parts: []int{0}}}
	for name, p := range map[string]packed{
		"a term inside itself":    {Table: itself, Proof: &line{}},
		"a part before the first": {Table: []entry{{Parts: []int{-1}}}, Proof: &line{}},
		"a step about no term":    {Proof: &line{About: []int{0}}},
		"no step":                 {},
	} {
		var b bytes.Buffer
		if err := gob.NewEncoder(&b).Encode(p); err != nil {
			t.Fatal(err)
		}
		if _, err := unpack(b.Bytes()); err == nil {
			t.Errorf("%s is accepted", name)
		}
	}
}

// A text and a list of numbers have one sort in the kernel.
func TestSidesThatReadAlikeAreToldApart(t *testing.T) {
	env, list := &kernel.Env{}, kernel.ListOf(kernel.Int)
	text := func(s string) *kernel.Term {
		out := kernel.Empty(list)
		for _, c := range s {
			out = kernel.Push(out, kernel.Num(int64(c)))
		}
		return out
	}
	of := func(kind, s string) *kernel.Term { return kernel.App("encode["+kind+"]", list, text(s)) }
	a, b := of("list[int]", "hi"), of("list[u8']", "hi")
	for _, c := range []struct {
		goal *kernel.Term
		want string
	}{
		{kernel.Eq(a, b), "encode[List[int]]([104, 105]) == encode[bytes]([104, 105])"},
		{kernel.Not(kernel.Eq(a, b)), "encode[List[int]]([104, 105]) != encode[bytes]([104, 105])"},
		{kernel.Eq(of("list[u8']", "ha"), b), `encode("ha") == encode("hi")`},
	} {
		if got := show(env, c.goal); got != c.want {
			t.Errorf("got %s, want %s", got, c.want)
		}
	}
}

func TestLongFormulasAreCut(t *testing.T) {
	env := &kernel.Env{}
	text := show(env, kernel.Le(kernel.Len(updated(60)), kernel.Num(3)))
	if len(text) > 1000 || !strings.HasPrefix(text, "len(set(") || !strings.HasSuffix(text, " <= 3") || !strings.Contains(text, "…") {
		t.Errorf("a long formula is shown as %s", text)
	}
	if text := show(env, kernel.Len(updated(7))); strings.Contains(text, "…") {
		t.Errorf("a formula of moderate length is cut: %s", text)
	}
}

// A call within a call takes as long as it has parts, in both ways to write it.
func TestDeepCallsAreWrittenOnce(t *testing.T) {
	call, want := kernel.Var("n", kernel.Int), "n"
	for range 60 {
		call, want = kernel.App("f", kernel.Int, call), "f("+want+")"
	}
	o := &Obligation{Env: &kernel.Env{}, Sequent: kernel.Sequent{Goal: kernel.Eq(call, kernel.Num(1))}}
	for _, text := range []string{show(o.Env, o.Sequent.Goal), o.reads().write(o.Sequent.Goal)} {
		if text != want+" == 1" {
			t.Errorf("the call is shown as %s", text)
		}
	}
}

// A sum within a sum within a sum takes as long as it has parts, and not twice as long for
// each of them: this one would never end.
func TestDeepSumsAreWrittenOnce(t *testing.T) {
	sum, want := kernel.Var("n", kernel.Int), "n"
	for range 200 {
		sum, want = kernel.Add(sum, kernel.Mul(kernel.Num(-1), kernel.Var("k", kernel.Int))), want+" - k"
	}
	if text := show(&kernel.Env{}, sum); text != "("+want+")" {
		t.Errorf("the sum is shown as %s", text)
	}
}
