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
