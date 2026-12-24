package verify

import (
	"bytes"
	"encoding/gob"
	"errors"
	"math/big"

	"github.com/saru-lang/saru/pkg/kernel"
)

// packed is a proof as a file has it. Its terms stand in one table, each after
// the terms it is made of, because terms share their parts: written out in full,
// a list after a few updates of its elements would fill gigabytes.
type packed struct {
	Table []entry
	Proof *line
}

// entry is a term that names its parts by their places in the table.
type entry struct {
	Op             kernel.Op
	Sort           kernel.Sort
	Name           string
	Num            *big.Int
	Parts          []int
	Variant, Index int
}

// line is a step that names its terms by their places in the table.
type line struct {
	Rule  kernel.Rule
	Hyps  []int
	About []int
	Coefs []kernel.Coef
	Out   int
	Next  []*line
}

func pack(proof *kernel.Step) ([]byte, error) {
	var p packed
	places := map[*kernel.Term]int{}
	var term func(t *kernel.Term) int
	terms := func(ts []*kernel.Term) []int {
		out := make([]int, len(ts))
		for i, t := range ts {
			out[i] = term(t)
		}
		return out
	}
	term = func(t *kernel.Term) int {
		at, ok := places[t]
		if !ok {
			e := entry{t.Op, t.Sort, t.Name, t.Num, terms(t.Args), t.Variant, t.Index}
			at = len(p.Table)
			places[t], p.Table = at, append(p.Table, e)
		}
		return at
	}
	var step func(s *kernel.Step) *line
	step = func(s *kernel.Step) *line {
		l := &line{Rule: s.Rule, Hyps: s.Hyps, About: terms(s.Terms), Coefs: s.Coefs, Out: s.Out}
		for _, n := range s.Next {
			l.Next = append(l.Next, step(n))
		}
		return l
	}
	p.Proof = step(proof)
	var b bytes.Buffer
	err := gob.NewEncoder(&b).Encode(p)
	return b.Bytes(), err
}

var errDamaged = errors.New("the proof is damaged")

func unpack(data []byte) (*kernel.Step, error) {
	var p packed
	if err := gob.NewDecoder(bytes.NewReader(data)).Decode(&p); err != nil {
		return nil, err
	}
	table := make([]*kernel.Term, 0, len(p.Table))
	// Only what is in the table by now can be named, so no term contains itself.
	terms := func(places []int) ([]*kernel.Term, error) {
		out := make([]*kernel.Term, len(places))
		for i, at := range places {
			if at < 0 || at >= len(table) {
				return nil, errDamaged
			}
			out[i] = table[at]
		}
		return out, nil
	}
	for _, e := range p.Table {
		args, err := terms(e.Parts)
		if err != nil {
			return nil, err
		}
		table = append(table, &kernel.Term{Op: e.Op, Sort: e.Sort, Name: e.Name, Num: e.Num, Args: args, Variant: e.Variant, Index: e.Index})
	}
	var step func(l *line) (*kernel.Step, error)
	step = func(l *line) (*kernel.Step, error) {
		if l == nil {
			return nil, errDamaged
		}
		about, err := terms(l.About)
		if err != nil {
			return nil, err
		}
		s := &kernel.Step{Rule: l.Rule, Hyps: l.Hyps, Terms: about, Coefs: l.Coefs, Out: l.Out}
		for _, n := range l.Next {
			next, err := step(n)
			if err != nil {
				return nil, err
			}
			s.Next = append(s.Next, next)
		}
		return s, nil
	}
	return step(p.Proof)
}
