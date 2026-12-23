package verify

import (
	"bytes"
	"crypto/sha256"
	"encoding/gob"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"sync"
	"sync/atomic"
	"time"

	"github.com/saltbo/attest/pkg/core"
	"github.com/saltbo/attest/pkg/kernel"
	"github.com/saltbo/attest/pkg/prover"
)

func sortedNames(m map[string]bool) []string {
	var out []string
	for n := range m {
		out = append(out, n)
	}
	sort.Strings(out)
	return out
}

type Report struct {
	Proved   int
	Reused   int
	Failures []*core.Diagnostic
	Slowest  []Timing
}

type Timing struct {
	Pos  core.Pos      `json:"position"`
	What string        `json:"claim"`
	Took time.Duration `json:"nanoseconds"`
}

type outcome struct {
	proved, reused bool
	took           time.Duration
	err            error
}

// Verify proves every obligation. Proofs found earlier are read from cache,
// and the kernel checks each proof whatever its origin.
func Verify(prog *core.Program, cache string) (*Report, error) {
	todo := Obligations(prog)
	for _, o := range todo {
		for _, f := range o.Sequent.Assumptions() {
			f.Settle()
		}
		o.Sequent.Goal.Settle()
		for _, d := range o.Env.Defs {
			d.Body.Settle()
			if d.Promise != nil {
				d.Promise.Settle()
			}
			for _, p := range d.Params {
				p.Settle()
			}
		}
	}
	done := make([]outcome, len(todo))
	var next atomic.Int64
	var wg sync.WaitGroup
	for range max(1, runtime.NumCPU()/2) {
		wg.Go(func() {
			for i := next.Add(1) - 1; int(i) < len(todo); i = next.Add(1) - 1 {
				start := time.Now()
				done[i] = settle(todo[i], cache)
				done[i].took = time.Since(start)
			}
		})
	}
	wg.Wait()
	r := &Report{}
	for i, d := range done {
		if d.err != nil {
			return nil, d.err
		}
		r.Slowest = append(r.Slowest, Timing{todo[i].Pos, todo[i].What, d.took})
		if !d.proved {
			r.Failures = append(r.Failures, failure(todo[i]))
			continue
		}
		r.Proved++
		if d.reused {
			r.Reused++
		}
	}
	sort.Slice(r.Slowest, func(i, j int) bool { return r.Slowest[i].Took > r.Slowest[j].Took })
	r.Slowest = r.Slowest[:min(len(r.Slowest), 5)]
	return r, nil
}

func settle(o *Obligation, cache string) outcome {
	file := filepath.Join(cache, fingerprint(o))
	if proof := load(file); proof != nil && kernel.Check(o.Env, o.Sequent, proof) == nil {
		return outcome{proved: true, reused: true}
	}
	proof := prover.Prove(o.Env, o.Sequent)
	if proof == nil {
		return outcome{}
	}
	if err := kernel.Check(o.Env, o.Sequent, proof); err != nil {
		return outcome{err: fmt.Errorf("the kernel rejected a proof of %q at %s: %w", o.What, o.Pos, err)}
	}
	return outcome{proved: true, err: store(file, proof)}
}

func failure(o *Obligation) *core.Diagnostic {
	d := &core.Diagnostic{
		Pos: o.Pos, Code: "unproved", Function: o.Fn, Goal: o.Sequent.Goal.String(),
		Message: "cannot prove that " + o.What,
	}
	for _, h := range o.Sequent.Hyps {
		d.Facts = append(d.Facts, h.String())
	}
	return d
}

func fingerprint(o *Obligation) string {
	h := sha256.New()
	names := map[string]bool{}
	for n := range o.Env.Defs {
		names[n] = true
	}
	for _, n := range sortedNames(names) {
		d := o.Env.Defs[n]
		fmt.Fprintf(h, "%s %s %s %s %s\n", n, d.Params, d.Body, d.Out, d.Promise)
	}
	for _, f := range o.Sequent.Assumptions() {
		fmt.Fprintln(h, f)
	}
	return hex.EncodeToString(h.Sum(nil))
}

func load(file string) *kernel.Step {
	data, err := os.ReadFile(file)
	if err != nil {
		return nil
	}
	s := &kernel.Step{}
	if gob.NewDecoder(bytes.NewReader(data)).Decode(s) != nil {
		return nil
	}
	return s
}

func store(file string, s *kernel.Step) error {
	var b bytes.Buffer
	if err := gob.NewEncoder(&b).Encode(s); err != nil {
		return err
	}
	if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
		return err
	}
	return os.WriteFile(file, b.Bytes(), 0o644)
}
