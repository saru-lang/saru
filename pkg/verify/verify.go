package verify

import (
	"bytes"
	"crypto/sha256"
	"encoding/gob"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strings"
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

// Verify proves every obligation. Proofs found earlier are read from cache, or
// from shared for claims of the standard library, which many packages have in
// common. The kernel checks each proof whatever its origin. When a first, quick
// attempt leaves claims of some functions open, wrong is asked whether one of
// those is known to be wrong; if it is, no more effort goes into them. If only names a function,
// just its claims are proved, and quick leaves out all but the first attempt.
// stdProved says that the claims of the standard library were proved before.
func Verify(prog *core.Program, cache, shared, only string, quick, stdProved bool, wrong func(open map[string]bool) bool) (*Report, error) {
	todo := Obligations(prog, stdProved)
	if only != "" {
		todo = slices.DeleteFunc(todo, func(o *Obligation) bool {
			name, _, _ := strings.Cut(o.Fn, "[")
			return name != only && !strings.HasSuffix(name, "."+only)
		})
	}
	for _, o := range todo {
		for _, f := range o.Sequent.Assumptions() {
			f.Settle()
		}
		o.Sequent.Goal.Settle()
		for _, d := range o.Env.Defs {
			if d.Body != nil {
				d.Body.Settle()
			}
			if d.Promise != nil {
				d.Promise.Settle()
			}
			for _, p := range d.Params {
				p.Settle()
			}
			for _, l := range d.Lemmas {
				l.Claim.Settle()
			}
		}
	}
	done := make([]outcome, len(todo))
	attempt := func(prove prove) (open int) {
		var next atomic.Int64
		var wg sync.WaitGroup
		for range max(1, runtime.NumCPU()/2) {
			wg.Go(func() {
				for i := next.Add(1) - 1; int(i) < len(todo); i = next.Add(1) - 1 {
					if done[i].proved || done[i].err != nil {
						continue
					}
					start, before := time.Now(), done[i].took
					at := cache
					if shared != "" && strings.HasPrefix(todo[i].Pos.File, "std/") {
						at = shared
					}
					done[i] = settle(todo[i], at, prove)
					done[i].took = before + time.Since(start)
				}
			})
		}
		wg.Wait()
		for _, d := range done {
			if !d.proved {
				open++
			}
		}
		return open
	}
	if attempt(prover.Quick) > 0 {
		open := map[string]bool{}
		for i, d := range done {
			if !d.proved {
				name, _, _ := strings.Cut(todo[i].Fn, "[")
				open[name] = true
			}
		}
		if !wrong(open) && !quick {
			attempt(prover.Prove)
		}
	}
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

type prove func(*kernel.Env, kernel.Sequent) *kernel.Step

func settle(o *Obligation, cache string, prove prove) outcome {
	file := filepath.Join(cache, fingerprint(o))
	if proof := load(file); proof != nil && kernel.Check(o.Env, o.Sequent, proof) == nil {
		return outcome{proved: true, reused: true}
	}
	proof := prove(o.Env, o.Sequent)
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
		Pos: o.Pos, Code: "unproved", Function: o.Fn, Goal: show(o.Env, o.Sequent.Goal),
		Message: "cannot prove that " + o.What,
	}
	for _, h := range o.Sequent.Hyps {
		d.Facts = append(d.Facts, show(o.Env, h))
	}
	return d
}

// fingerprint tells one claim from another by all that its proof can rest on.
func fingerprint(o *Obligation) string {
	h := sha256.New()
	names := map[string]bool{}
	var reach func(t *kernel.Term)
	seen := map[*kernel.Term]bool{}
	reach = func(t *kernel.Term) {
		if t == nil || seen[t] {
			return
		}
		seen[t] = true
		for _, a := range t.Args {
			reach(a)
		}
		d := o.Env.Defs[t.Name]
		if t.Op != kernel.OpApp || d == nil || names[t.Name] {
			return
		}
		names[t.Name] = true
		reach(d.Body)
		reach(d.Promise)
		for _, l := range d.Lemmas {
			reach(l.Claim)
		}
	}
	for _, f := range o.Sequent.Assumptions() {
		reach(f)
		fmt.Fprintln(h, f)
	}
	for _, n := range sortedNames(names) {
		d := o.Env.Defs[n]
		fmt.Fprintf(h, "%s %s %s %s %s\n", n, d.Params, d.Body, d.Out, d.Promise)
		for _, l := range d.Lemmas {
			fmt.Fprintf(h, "%s %s\n", l.Params, l.Claim)
		}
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
	// Another check may read the file while this one writes it.
	part, err := os.CreateTemp(filepath.Dir(file), "part")
	if err != nil {
		return err
	}
	_, err = part.Write(b.Bytes())
	if err := errors.Join(err, part.Close()); err != nil {
		return errors.Join(err, os.Remove(part.Name()))
	}
	return os.Rename(part.Name(), file)
}
