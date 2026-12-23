package verify

import (
	"bytes"
	"crypto/sha256"
	"encoding/gob"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"sort"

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
}

// Verify proves every obligation. Proofs found earlier are read from cache,
// and the kernel checks each proof whatever its origin.
func Verify(prog *core.Program, cache string) (*Report, error) {
	r := &Report{}
	for _, o := range Obligations(prog) {
		file := filepath.Join(cache, fingerprint(o))
		proof := load(file)
		if proof != nil && kernel.Check(o.Env, o.Sequent, proof) == nil {
			r.Proved++
			r.Reused++
			continue
		}
		proof = prover.Prove(o.Env, o.Sequent)
		if proof == nil {
			r.Failures = append(r.Failures, failure(o))
			continue
		}
		if err := kernel.Check(o.Env, o.Sequent, proof); err != nil {
			return nil, fmt.Errorf("the kernel rejected a proof of %q at %s: %w", o.What, o.Pos, err)
		}
		r.Proved++
		if err := store(file, proof); err != nil {
			return nil, err
		}
	}
	return r, nil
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
		fmt.Fprintf(h, "%s %s %s\n", n, o.Env.Defs[n].Params, o.Env.Defs[n].Body)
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
