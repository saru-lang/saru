// Package toolchain joins the parts into the operations a user or an agent asks for.
package toolchain

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"

	"github.com/saltbo/attest/pkg/arm64"
	"github.com/saltbo/attest/pkg/core"
	"github.com/saltbo/attest/pkg/frontend"
	"github.com/saltbo/attest/pkg/interp"
	"github.com/saltbo/attest/pkg/macho"
	"github.com/saltbo/attest/pkg/verify"
	"github.com/saltbo/attest/std"
)

const lockFile = "spec.lock"

type Result struct {
	OK          bool               `json:"ok"`
	Approved    bool               `json:"spec_approved"`
	Proved      int                `json:"proved"`
	Reused      int                `json:"reused"`
	Diagnostics []*core.Diagnostic `json:"diagnostics"`

	Slowest []verify.Timing `json:"slowest"`

	program *core.Program
}

func specDigest(files map[string]string) string {
	var names []string
	for n := range files {
		if strings.HasSuffix(n, ".spec") {
			names = append(names, n)
		}
	}
	sort.Strings(names)
	h := sha256.New()
	for _, n := range names {
		fmt.Fprintf(h, "%q %q\n", n, files[n])
	}
	return hex.EncodeToString(h.Sum(nil))
}

func read(dir string) (map[string]string, error) {
	files := map[string]string{}
	for _, ext := range []string{"*.spec", "*.impl"} {
		names, err := filepath.Glob(filepath.Join(dir, ext))
		if err != nil {
			return nil, err
		}
		for _, n := range names {
			b, err := os.ReadFile(n)
			if err != nil {
				return nil, err
			}
			files[filepath.Base(n)] = string(b)
		}
	}
	if len(files) == 0 {
		return nil, fmt.Errorf("%s holds no .spec or .impl file", dir)
	}
	return files, nil
}

// Check proves the package in dir. When a proof fails it also looks for an
// input that shows the code is wrong.
func Check(dir string) (*Result, error) {
	files, err := read(dir)
	if err != nil {
		return nil, err
	}
	r := &Result{Diagnostics: []*core.Diagnostic{}}
	prog, d := frontend.Load(files, std.Module)
	if d != nil {
		r.Diagnostics = append(r.Diagnostics, d)
		return r, nil
	}
	r.program = prog
	lock, err := os.ReadFile(filepath.Join(dir, lockFile))
	if err != nil && !os.IsNotExist(err) {
		return nil, err
	}
	r.Approved = strings.TrimSpace(string(lock)) == specDigest(files)
	if err == nil && !r.Approved {
		r.Diagnostics = append(r.Diagnostics, &core.Diagnostic{
			Pos: core.Pos{File: lockFile, Line: 1, Col: 1}, Code: "unapproved-spec",
			Message: "a spec changed after it was approved",
		})
	}
	shown := map[string]string{}
	report, err := verify.Verify(prog, filepath.Join(dir, ".attest", "proofs"), func() bool {
		for _, f := range prog.Fns {
			if bad, _ := interp.Counterexample(prog, f); bad != "" {
				shown[f.Name] = bad
			}
		}
		return len(shown) > 0
	})
	if err != nil {
		return nil, err
	}
	r.Proved, r.Reused, r.Slowest = report.Proved, report.Reused, report.Slowest
	r.Diagnostics = append(r.Diagnostics, report.Failures...)
	for _, d := range report.Failures {
		d.Counterexample = shown[d.Function]
	}
	// A function can be wrong because of one it calls whose own claims all hold
	// for it alone, so what is known to fail is told even when unasked.
	if len(report.Failures) > 0 && !slices.ContainsFunc(report.Failures, func(d *core.Diagnostic) bool { return d.Counterexample != "" }) {
		for _, f := range prog.Fns {
			if shown[f.Name] != "" {
				report.Failures[0].Counterexample = shown[f.Name]
				break
			}
		}
	}
	r.Diagnostics = append(r.Diagnostics, open(prog)...)
	r.OK = len(r.Diagnostics) == 0
	return r, nil
}

// open lists what the specs promise and no code or proof delivers.
func open(prog *core.Program) []*core.Diagnostic {
	met := map[*core.Spec]bool{}
	for _, f := range prog.Fns {
		met[f.Implements] = true
	}
	var out []*core.Diagnostic
	for _, s := range prog.Specs {
		if !met[s] {
			out = append(out, &core.Diagnostic{Pos: s.Pos, Code: "unimplemented-spec", Message: "nothing implements " + s.Name})
		}
	}
	return out
}

func Approve(dir string) error {
	files, err := read(dir)
	if err != nil {
		return err
	}
	if _, d := frontend.Load(files, std.Module); d != nil {
		return d
	}
	return os.WriteFile(filepath.Join(dir, lockFile), []byte(specDigest(files)+"\n"), 0o644)
}

// Build writes an executable that runs fn. It writes nothing unless every
// obligation of the package is proved.
func Build(dir, fn, out string, checkMemory bool) (*Result, error) {
	r, err := Check(dir)
	if err != nil || !r.OK {
		return r, err
	}
	f := r.program.Fn(fn)
	if f == nil || f.Proof {
		return nil, fmt.Errorf("there is no fn named %s", fn)
	}
	code, err := arm64.Program(r.program, f, checkMemory)
	if err != nil {
		return nil, err
	}
	tmp := out + ".tmp"
	if err := os.WriteFile(tmp, macho.Executable(code), 0o755); err != nil {
		return nil, err
	}
	return r, os.Rename(tmp, out)
}
