// Package toolchain joins the parts into the operations a user or an agent asks for.
package toolchain

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"syscall"

	"github.com/saltbo/attest/pkg/arm64"
	"github.com/saltbo/attest/pkg/core"
	"github.com/saltbo/attest/pkg/elf"
	"github.com/saltbo/attest/pkg/frontend"
	"github.com/saltbo/attest/pkg/interp"
	"github.com/saltbo/attest/pkg/macho"
	"github.com/saltbo/attest/pkg/packages"
	"github.com/saltbo/attest/pkg/verify"
	"github.com/saltbo/attest/std"
)

const lockFile = "spec.lock"

type Result struct {
	OK       bool `json:"ok"`
	Approved bool `json:"spec_approved"`
	Proved   int  `json:"proved"`
	Reused   int  `json:"reused"`
	// Untried counts the claims that were given up early, because the code is
	// known to be wrong or enough others of the function had failed.
	Untried     int                `json:"untried"`
	Diagnostics []*core.Diagnostic `json:"diagnostics"`

	Slowest []verify.Timing `json:"slowest"`

	program *core.Program
}

// shared is where proofs of the standard library are kept for all packages of
// a person, or empty if there is no such place.
func shared() string {
	dir, err := os.UserCacheDir()
	if err != nil {
		return ""
	}
	return filepath.Join(dir, "attest", "proofs")
}

// specDigest covers what a person approves: the specs of the package, and those
// of other packages that they build on.
func specDigest(root *frontend.Package, prog *core.Program) string {
	files := maps.Clone(root.Files)
	for _, m := range prog.Meant {
		maps.Copy(files, moduleOf(root, m))
	}
	var names []string
	for n := range files {
		if strings.HasSuffix(n, ".spec") {
			names = append(names, n)
		}
	}
	sort.Strings(names)
	h := sha256.New()
	for _, n := range names {
		// A new version with the old specs needs no new approval.
		fmt.Fprintf(h, "%q %q\n", versioned.ReplaceAllString(n, "$1"), files[n])
	}
	return hex.EncodeToString(h.Sum(nil))
}

var versioned = regexp.MustCompile(`^([^@]+@(0\.\d+|[1-9]\d*))[.\d]*`)

// moduleOf gives the files of a module by its path in the whole program.
func moduleOf(root *frontend.Package, path string) map[string]string {
	seen := map[*frontend.Package]bool{}
	var find func(p *frontend.Package) map[string]string
	find = func(p *frontend.Package) map[string]string {
		seen[p] = true
		if in, ok := strings.CutPrefix(path+"/", p.Name+"/"); ok && p.Name != "" {
			return p.Module(strings.TrimSuffix(in, "/"))
		}
		for _, q := range p.Needs {
			if !seen[q] {
				if out := find(q); out != nil {
					return out
				}
			}
		}
		return nil
	}
	return find(root)
}

// Check proves the package in dir. When a proof fails it also looks for an
// input that shows the code is wrong.
func Check(dir string) (*Result, error) { return CheckWith(dir, Options{}) }

// Options narrow a check down or make it stricter.
type Options struct {
	// Only names a function whose claims alone are proved. The result is good
	// for finding mistakes and never for building a program.
	Only string
	// Quick gives up early on claims that are hard to prove.
	Quick bool
	// First stops at the first claim that stays unproved.
	First bool
	// Approved is a file with the approval that the specs must have, in place
	// of the one in the package. Whoever writes the code need not be able to
	// change it.
	Approved string
}

// library gives a module of the standard library as a package of its own.
func library(name string) (*frontend.Package, error) {
	p := &frontend.Package{Files: map[string]string{}, Std: true, Path: strings.ReplaceAll(name, ".", "/")}
	for n, s := range std.Module(p.Path) {
		p.Files[filepath.Base(n)] = s
	}
	if len(p.Files) == 0 {
		return nil, fmt.Errorf("there is no module named %s", name)
	}
	return p, nil
}

func CheckWith(dir string, o Options) (*Result, error) {
	fn := o.Only
	root, err := packages.Load(dir)
	proofs, own := filepath.Join(dir, ".attest", "proofs"), strings.HasPrefix(dir, "std.")
	if own {
		root, err = library(dir)
		proofs = shared()
	}
	if err != nil {
		return nil, err
	}
	r := &Result{Diagnostics: []*core.Diagnostic{}}
	prog, d := frontend.Load(root, std.Module)
	if d != nil {
		r.Diagnostics = append(r.Diagnostics, d)
		return r, nil
	}
	r.program = prog
	if fn != "" && !slices.ContainsFunc(prog.Fns, func(f *core.Fn) bool { return verify.Named(f.Name, fn) }) &&
		!slices.ContainsFunc(prog.Defs, func(d *core.Def) bool { return verify.Named(d.Name, fn) }) {
		return nil, fmt.Errorf("there is no function named %s", fn)
	}
	file := filepath.Join(dir, lockFile)
	if o.Approved != "" {
		file = o.Approved
	}
	lock, err := os.ReadFile(file)
	if err != nil && (o.Approved != "" || !os.IsNotExist(err)) {
		return nil, err
	}
	r.Approved = strings.TrimSpace(string(lock)) == specDigest(root, prog)
	if own && o.Approved == "" {
		// What comes with the toolchain is approved with it.
		r.Approved = true
	}
	if err == nil && !r.Approved {
		r.Diagnostics = append(r.Diagnostics, &core.Diagnostic{
			Pos: core.Pos{File: filepath.Base(file), Line: 1, Col: 1}, Code: "unapproved-spec",
			Message: "a spec changed after it was approved",
		})
	}
	shown, sure := map[string]string{}, false
	report, err := verify.Verify(prog, verify.Options{Cache: proofs, Shared: shared(), Only: fn, Quick: o.Quick, First: o.First, StdProved: std.Embedded(), Wrong: func(open map[string]bool) bool {
		var wg sync.WaitGroup
		var mu sync.Mutex
		room := make(chan bool, max(1, runtime.NumCPU()/2))
		for _, f := range prog.Fns {
			if open[f.Name] {
				wg.Go(func() {
					room <- true
					defer func() { <-room }()
					if bad, _ := interp.Counterexample(prog, f); bad != "" {
						mu.Lock()
						shown[f.Name] = bad
						sure = sure || !strings.HasSuffix(bad, interp.Endless)
						mu.Unlock()
					}
				})
			}
		}
		wg.Wait()
		return sure
	}})
	if err != nil {
		return nil, err
	}
	r.Proved, r.Reused, r.Slowest = report.Proved, report.Reused, report.Slowest
	failed, untried := blame(report.Failures, shown, sure)
	r.Diagnostics = append(r.Diagnostics, failed...)
	r.Untried = untried + report.Untried
	if fn == "" {
		r.Diagnostics = append(r.Diagnostics, open(prog)...)
	}
	r.OK = len(r.Diagnostics) == 0
	return r, nil
}

// blame gives each failure the input that shows it, by function. When there is
// one for sure, claims without any are left out: nobody has tried hard to
// prove them.
func blame(failures []*core.Diagnostic, shown map[string]string, sure bool) (failed []*core.Diagnostic, untried int) {
	if len(shown) == 0 || len(failures) == 0 {
		return failures, 0
	}
	if !sure {
		for _, d := range failures {
			d.Counterexample = shown[d.Function]
		}
		return failures, 0
	}
	for _, d := range failures {
		if d.Counterexample = shown[d.Function]; d.Counterexample != "" {
			failed = append(failed, d)
		}
	}
	if failed == nil {
		// The function that fails keeps its own claims, so one it calls does not.
		names := slices.Sorted(maps.Keys(shown))
		failures[0].Counterexample = shown[names[0]]
		failed = failures[:1]
	}
	return failed, len(failures) - len(failed)
}

// open lists what the specs promise and no code or proof delivers.
func open(prog *core.Program) []*core.Diagnostic {
	met := map[*core.Spec]bool{}
	for _, f := range prog.Fns {
		met[f.Implements] = true
	}
	var out []*core.Diagnostic
	for _, s := range prog.Specs {
		if !met[s] && !s.Instance {
			d := &core.Diagnostic{Pos: s.Pos, Code: "unimplemented-spec", Message: "nothing implements " + s.Name}
			if s.Law {
				d.Counterexample, _ = interp.Counterexample(prog, interp.Law(s))
			}
			out = append(out, d)
		}
	}
	for _, s := range prog.Services {
		if s.Run == nil {
			out = append(out, &core.Diagnostic{Pos: s.Pos, Code: "unimplemented-spec", Message: "no type implements the " + s.Word + " " + s.Name})
		}
	}
	return out
}

func Approve(dir string) error {
	root, err := packages.Load(dir)
	if err != nil {
		return err
	}
	prog, d := frontend.Load(root, std.Module)
	if d != nil {
		return d
	}
	return os.WriteFile(filepath.Join(dir, lockFile), []byte(specDigest(root, prog)+"\n"), 0o644)
}

// The systems that programs are built for.
const (
	MacOS = "macos-arm64"
	Linux = "linux-arm64"
)

// Host is the system that a program is built for unless another is named.
func Host() string {
	if runtime.GOOS == "linux" {
		return Linux
	}
	return MacOS
}

func executable(prog *core.Program, f *core.Fn, checkMemory bool, target string) ([]byte, error) {
	if target != MacOS && target != Linux {
		return nil, fmt.Errorf("there is no target %s: name %s or %s", target, MacOS, Linux)
	}
	code, _, err := image(prog, f, arm64.Options{CheckMemory: checkMemory, Linux: target == Linux})
	return code, err
}

func image(prog *core.Program, f *core.Fn, o arm64.Options) ([]byte, []arm64.Mark, error) {
	m, err := arm64.Program(prog, f, o)
	if err != nil {
		return nil, nil, err
	}
	if o.Linux {
		return elf.Executable(m.Code), m.Marks, nil
	}
	return macho.Executable(m.Code, m.Needs), m.Marks, nil
}

// proved gives a function of a package, or the one that runs a service, and nil
// unless every obligation of the package is proved.
func proved(dir, fn string) (*Result, *core.Fn, error) {
	r, err := Check(dir)
	if err != nil || !r.OK {
		return r, nil, err
	}
	f := r.program.Fn(fn)
	for _, s := range r.program.Services {
		if s.Name == fn {
			f = s.Run
		}
	}
	if f == nil || f.Proof {
		return nil, nil, fmt.Errorf("there is no fn named %s", fn)
	}
	return r, f, nil
}

// Build writes an executable that runs fn on the target. It writes nothing
// unless every obligation of the package is proved.
func Build(dir, fn, out string, checkMemory bool, target string) (*Result, error) {
	r, f, err := proved(dir, fn)
	if f == nil {
		return r, err
	}
	code, err := executable(r.program, f, checkMemory, target)
	if err != nil {
		return nil, err
	}
	return r, install(out, code)
}

// Run builds fn and becomes that program, so it returns only if it cannot.
func Run(dir, fn string, checkMemory bool, args []string) (*Result, error) {
	bin := filepath.Join(dir, ".attest", "bin")
	if err := os.MkdirAll(bin, 0o755); err != nil {
		return nil, err
	}
	exe := filepath.Join(bin, fn)
	r, err := Build(dir, fn, exe, checkMemory, Host())
	if err != nil || !r.OK {
		return r, err
	}
	return r, syscall.Exec(exe, append([]string{fn}, args...), os.Environ())
}

func install(path string, code []byte) error {
	tmp := path + ".tmp"
	if err := os.WriteFile(tmp, code, 0o755); err != nil {
		return err
	}
	return os.Rename(tmp, path)
}
