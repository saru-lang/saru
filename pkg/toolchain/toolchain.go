// Package toolchain joins the parts into the operations a user or an agent asks for.
package toolchain

import (
	"crypto/sha256"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"github.com/saru-lang/saru/pkg/advice"
	"github.com/saru-lang/saru/pkg/arm64"
	"github.com/saru-lang/saru/pkg/cache"
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/elf"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/macho"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/packages"
	"github.com/saru-lang/saru/pkg/style"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/pkg/x86"
	"github.com/saru-lang/saru/std"
)

type Result struct {
	OK     bool `json:"ok"`
	Proved int  `json:"proved"`
	Reused int  `json:"reused"`
	// Untried counts the claims that were given up, because enough others of the
	// function had failed.
	Untried     int                `json:"untried"`
	Diagnostics []*core.Diagnostic `json:"diagnostics"`
	// Enough says that the package passes with the edits that the diagnostics propose.
	Enough bool `json:"enough,omitempty"`

	// Searched has the claims whose proof was only found by searching. The others are steps
	// written out in full, or follow as these do.
	Searched []verify.Claim `json:"searched,omitempty"`
	// GaveUp is how many claims were too much for the rules for written steps.
	GaveUp int `json:"-"`
	// Steps is what the search for the proofs took, also for those that were kept,
	// and Costliest has the functions that took the most of it.
	Steps     int           `json:"steps"`
	Costliest []verify.Cost `json:"costliest"`
	// Loops has what was found of the loops whose invariants are not enough for all claims.
	Loops []verify.Kept `json:"loops,omitempty"`
	// Over has the functions that needed what the list of the library allows them.
	Over map[string]int `json:"-"`
	// Recalled has the functions of which some proof was kept, so Over may lack them.
	Recalled map[string]bool `json:"-"`
	Took     Took            `json:"took"`

	// Trusted has what the function that was asked for alone rests on and what this check
	// has not proved.
	Trusted []string `json:"trusted,omitempty"`

	// Reminder says that the files have not the layout or the order that Format
	// gives them, which is no mistake.
	Reminder string `json:"reminder,omitempty"`
	// Waits names the promised functions of the package that may wait for ever
	// in a loop of its own, so that what they promise may never come.
	Waits []Wait `json:"waits,omitempty"`

	// Unsaid names the promised functions of which spec.sa leaves something
	// open, so that no proof covers it.
	Unsaid []Unsaid `json:"unsaid,omitempty"`

	// ToWrite has all that spec.sa asks for and that is not there yet, if anything is not, in the
	// order of the spec, and Begins the lines that each begins with, as one text. The diagnostics
	// have only what stands in the way of this check.
	ToWrite []ToWrite `json:"toWrite,omitempty"`
	Begins  string    `json:"begins,omitempty"`

	// Unmade names the functions of spec.sa that cannot run as they are and have no
	// impl, and that neither code nor anything for others uses, which is why no check asks for one.
	Unmade []string `json:"unmade,omitempty"`

	// NotCode has the helpers that cannot be code and that no proof uses.
	NotCode []NotCode `json:"notCode,omitempty"`

	// Outside has the places where a function of spec.sa that nothing uses yet reads
	// outside of a list, so that no impl could be shown to do the same.
	Outside []interp.Outside `json:"outside,omitempty"`

	// Style has what makes the package harder to read or slower than it has to be.
	Style []style.Hint `json:"style,omitempty"`

	// Idle has what saru.toml names and nothing needs.
	Idle []string `json:"idle,omitempty"`

	// Apart has the directories below that of the package which hold a program or a package of
	// their own, so that this check says nothing of them.
	Apart []string `json:"apart,omitempty"`

	// Written names the packages with something wrong in them that were written
	// for another version of Saru, which may be the reason.
	Written []Written `json:"written,omitempty"`

	program *core.Program
	spent   []verify.Cost // by function
	// loaded is how many functions were loaded with the package and declared how much
	// there is in all modules, both with the library.
	loaded, declared int
}

// Took says where the time of a check went.
type Took struct {
	// Loading is reading the package with all that it uses, Proving the search for
	// proofs, and Trying the search for inputs that show what is wrong.
	Loading time.Duration `json:"loading"`
	Proving time.Duration `json:"proving"`
	Trying  time.Duration `json:"trying"`
}

// Written says for which version of Saru a package was written.
type Written struct {
	Package string `json:"package"` // "" for the one at hand
	Saru    string `json:"saru"`
}

// Wait is a function and a loop on its way that nothing shows to end.
type Wait struct {
	Function string   `json:"function"`
	Loop     core.Pos `json:"loop"`
}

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
	// First stops at the first function with a claim that stays unproved.
	First bool
	// Found is told of what is wrong as soon as it is known, and Begun how many
	// functions are done, of how many, and which one is next.
	Found func(d *core.Diagnostic)
	Begun func(done, all int, fn string)
	// Entry names a function that is to run, though no other code may call it.
	// Then all that the program uses is proved. A check takes the word of the
	// other modules of the standard library, which have checks of their own.
	Entry string
	// Strict gives the hints about style also where something is wrong or not proved.
	Strict bool
	// again says that this is about lines that may help, so nobody asks for inputs.
	again bool
	among func(core.Pos) bool
	// part says that nothing is loaded but what among names and what that needs.
	part bool
	// long says that no check has found the proofs that take the longer ways.
	long bool
	// tries has the proofs that count for the tries.
	tries *verify.Tries
	// allowed is how many steps some functions may take, for tests. Else only the library
	// has such functions.
	allowed map[string]int
	// credulous lets the search take all guesses about loops for true, for a test.
	credulous bool
	// home is the directory that is checked.
	home string
}

// begin says how what a promise asks for begins, if that is what is missing.
func begin(root *frontend.Package, d *core.Diagnostic) {
	if d.Code == "unimplemented-spec" {
		d.Write = advice.Stub(root.Files, d.Pos)
	}
}

// What a try takes, in steps of a proof, which take about as long: to read each declaration
// in all modules, to load each function that is needed, and to state what is to prove of all or
// of a few.
const (
	toRead     = 4
	toLoad     = 45
	toState    = 50
	toStateFew = 8
	fewest     = 250 // functions that are loaded for a few
)

// propose finds lines that make the package pass.
func (r *Result) propose(root *frontend.Package, tries *verify.Tries) {
	unread := r.program == nil
	all := r.declared*toRead + r.loaded*(toLoad+toState)
	try := func(files map[string]string, among func(core.Pos) bool, whole, lenient bool) advice.Answer {
		now := *root
		now.Files, now.Lenient = files, lenient
		o := Options{again: true, among: among, long: unread}
		if !whole {
			o.part, o.tries = true, tries
		}
		r, err := prove(&now, false, o)
		if err != nil {
			return advice.Answer{Wrong: []*core.Diagnostic{{Message: err.Error()}}, Steps: all}
		}
		out := advice.Answer{Wrong: r.Diagnostics, Read: r.program != nil, Steps: r.declared*toRead + r.loaded*(toLoad+toState)}
		switch {
		case !out.Read: // it was loaded once more for all mistakes
			out.Steps = 2 * (r.declared*toRead + r.loaded*toLoad)
		case among != nil:
			out.Steps = r.declared*toRead + r.loaded*(toLoad+toStateFew)
		}
		for _, c := range r.spent {
			out.Spent = append(out.Spent, advice.Spent{File: c.Pos.File, Line: c.Pos.Line, Steps: c.Steps})
		}
		return out
	}
	r.Enough = advice.Propose(root.Files, r.Diagnostics, advice.Checker{
		Source: func(file string) string { return sourceOf(root, file) },
		Try:    try, Few: r.declared*toRead + fewest*(toLoad+toStateFew),
		Whole: r.declared*toRead + r.loaded*(toLoad+toStateFew), All: all,
	})
}

// modulePath gives the path of a module that is named as in a use line.
func modulePath(name string) (string, error) {
	if strings.Contains(name, ".") {
		return "", fmt.Errorf("the module %s is written %s, as in a use line", name, strings.ReplaceAll(name, ".", "::"))
	}
	return strings.ReplaceAll(name, "::", "/"), nil
}

// packageIn reads the package in dir. A name such as std::uuid stands for a module of
// the standard library, and own says that it is one.
func packageIn(dir string) (root *frontend.Package, own bool, err error) {
	if strings.HasPrefix(dir, "std::") {
		root, err = library(dir)
		return root, true, err
	}
	if root, err = packages.Load(dir); err != nil && strings.HasPrefix(dir, "std.") {
		if _, none := os.Stat(dir); none != nil {
			_, err = modulePath(dir)
		}
	}
	return root, false, err
}

// library gives a module of the standard library as a package of its own.
func library(name string) (*frontend.Package, error) {
	at, err := modulePath(name)
	if err != nil {
		return nil, err
	}
	p := &frontend.Package{Files: map[string]string{}, Std: true, Path: at}
	for n, s := range std.Module(p.Path) {
		p.Files[filepath.Base(n)] = s
	}
	if len(p.Files) == 0 {
		return nil, fmt.Errorf("there is no module named %s", name)
	}
	return p, nil
}

func CheckWith(dir string, o Options) (*Result, error) {
	start := time.Now()
	root, own, err := packageIn(dir)
	if err != nil {
		return nil, err
	}
	if o.home, err = filepath.Abs(dir); err != nil {
		return nil, err
	}
	read := time.Since(start)
	inTests := make(chan []*core.Diagnostic, 1)
	if !own && o.Only == "" && o.Entry == "" {
		go func() { inTests <- mistakesInTests(dir) }()
	} else {
		inTests <- nil
	}
	r, err := checkPackage(root, own, o)
	wrong := <-inTests
	if err != nil {
		return nil, err
	}
	r.Took.Loading += read
	r.Diagnostics, r.OK = append(r.Diagnostics, wrong...), r.OK && len(wrong) == 0
	for _, d := range wrong {
		if o.Found != nil {
			o.Found(d)
		}
	}
	return r, nil
}

// mistakesInTests gives what keeps the tests of the package in dir from being read. It proves
// nothing of them, which saru test does, and so takes next to nothing.
func mistakesInTests(dir string) []*core.Diagnostic {
	root, err := packages.Tests(dir)
	if err != nil {
		return nil // there are none, or saru test says why it cannot read them
	}
	root.Shown = std.Embedded()
	root.Lenient = true
	_, d := frontend.Part(root, std.Module, nil)
	if d == nil {
		return nil
	}
	r := &Result{}
	r.Diagnostics = frontend.Mistakes(root, std.Module, d, nil).All
	r.below(frontend.TestsDir)
	return r.Diagnostics
}

// checkPackage checks what was loaded. own says that it is a module that saru carries.
func checkPackage(root *frontend.Package, own bool, o Options) (*Result, error) {
	o.tries = verify.NewTries()
	r, err := prove(root, own, o)
	if err == nil && !r.OK && !own && o.Entry == "" && o.Only == "" {
		start := time.Now()
		r.propose(root, o.tries)
		r.Took.Trying += time.Since(start)
	}
	if err == nil {
		r.Written = writtenFor(root, r.Diagnostics, packages.Version())
		if o.Strict && !r.OK {
			r.Style = hints(root, r.program, own)
		}
	}
	return r, err
}

// writtenFor finds the packages with something wrong in them that were not written
// for the version now, which is "" if this saru is not a released one.
func writtenFor(root *frontend.Package, wrong []*core.Diagnostic, now string) (out []Written) {
	for _, d := range wrong {
		if p := owner(root, d.Pos.File); p != nil && p.Saru != "" && p.Saru != now {
			if w := (Written{p.Name, p.Saru}); !slices.Contains(out, w) {
				out = append(out, w)
			}
		}
	}
	return out
}

// sourceOf gives the text of a file of a package, or of one that it needs or of the standard
// library, or "".
func sourceOf(root *frontend.Package, file string) string {
	if p := owner(root, file); p != nil {
		return p.Files[strings.TrimPrefix(file, p.Name+"/")]
	}
	return std.Module(path.Dir(file))[file]
}

// owner gives the package that a file belongs to, or nil if it is one of the
// standard library.
func owner(root *frontend.Package, file string) *frontend.Package {
	if !core.Foreign(file) {
		return root
	}
	seen, best := map[*frontend.Package]bool{}, (*frontend.Package)(nil)
	var find func(p *frontend.Package)
	find = func(p *frontend.Package) {
		seen[p] = true
		if p.Name != "" && strings.HasPrefix(file, p.Name+"/") && (best == nil || len(best.Name) < len(p.Name)) {
			best = p
		}
		for _, q := range p.Needs {
			if !seen[q] {
				find(q)
			}
		}
	}
	find(root)
	return best
}

func prove(root *frontend.Package, own bool, o Options) (*Result, error) {
	fn := o.Only
	root.Entry, root.Whole = o.Entry, o.Entry == "" && !own && !root.Tests
	stdShown := std.Embedded() || o.Entry == ""
	root.Shown = stdShown && !root.Std
	r := &Result{Diagnostics: []*core.Diagnostic{}}
	if root.Whole && fn == "" && !o.again {
		r.Apart = root.Apart()
	}
	start := time.Now()
	var part func(core.Pos) bool
	if o.part {
		part = o.among
	}
	root.Lenient = true
	prog, d := frontend.Part(root, std.Module, part)
	r.declared = root.Declared
	unread := root.Unread // which another look at the package begins anew
	wrong := d != nil
	needs := func() error {
		if own || o.again || fn != "" || o.First || o.Entry != "" || o.among != nil {
			return nil
		}
		var comes []*core.Diagnostic
		var err error
		r.ToWrite, r.Begins, comes, err = stillNeeds(root, r.Diagnostics)
		r.Diagnostics = slices.DeleteFunc(r.Diagnostics, func(d *core.Diagnostic) bool { return slices.Contains(comes, d) })
		r.Diagnostics = eachProof(r.Diagnostics, r.ToWrite)
		return err
	}
	if wrong {
		// There is no program, only what is wrong. What has no part in that is proved all the
		// same, so that one look at the package shows as much as there is to see.
		broken := frontend.Mistakes(root, std.Module, d, part)
		r.Diagnostics, r.loaded = broken.All, broken.Read
		if err := needs(); err != nil {
			return nil, err
		}
		r.Took.Loading = time.Since(start)
		for _, d := range r.Diagnostics {
			begin(root, d)
			if o.Found != nil {
				o.Found(d)
			}
		}
		if o.again || o.Entry != "" || o.First {
			return r, nil
		}
		if prog = broken.Others(r.Diagnostics); prog == nil {
			return r, nil
		}
	} else {
		r.program, r.loaded = prog, len(prog.Fns)
	}
	r.Took.Loading = time.Since(start)
	if fn != "" && !wrong && !slices.ContainsFunc(prog.Fns, func(f *core.Fn) bool { return verify.Named(f.Name, fn) }) &&
		!slices.ContainsFunc(prog.Defs, func(d *core.Def) bool { return verify.Named(d.Name, fn) }) {
		return nil, fmt.Errorf("there is no function named %s", fn)
	}
	kept, err := cache.Dir()
	if err != nil {
		return nil, err
	}
	allowed := o.allowed
	if allowed == nil {
		if allowed, err = allowances(prog, root, own); err != nil {
			return nil, err
		}
	}
	if err := cache.Trim(kept, time.Now()); err != nil {
		return nil, err
	}
	start = time.Now()
	var trying atomic.Int64
	tell := func(ds ...*core.Diagnostic) {
		for _, d := range ds {
			if o.Found != nil {
				o.Found(d)
			}
		}
	}
	lacks := lacking{root: root, prog: prog, by: map[string]*interp.Lack{}}
	unused := make(chan left, 1)
	if whole := fn == "" && !wrong && !own && !o.again && o.Entry == "" && o.among == nil; whole {
		go func() { unused <- leftOf(root, prog) }()
	} else {
		unused <- left{}
	}
	report, err := verify.Verify(prog, verify.Options{
		Proofs: cache.Proofs(kept), Home: o.home, Std: own, Only: fn, First: o.First, Quick: o.again && !o.long, Among: o.among, Tries: o.tries, Apart: o.part, Allowed: allowed, StdProved: stdShown, Begun: o.Begun, Credulous: o.credulous,
		Wrong: func(name string) string {
			defer func(start time.Time) { trying.Add(int64(time.Since(start))) }(time.Now())
			f := prog.Fn(name)
			if d := prog.Def(name); f == nil && d != nil && d.Body != nil && len(d.Checks) > 0 {
				f = interp.Shown(d) // which needs nothing that is wrong elsewhere
			} else if wrong {
				return ""
			}
			if f == nil || o.again || root.Tests {
				return ""
			}
			bad, _ := interp.CounterexampleBeside(prog, f, lacks.of(f))
			return bad
		},
		Weak: func(name string) (string, core.Pos) {
			defer func(start time.Time) { trying.Add(int64(time.Since(start))) }(time.Now())
			f := prog.Fn(name)
			if f == nil || o.again || root.Tests || wrong || lacks.of(f) != nil {
				return "", core.Pos{}
			}
			return tooWeak(root, prog, f)
		},
		Found: func(failures []*core.Diagnostic) {
			explain(prog, failures)
			lawBeside(root, failures)
			if !o.again {
				if root.Tests || wrong || !lacks.say(failures) {
					outsideNote(prog, failures)
				}
			}
			tell(failures...)
		},
	})
	if err != nil {
		return nil, err
	}
	r.Took.Trying = time.Duration(trying.Load())
	r.Took.Proving = max(0, time.Since(start)-r.Took.Trying)
	r.Proved, r.Reused, r.Untried = report.Proved, report.Reused, report.Untried
	r.Steps, r.Costliest, r.Over, r.spent, r.Recalled = report.Steps, report.Costliest, report.Over, report.Took, report.Recalled
	r.Trusted, r.Loops = report.Trusted, report.Loops
	r.Searched, r.GaveUp = report.Searched, report.GaveUp
	tell(report.Empty...)
	r.Diagnostics = append(append(r.Diagnostics, report.Failures...), report.Empty...)
	if fn == "" && !wrong {
		for _, d := range open(root, prog) {
			begin(root, d)
			if !own || o.Entry != "" || !core.Foreign(d.Pos.File) {
				r.Diagnostics = append(r.Diagnostics, d)
				tell(d)
			}
		}
		if err := needs(); err != nil {
			return nil, err
		}
	}
	if !wrong && (fn == "" || len(r.Diagnostics) == 0) {
		more := append(unread, unfixed(prog, own)...)
		r.Diagnostics = append(r.Diagnostics, more...)
		tell(more...)
	}
	if !wrong && fn == "" { // what a promise leaves open is no matter of the proofs
		r.Unsaid = unsaid(prog)
	}
	if r.OK = len(r.Diagnostics) == 0; r.OK && fn == "" {
		r.Reminder = remind(root.Files)
		r.Waits = unending(prog)
		if o.Entry == "" { // whoever runs or builds a program wants that and no advice
			r.Style = hints(root, prog, own)
		}
		r.Idle = root.Idle
		still := <-unused
		r.Unmade, r.Outside, r.NotCode = still.unmade, still.outside, still.notCode
	}
	return r, nil
}

// hints says what makes a package harder to read or slower than it has to be. prog is nil if it
// has mistakes, and then nobody can say what is slow.
func hints(root *frontend.Package, prog *core.Program, own bool) []style.Hint {
	out := style.Module(root.Files)
	if prog != nil {
		out = append(out, style.Slow(prog, func(file string) bool {
			return !core.Foreign(file) || own && path.Dir(file) == root.Path
		})...)
	}
	return out
}

// inPrograms is how many steps a function of the library may take where a program proves it.
// What else is known there makes a search longer than where its module is proved alone, and
// provestd is what holds the library to its limits.
const inPrograms = 40 * verify.FunctionLimit

// allowances gives how many steps the functions of the library may take that need more than
// any other may, by their names in this program. Nobody else has such functions, whatever a
// package calls its modules.
func allowances(prog *core.Program, root *frontend.Package, own bool) (map[string]int, error) {
	out := map[string]int{}
	if own {
		list, err := std.Allowances()
		for _, a := range list {
			if a.Module == strings.ReplaceAll(root.Path, "/", "::") {
				out[a.Fn] = a.Most
			}
		}
		return out, err
	}
	if std.Embedded() {
		return nil, nil // the library was proved before
	}
	fns := slices.Clone(prog.Fns)
	for _, d := range prog.Defs {
		for _, l := range d.Lemmas {
			fns = append(fns, l.Fn)
		}
	}
	for _, f := range fns {
		if strings.HasPrefix(f.Pos.File, "std/") {
			out[f.Name] = inPrograms
		}
	}
	return out, nil
}

// unfixed lists the constants of the package at hand that no build can work out,
// although all that is claimed of them is proved.
func unfixed(prog *core.Program, own bool) (out []*core.Diagnostic) {
	for _, f := range prog.Fns {
		if f.Constant && (own || !core.Foreign(f.Pos.File)) {
			if _, err := interp.Constant(prog, f); err != nil {
				out = append(out, &core.Diagnostic{Pos: f.Pos, Code: "constant", Message: interp.Unfixed(f, err)})
			}
		}
	}
	return out
}

// unending finds the promised functions of the package at hand that reach a loop of
// it that waits. One that promises false of its return says so itself.
func unending(prog *core.Program) (out []Wait) {
	var loop func(f *core.Fn, seen map[string]bool) *core.Pos
	loop = func(f *core.Fn, seen map[string]bool) *core.Pos {
		if f == nil || f.Proof || seen[f.Name] || core.Foreign(f.Pos.File) {
			return nil
		}
		seen[f.Name] = true
		if at := waiting(f.Body); at != nil {
			return at
		}
		for _, n := range f.Calls {
			if at := loop(prog.Fn(n), seen); at != nil {
				return at
			}
		}
		return nil
	}
	for _, f := range prog.Fns {
		if f.Instance || !verify.Promised(f) || verify.NeverReturns(f) {
			continue
		}
		if at := loop(f, map[string]bool{}); at != nil {
			out = append(out, Wait{f.Name, *at})
		}
	}
	return out
}

// waiting finds a loop that nothing shows to end.
func waiting(b []*core.Stmt) *core.Pos {
	for _, s := range b {
		if s.Kind == core.While && s.Hears {
			return &s.Pos
		}
		parts := [][]*core.Stmt{s.Then, s.Else}
		for _, a := range s.Arms {
			parts = append(parts, a.Body)
		}
		for _, p := range parts {
			if at := waiting(p); at != nil {
				return at
			}
		}
	}
	return nil
}

// open lists what the specs promise and no code or proof delivers.
func open(root *frontend.Package, prog *core.Program) []*core.Diagnostic {
	met := map[*core.Spec]bool{}
	for _, f := range prog.Fns {
		met[f.Implements] = met[f.Implements] || !f.Missing
	}
	var out []*core.Diagnostic
	var wg sync.WaitGroup
	for _, s := range prog.Specs {
		if !met[s] && !s.Met && !s.Instance {
			d := &core.Diagnostic{Pos: s.Pos, Code: "unimplemented-spec", Message: "nothing implements " + s.Name}
			if s.Law {
				wg.Go(func() {
					verify.InTurn(func() {
						if d.Counterexample, _ = interp.Counterexample(prog, interp.Law(s)); d.Counterexample == "" {
							d.Weak, _ = tooWeak(root, prog, interp.Law(s))
						}
					})
				})
			}
			out = append(out, d)
		}
	}
	wg.Wait()
	return out
}

// The systems that programs are built for.
const (
	MacOS    = core.MacOS
	Linux    = core.Linux
	LinuxX86 = core.LinuxX86
)

// Targets lists them all.
var Targets = core.Targets

// Host is the system that a program is built for unless another is named.
func Host() string {
	switch {
	case runtime.GOOS != "linux":
		return MacOS
	case runtime.GOARCH == "amd64":
		return LinuxX86
	}
	return Linux
}

func executable(prog *core.Program, f *core.Fn, o native.Options) ([]byte, error) {
	if !slices.Contains(Targets, o.Target) {
		return nil, fmt.Errorf("there is no target %s: name one of %s", o.Target, strings.Join(Targets, ", "))
	}
	for _, p := range o.Without {
		if !slices.Contains(ir.Passes, p) {
			return nil, fmt.Errorf("there is no optimization %s: name some of %s", p, strings.Join(ir.Passes, ", "))
		}
	}
	code, _, err := image(prog, f, o)
	return code, err
}

func image(prog *core.Program, f *core.Fn, o native.Options) ([]byte, *native.Image, error) {
	compile, machine := arm64.Program, elf.ARM64
	if o.Target == LinuxX86 {
		compile, machine = x86.Program, elf.X86
	}
	m, err := compile(prog, f, o)
	if err != nil {
		return nil, nil, err
	}
	if o.Target == MacOS {
		return macho.Executable(m.Code, m.Needs, m.Data, m.Places), m, nil
	}
	return elf.Executable(m.Code, machine), m, nil
}

// proved gives a function of a package, or where it begins if it is a program, and nil
// unless every obligation of the package is proved.
func proved(dir, fn string) (*Result, *core.Fn, error) {
	root, own, err := packageIn(dir)
	if err != nil {
		return nil, nil, err
	}
	return provedIn(root, own, fn)
}

// provedIn does so for a package that was read already. own says that it is a module that saru
// carries.
func provedIn(root *frontend.Package, own bool, fn string) (*Result, *core.Fn, error) {
	r, err := checkPackage(root, own, Options{Entry: fn})
	if err != nil || !r.OK {
		return r, nil, err
	}
	f := r.program.Fn(fn)
	if r.program.Main != nil && fn == frontend.EntryName {
		f = r.program.Main
	}
	if f == nil || f.Proof {
		return nil, nil, fmt.Errorf("there is no fn named %s", fn)
	}
	return r, f, nil
}

// Entry is where a program begins, and the name that the program goes by.
type Entry struct{ Name, Function string }

// Program gives the entry of a directory that is a program.
func Program(dir string) (e Entry, ok bool, err error) {
	if _, err := os.Stat(filepath.Join(dir, frontend.EntryFile)); errors.Is(err, fs.ErrNotExist) {
		return e, false, nil
	} else if err != nil {
		return e, false, err
	}
	at, err := filepath.Abs(dir)
	return Entry{filepath.Base(at), frontend.EntryName}, err == nil, err
}

// Build writes an executable that runs fn. It writes nothing
// unless every obligation of the package is proved.
func Build(dir, fn, out string, o native.Options) (*Result, error) {
	r, f, err := proved(dir, fn)
	if f == nil {
		return r, err
	}
	code, err := executable(r.program, f, o)
	if err != nil {
		return nil, err
	}
	return r, install(out, code)
}

// Run proves the package and becomes the program that begins at e, so it returns
// only if it cannot. The target is the Host.
func Run(dir string, e Entry, o native.Options, args []string) (*Result, error) {
	r, f, err := proved(dir, e.Function)
	if f == nil {
		return r, err
	}
	o.Target = Host()
	code, err := executable(r.program, f, o)
	if err != nil {
		return nil, err
	}
	exe, err := keep(e.Name, code)
	if err != nil {
		return nil, err
	}
	return r, syscall.Exec(exe, append([]string{e.Name}, args...), os.Environ())
}

// keep puts a program into the cache, where the same one has the same place
// whatever package or worktree it comes from.
func keep(fn string, code []byte) (string, error) {
	dir, err := cache.Dir()
	if err != nil {
		return "", err
	}
	dir = cache.Programs(dir)
	exe, now := filepath.Join(dir, fmt.Sprintf("%x-%s", sha256.Sum256(code), fn)), time.Now()
	if os.Chtimes(exe, now, now) == nil {
		return exe, nil
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return "", err
	}
	return exe, install(exe, code)
}

// writeProgram writes an executable. A process that another goroutine starts in
// the meantime would hold the file open for writing, and Linux does not run a
// file while anybody does.
func writeProgram(name string, code []byte) error {
	syscall.ForkLock.RLock()
	defer syscall.ForkLock.RUnlock()
	return os.WriteFile(name, code, 0o755)
}

var installs atomic.Int64

func install(path string, code []byte) error {
	tmp := fmt.Sprintf("%s.%d.%d.tmp", path, os.Getpid(), installs.Add(1)) // two may install the same program
	if err := writeProgram(tmp, code); err != nil {
		return err
	}
	return os.Rename(tmp, path)
}
