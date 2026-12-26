package toolchain

import (
	"fmt"
	"path/filepath"
	"strings"
	"time"

	"github.com/saru-lang/saru/pkg/cache"
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/prover"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

type Trial struct {
	Module string            // std.strings
	Files  map[string]string // base name to changed text
	Within [][3]any          // file base, from, to (1-based, inclusive)
	Level  string            // quick, steady, full
	First  bool
	Dir    string // a directory of a package that is not std
}

type Outcome struct {
	Status   string // ok, fail, compile, error
	Message  string
	Proved   int
	Reused   int
	Load, Ms float64
	Lines    [][3]any `json:",omitempty"` // file, line, ms
	Fails    []string `json:",omitempty"`
}

var orders = map[string]map[string]int{}

func Ablate(t Trial) (o Outcome) {
	start := time.Now()
	root := &frontend.Package{Files: map[string]string{}, Std: true, Path: strings.ReplaceAll(t.Module, ".", "/")}
	for n, s := range std.Module(root.Path) {
		root.Files[filepath.Base(n)] = s
	}
	for n, s := range t.Files {
		root.Files[n] = s
	}
	if prover.Trial("lemmas") {
		if orders[t.Module] == nil {
			whole := &frontend.Package{Files: map[string]string{}, Std: true, Path: root.Path}
			for n, s := range std.Module(root.Path) {
				whole.Files[filepath.Base(n)] = s
			}
			if p, d := frontend.Load(whole, std.Module); d == nil {
				orders[t.Module] = verify.OrderOf(p)
			}
		}
		verify.Order = orders[t.Module]
	}
	prog, d := frontend.Load(root, std.Module)
	o.Load = float64(time.Since(start).Microseconds()) / 1000
	if d != nil {
		o.Status, o.Message = "compile", fmt.Sprint(d)
		return
	}
	verify.Within = nil
	if t.Within != nil {
		verify.Within = func(p core.Pos) bool {
			for _, w := range t.Within {
				if filepath.Base(p.File) == w[0].(string) && float64(p.Line) >= w[1].(float64) && float64(p.Line) <= w[2].(float64) {
					return true
				}
			}
			return false
		}
	}
	kept, _ := cache.Dir()
	verify.AllTimes = func(ts []verify.Timing) {
		for _, x := range ts {
			o.Lines = append(o.Lines, [3]any{filepath.Base(x.Pos.File), x.Pos.Line, float64(x.Took.Microseconds()) / 1000})
		}
	}
	r, err := verify.Verify(prog, verify.Options{Proofs: cache.Proofs(kept), Std: true, Quick: t.Level == "quick", First: t.First, StdProved: true, Wrong: func(map[string]bool) bool { return t.Level != "full" }})
	o.Ms = float64(time.Since(start).Microseconds())/1000 - o.Load
	if err != nil {
		o.Status, o.Message = "error", err.Error()
		return
	}
	o.Proved, o.Reused = r.Proved, r.Reused
	o.Status = "ok"
	if len(r.Failures) > 0 || r.Untried > 0 {
		o.Status = "fail"
		for _, f := range r.Failures {
			o.Fails = append(o.Fails, fmt.Sprint(f))
		}
	}
	return
}
