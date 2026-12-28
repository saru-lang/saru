// zlines takes invariants out and says what is still proved. For measurements only.
package main

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"runtime/pprof"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/packages"
	"github.com/saru-lang/saru/pkg/verify"
	"github.com/saru-lang/saru/std"
)

func main() {
	share, _ := strconv.ParseFloat(os.Getenv("SHARE"), 64)
	if share == 0 {
		share = 1
	}
	r := rand.New(rand.NewSource(1))
	for _, name := range os.Args[1:] {
		var root *frontend.Package
		own := strings.HasPrefix(name, "std::")
		if own {
			path := strings.ReplaceAll(name, "::", "/")
			root = &frontend.Package{Files: map[string]string{}, Std: true, Path: path}
			for n, s := range std.Module(path) {
				root.Files[filepath.Base(n)] = s
			}
		} else {
			p, err := packages.Load(name)
			if err != nil {
				panic(err)
			}
			root = p
			root.Shown = true
		}
		prog, d := frontend.Load(root, std.Module)
		if d != nil {
			fmt.Println("FAIL", name, d)
			continue
		}
		type place struct {
			s *core.Stmt
			k int
		}
		lines := map[core.Pos][]place{} // the invariants by their place
		fns := map[core.Pos][]core.Pos{}
		var order []core.Pos
		var walk func(f *core.Fn, b []*core.Stmt)
		walk = func(f *core.Fn, b []*core.Stmt) {
			for _, s := range b {
				for k, e := range s.Invariants {
					if e.Pos.File == s.Pos.File && e.Pos.Line == s.Pos.Line {
						continue // what a for says by itself
					}
					if lines[e.Pos] == nil {
						if fns[f.Pos] == nil {
							order = append(order, f.Pos)
						}
						fns[f.Pos] = append(fns[f.Pos], e.Pos)
					}
					lines[e.Pos] = append(lines[e.Pos], place{s, k})
				}
				walk(f, s.Then)
				walk(f, s.Else)
				for _, a := range s.Arms {
					walk(f, a.Body)
				}
			}
		}
		byPos := map[core.Pos]string{}
		for _, f := range prog.Fns {
			if _, here := root.Files[f.Pos.File]; here {
				byPos[f.Pos] = f.Name
				walk(f, f.Body)
			}
		}
		allowed := map[string]int{}
		if all, err := std.Allowances(); err == nil && own {
			for _, a := range all {
				if a.Module == name {
					for _, f := range prog.Fns {
						if verify.Named(f.Name, a.Fn) || strings.ReplaceAll(f.Name, " ", "") == a.Fn {
							allowed[f.Name] = max(a.Most, verify.FunctionLimit)
						}
					}
				}
			}
		}
		check := func(at core.Pos) (bool, int, time.Duration) {
			start := time.Now()
			rep, err := verify.Verify(prog, verify.Options{Std: own, StdProved: true, Allowed: allowed, Among: func(p core.Pos) bool { return p == at }})
			if err != nil {
				return false, 0, time.Since(start)
			}
			if os.Getenv("ZZ") != "" {
				for _, f := range rep.Failures {
					fmt.Println("LEFT", f.Pos, f.Message, f.Goal)
				}
			}
			return len(rep.Failures) == 0, rep.Steps, time.Since(start)
		}
		without := func(at core.Pos, gone []core.Pos) (bool, int, time.Duration) {
			type kept struct {
				s   *core.Stmt
				inv []*core.Expr
			}
			var back []kept
			out := map[core.Pos]bool{}
			for _, p := range gone {
				out[p] = true
			}
			seen := map[*core.Stmt]bool{}
			for _, p := range gone {
				for _, x := range lines[p] {
					if seen[x.s] {
						continue
					}
					seen[x.s] = true
					back = append(back, kept{x.s, x.s.Invariants})
					var left []*core.Expr
					for _, e := range x.s.Invariants {
						if !out[e.Pos] {
							left = append(left, e)
						}
					}
					x.s.Invariants = left
				}
			}
			defer func() {
				for _, b := range back {
					b.s.Invariants = b.inv
				}
			}()
			return check(at)
		}
		if only := os.Getenv("ONLY"); only != "" { // FILE:LINE, tells why
			for _, at := range order {
				for _, p := range fns[at] {
					if fmt.Sprintf("%s:%d", p.File, p.Line) == only {
						os.Setenv("ZZ", "1")
						ok, steps, _ := without(at, []core.Pos{p})
						fmt.Println("ONLY", byPos[at], ok, steps)
					}
				}
			}
			continue
		}
		if one := os.Getenv("ALL"); one != "" { // the functions with these names, tells why
			for _, at := range order {
				if slices.Contains(strings.Split(one, ","), byPos[at]) {
					os.Setenv("ZZ", "1")
					if p := os.Getenv("PROF"); p != "" {
						f, _ := os.Create(p)
						pprof.StartCPUProfile(f)
					}
					ok, steps, took := without(at, fns[at])
					pprof.StopCPUProfile()
					fmt.Println("ALL", byPos[at], ok, steps, took.Milliseconds())
				}
			}
			continue
		}
		of, parts := 0, 1
		fmt.Sscanf(os.Getenv("PART"), "%d/%d", &of, &parts)
		for n, at := range order {
			if r.Float64() > share || n%parts != of {
				continue
			}
			ok, steps, took := check(at)
			if !ok {
				fmt.Printf("base %s %s fails\n", name, byPos[at])
				continue
			}
			all := fns[at]
			good, s2, t2 := without(at, all)
			fmt.Printf("all %s %s %d %v %d %d %d %d\n", name, strings.ReplaceAll(byPos[at], " ", ""), len(all), good, steps, s2, took.Milliseconds(), t2.Milliseconds())
			for _, p := range all {
				one := good
				if len(all) > 1 {
					one, _, _ = without(at, []core.Pos{p})
				}
				fmt.Printf("one %s %s:%d:%d %v\n", name, p.File, p.Line, p.Col, one)
			}
		}
	}
}
