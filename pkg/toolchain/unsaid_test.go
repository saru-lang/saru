package toolchain

import (
	_ "embed"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// A check names what no promise speaks of, and is still content.
func TestUnsaid(t *testing.T) {
	const spec = `use std.errors
use std.net
use std.outside

type Count(n: int)

fn nothing(x: int) -> int:
    ensure true

fn failure(x: int) -> Result[int, errors.Problem]:
    ensure result is Ok or errors.possible(result.why)

fn when(x: int) -> Result[int, errors.Problem]:
    ensure (result is Ok) == (x > 0)

fn changed(mut c: Count):
    ensure old(c).n == old(c).n

fn dialed(place: Bytes) -> bool:
    ensure not result or place != ""

fn told(place: Bytes) -> bool:
    ensure not result or outside.dials(acts) == 1

fn said(x: int) -> int:
    return x
`
	const code = `use std.errors
use std.net

impl nothing(x: int) -> int:
    return 3

impl failure(x: int) -> Result[int, errors.Problem]:
    return Ok(3)

impl when(x: int) -> Result[int, errors.Problem]:
    return Ok(3) if x > 0 else Err(errors.Closed)

impl changed(mut c: Count):
    c.n = 0

impl dialed(place: Bytes) -> bool:
    if place == "":
        return false
    return net.dial(place) is Ok

impl told(place: Bytes) -> bool:
    return net.dial(place) is Ok
`
	r := check(t, map[string]string{"spec.sa": spec, "a.sa": code})
	got := ""
	for _, u := range r.Unsaid {
		got += fmt.Sprint(u.Function, u.About, " ")
	}
	if want := "nothing[result] failure[result] changed[c] dialed[acts] "; !r.OK || got != want {
		t.Errorf("got %v and %q, not %q", r.Diagnostics, got, want)
	}
}

//go:embed testdata/unsaid.txt
var reasons string

// Each function of the standard library is proved to do what a caller can see of
// it, or testdata/unsaid.txt says what stands in for that.
func TestLibrarySaysWhatItDoes(t *testing.T) {
	tests := ""
	files, _ := filepath.Glob("*_test.go")
	for _, name := range files {
		b, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		tests += string(b)
	}
	reason := regexp.MustCompile(`^: (assumed|open #\d+|measured (Test\w+))$`)
	known, given := map[string]bool{}, false
	for line := range strings.Lines(reasons) {
		w := strings.Fields(line)
		switch {
		case len(w) == 0 || w[0] == "#":
		case w[0] == ":":
			m := reason.FindStringSubmatch(strings.TrimSpace(line))
			if given = m != nil; !given {
				t.Errorf("not a reason: %s", line)
			} else if m[2] != "" && !strings.Contains(tests, "func "+m[2]+"(") {
				t.Errorf("there is no test %s", m[2])
			}
		case !given:
			t.Errorf("there is no reason for %s", line)
		default:
			for _, f := range w[1:] {
				known[w[0]+" "+f] = true
			}
		}
	}
	var wg sync.WaitGroup
	var mu sync.Mutex
	parameters := regexp.MustCompile(`\[.*?\]`)
	for _, m := range std.Modules() {
		wg.Go(func() {
			p, err := library(m)
			if err != nil {
				t.Error(err)
				return
			}
			prog, d := frontend.Load(p, std.Module)
			if d != nil {
				t.Error(d)
				return
			}
			list := unsaid(prog)
			mu.Lock()
			defer mu.Unlock()
			for _, u := range list {
				name := m + " " + parameters.ReplaceAllString(u.Function, "")
				if !known[name] {
					t.Errorf("%s promises nothing about %s: promise it, or give the reason in testdata/unsaid.txt", name, strings.Join(u.About, " and "))
				}
				delete(known, name)
			}
		})
	}
	wg.Wait()
	for name := range known {
		t.Errorf("%s has its promises, so testdata/unsaid.txt need not name it", name)
	}
}
