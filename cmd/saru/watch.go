package main

import (
	"fmt"
	"io"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/toolchain"
	"github.com/saru-lang/saru/pkg/verify"
)

// watcher prints what a check finds as soon as it is known. On a terminal it says
// how far a check is that takes longer.
type watcher struct {
	out, line io.Writer // line is nil where nobody watches

	mu           sync.Mutex
	start, shown time.Time
	there        bool // whether the line is there now
}

const (
	soonEnough = time.Second            // before that nobody asks how far it is
	redrawn    = 100 * time.Millisecond // is how often the line changes at most
)

func watch(out, terminal *os.File) *watcher {
	w := &watcher{out: out, start: time.Now()}
	if at, err := terminal.Stat(); err == nil && at.Mode()&os.ModeCharDevice != 0 {
		w.line = terminal
	}
	return w
}

func (w *watcher) clear() {
	if w.there {
		fmt.Fprint(w.line, "\r\x1b[K")
		w.there = false
	}
}

func (w *watcher) found(d *core.Diagnostic) {
	w.mu.Lock()
	defer w.mu.Unlock()
	w.clear()
	tell(w.out, d)
}

func (w *watcher) begun(done, all int, fn string) {
	w.mu.Lock()
	defer w.mu.Unlock()
	now := time.Now()
	if w.line == nil || now.Sub(w.start) < soonEnough || now.Sub(w.shown) < redrawn {
		return
	}
	w.clear()
	fmt.Fprintf(w.line, "%d of %d functions, at %s", done, all, core.PlainName(fn))
	w.there, w.shown = true, now
}

func (w *watcher) end() {
	w.mu.Lock()
	defer w.mu.Unlock()
	w.clear()
}

// tell prints what is wrong at one place.
func tell(w io.Writer, d *core.Diagnostic) {
	if !isMissing(d) { // or else toWrite has it, with all else that is missing
		told(w, d)
	}
}

// isMissing says that nothing is wrong but that somebody has yet to write what this asks for.
func isMissing(d *core.Diagnostic) bool {
	return d.Write != "" && d.Counterexample == "" && d.Weak == ""
}

func told(w io.Writer, d *core.Diagnostic) {
	fmt.Fprintln(w, d)
	if d.Goal != "" {
		fmt.Fprintln(w, "  goal:", d.Goal)
	}
	if d.Note != "" {
		fmt.Fprintln(w, "  note:", d.Note)
	}
	if d.Counterexample != "" {
		fmt.Fprintln(w, "  counterexample:", d.Counterexample)
	}
	if d.Write != "" {
		fmt.Fprintln(w, "  write:")
		indented(w, d.Write)
	}
	ahead(w, d)
	if d.Lacks != "" {
		fmt.Fprintln(w, "  lacks a require:", d.Lacks)
	}
	if d.Weak != "" {
		fmt.Fprintln(w, "  too weak:", d.Weak)
	}
}

// ahead prints lines that settle a mistake.
func ahead(w io.Writer, d *core.Diagnostic) {
	if d.Ahead != "" {
		fmt.Fprintln(w, "  ahead of this line:")
		indented(w, d.Ahead)
	}
}

// mostSearched is how many functions searched names.
const mostSearched = 10

// searched names the functions of the package with claims whose steps are not written, the costliest
// first, for whoever has time to write them. What the compiler made is not among them.
func searched(w io.Writer, claims []verify.Claim) {
	type function struct {
		name         string
		at           core.Pos
		steps, count int
		lines        []int
	}
	by, all := map[string]*function{}, []*function{}
	for _, c := range claims {
		if core.Foreign(c.Pos.File) || c.Pos.Made != 0 || !verify.IsWritten(c.Function) {
			continue
		}
		f := by[c.Function]
		if f == nil {
			f = &function{name: core.PlainName(c.Function), at: c.Pos}
			by[c.Function], all = f, append(all, f)
		}
		f.steps, f.count = f.steps+max(c.Steps, 1), f.count+1
		if !slices.Contains(f.lines, c.Pos.Line) {
			f.lines = append(f.lines, c.Pos.Line)
		}
	}
	if len(all) == 0 {
		return
	}
	slices.SortStableFunc(all, func(a, b *function) int { return b.steps - a.steps })
	fmt.Fprintln(w, "a change elsewhere can end these, until their steps are written, the costliest first:")
	for _, f := range all[:min(len(all), mostSearched)] {
		slices.Sort(f.lines)
		lines, word := []string{}, "line"
		for _, n := range f.lines {
			lines = append(lines, strconv.Itoa(n))
		}
		if len(lines) > 1 {
			word = "lines"
		}
		more := ""
		if len(lines) > mostSearched {
			lines, more = lines[:mostSearched], ", ..."
		}
		fmt.Fprintf(w, "  %s: %s %s%s\n", f.name, f.at.File, word+" "+strings.Join(lines, ", "), more)
	}
	if n := len(all) - mostSearched; n > 0 {
		fmt.Fprintf(w, "  and %d more, which check --json lists\n", n)
	}
}

// toWrite prints what spec.sa asks for and nobody has written, and how that begins.
func toWrite(w io.Writer, r *toolchain.Result) {
	for _, d := range r.Diagnostics { // a check of a part does not look for the rest
		if isMissing(d) && !isListed(r, d) {
			told(w, d)
		}
	}
	if len(r.ToWrite) == 0 {
		return
	}
	fmt.Fprintln(w, "to write, as spec.sa asks for it:")
	for _, x := range r.ToWrite {
		fmt.Fprintf(w, "  %s:%d: %s: %s\n", x.Pos.File, x.Pos.Line, x.Name, x.Why)
	}
	fmt.Fprintln(w, "it begins so:")
	indented(w, r.Begins)
}

// isListed says that what is missing is among what there is to write.
func isListed(r *toolchain.Result, d *core.Diagnostic) bool {
	return isMissing(d) && slices.ContainsFunc(r.ToWrite, func(x toolchain.ToWrite) bool { return x.Pos == d.Pos })
}

// shown counts what a check tells of as wrong, which is what toWrite lists and all else.
func shown(r *toolchain.Result) int {
	n := len(r.ToWrite)
	for _, d := range r.Diagnostics {
		if !isListed(r, d) {
			n++
		}
	}
	return n
}

// indented prints lines of code.
func indented(w io.Writer, code string) {
	for line := range strings.SplitSeq(strings.Trim(code, "\n"), "\n") {
		fmt.Fprintln(w, "    "+line)
	}
}

// proposed prints the lines that check tried and that help.
func proposed(w io.Writer, r *toolchain.Result) {
	var edits []core.Edit
	for _, d := range r.Diagnostics {
		edits = append(edits, d.Edits...)
	}
	if len(edits) == 0 {
		return
	}
	if r.Enough {
		fmt.Fprintln(w, "with these lines it passes:")
	} else {
		fmt.Fprintln(w, "these lines repair a part of it:")
	}
	slices.SortStableFunc(edits, func(a, b core.Edit) int { return a.Together - b.Together })
	last := 0
	for _, e := range edits {
		if e.Together != last {
			fmt.Fprintln(w, "  all of these, or none, as they belong together:")
		}
		last = e.Together
		where := "ahead of"
		if e.Instead {
			where = "in place of"
		}
		fmt.Fprintf(w, "  %s %s:%d\n", where, e.File, e.Line)
		indented(w, e.Text)
	}
}
