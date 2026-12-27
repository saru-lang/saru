package main

import (
	"fmt"
	"io"
	"os"
	"sync"
	"time"

	"github.com/saru-lang/saru/pkg/core"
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
	if d.Weak != "" {
		fmt.Fprintln(w, "  too weak:", d.Weak)
	}
}
