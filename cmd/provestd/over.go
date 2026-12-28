package main

import (
	"cmp"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"

	"github.com/saru-lang/saru/std"
)

// overFile is the list that std.Allowances reads.
func overFile() string {
	return filepath.Join(cmp.Or(os.Getenv("SARU_STD"), "std"), std.OverFile)
}

type list struct {
	mu      sync.Mutex
	entries []std.Allowance
	changed bool
}

// tooHigh is how many times more an entry may allow than its function takes, since a
// change elsewhere moves the number a little.
const tooHigh = 2

// compare says which entries of a module are not needed as they are, now that took is
// known. With less, it changes them instead. It says nothing of a function of which a proof
// was recalled, since only a search from nothing shows what it needs.
func (l *list) compare(module string, took map[string]int, recalled map[string]bool, less bool) (out []string) {
	l.mu.Lock()
	defer l.mu.Unlock()
	l.entries = slices.DeleteFunc(l.entries, func(e std.Allowance) bool {
		if e.Module != module || took[e.Fn] > 0 || recalled[e.Fn] {
			return false
		}
		if !less {
			out = append(out, fmt.Sprintf("%s in %s keeps to the limits now", e.Fn, module))
			return false
		}
		l.changed = true
		return true
	})
	for i, e := range l.entries {
		n := took[e.Fn]
		if e.Module != module || n == 0 || recalled[e.Fn] || n*tooHigh > e.Most {
			continue
		}
		if less {
			l.entries[i].Most, l.changed = n+n/8, true
		} else {
			out = append(out, fmt.Sprintf("%s in %s takes %d steps now, not %d", e.Fn, module, n, e.Most))
		}
	}
	return out
}

func (l *list) String() string {
	slices.SortFunc(l.entries, func(a, b std.Allowance) int {
		return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Fn, b.Fn))
	})
	var b strings.Builder
	for _, e := range l.entries {
		fmt.Fprintf(&b, "%s %d %s\n", e.Module, e.Most, e.Fn)
	}
	return b.String()
}

func (l *list) write() error {
	if !l.changed {
		return nil
	}
	return os.WriteFile(overFile(), []byte(l.String()), 0o644)
}
