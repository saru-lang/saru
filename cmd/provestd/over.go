package main

import (
	"cmp"
	_ "embed"
	"fmt"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync"
)

// The functions of the library that need more steps than a check gives to anybody else:
// the module, the most that all proofs of the function may take, and its name. The list
// only gets shorter and its numbers smaller, and it goes when it is empty.
//
//go:embed over.txt
var overText string

const overFile = "cmd/provestd/over.txt"

type entry struct {
	module, fn string
	most       int
}

type list struct {
	mu      sync.Mutex
	entries []entry
	changed bool
}

func readList(text string) (*list, error) {
	l := &list{}
	for line := range strings.Lines(text) {
		parts := strings.SplitN(strings.TrimSpace(line), " ", 3)
		if len(parts) != 3 {
			return nil, fmt.Errorf("%s: %q has no module, number and function", overFile, line)
		}
		most, err := strconv.Atoi(parts[1])
		if err != nil {
			return nil, fmt.Errorf("%s: %w", overFile, err)
		}
		l.entries = append(l.entries, entry{parts[0], parts[2], most})
	}
	return l, nil
}

// of gives what the functions of a module may take.
func (l *list) of(module string) map[string]int {
	out := map[string]int{}
	for _, e := range l.entries {
		if e.module == module {
			out[e.fn] = e.most
		}
	}
	return out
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
	l.entries = slices.DeleteFunc(l.entries, func(e entry) bool {
		if e.module != module || took[e.fn] > 0 || recalled[e.fn] {
			return false
		}
		if !less {
			out = append(out, fmt.Sprintf("%s in %s keeps to the limits now", e.fn, module))
			return false
		}
		l.changed = true
		return true
	})
	for i, e := range l.entries {
		n := took[e.fn]
		if e.module != module || n == 0 || recalled[e.fn] || n*tooHigh > e.most {
			continue
		}
		if less {
			l.entries[i].most, l.changed = n+n/8, true
		} else {
			out = append(out, fmt.Sprintf("%s in %s takes %d steps now, not %d", e.fn, module, n, e.most))
		}
	}
	return out
}

func (l *list) String() string {
	slices.SortFunc(l.entries, func(a, b entry) int {
		return cmp.Or(cmp.Compare(a.module, b.module), cmp.Compare(a.fn, b.fn))
	})
	var b strings.Builder
	for _, e := range l.entries {
		fmt.Fprintf(&b, "%s %d %s\n", e.module, e.most, e.fn)
	}
	return b.String()
}

func (l *list) write() error {
	if !l.changed {
		return nil
	}
	return os.WriteFile(overFile, []byte(l.String()), 0o644)
}
