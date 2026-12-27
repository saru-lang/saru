package main

import (
	"fmt"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

var private = regexp.MustCompile(`^(fn|lemma) (\w+)`)

// helper is a private function or lemma as its words say it.
type helper struct {
	*item
	plain string // its name alone
	kind  string // fn or lemma
	body  []string
}

// helpers lists the private helpers that have the same words in several modules, those that
// would save most lines first. The names of parameters may differ. Then it lists those that
// have the same name and nearly the same words, and last the names that stand for
// different things in many modules.
func helpers(root string) {
	var all []*helper
	for _, it := range read(root) {
		m := private.FindStringSubmatch(it.head)
		if m == nil || strings.Contains(it.name, "spec.sa:") && !slices.Contains(it.words, "return") {
			continue // public, or only the promise of what other code does
		}
		h := &helper{item: it, plain: m[2], kind: m[1], body: renamed(it.words)}
		it.words = h.body
		it.count()
		all = append(all, h)
	}
	same := map[string][]*helper{}
	for _, h := range all {
		if len(h.body) >= short/2 {
			text := h.kind + strings.Join(h.body, " ")
			same[text] = append(same[text], h)
		}
	}
	var groups [][]*helper
	told := map[*helper]bool{}
	for _, g := range same {
		if places(g) > 1 {
			groups = append(groups, g)
			for _, h := range g {
				told[h] = true
			}
		}
	}
	list("the same words", groups)
	named := map[string][]*helper{}
	for _, h := range all {
		named[h.kind+" "+h.plain] = append(named[h.kind+" "+h.plain], h)
	}
	groups = nil
	for _, g := range named {
		near := slices.DeleteFunc(slices.Clone(g), func(a *helper) bool {
			return !slices.ContainsFunc(g, func(b *helper) bool { return a.dir != b.dir && alike(a.item, b.item) >= enough })
		})
		if places(near) > 1 && slices.ContainsFunc(near, func(h *helper) bool { return !told[h] }) {
			groups = append(groups, near)
		}
	}
	list("the same name and nearly the same words", groups)
	fmt.Printf("the same name in %d modules or more, mostly for different things\n", many)
	var names []string
	for n, g := range named {
		if p := places(g); p >= many {
			names = append(names, fmt.Sprintf("%4d modules  %s", p, n))
		}
	}
	slices.Sort(names)
	slices.Reverse(names)
	fmt.Println(strings.Join(names, "\n"))
}

// many is in how many modules a name stands for something else until it is told.
const many = 5

func places(g []*helper) int {
	dirs := map[string]bool{}
	for _, h := range g {
		dirs[h.dir] = true
	}
	return len(dirs)
}

func list(title string, groups [][]*helper) {
	saves := func(g []*helper) (n int) {
		for _, h := range g[1:] {
			n += h.lines
		}
		return n
	}
	slices.SortFunc(groups, func(a, b []*helper) int {
		if n := saves(b) - saves(a); n != 0 {
			return n
		}
		return strings.Compare(a[0].name, b[0].name)
	})
	total := 0
	for _, g := range groups {
		total += saves(g)
	}
	fmt.Printf("%s: %d helpers, whose copies have %d lines\n", title, len(groups), total)
	for _, g := range groups {
		var names, at []string
		for _, h := range g {
			if !slices.Contains(names, h.plain) {
				names = append(names, h.plain)
			}
			place, _, _ := strings.Cut(h.name, " ")
			at = append(at, place)
		}
		fmt.Printf("%4d lines in %d modules  %s %s\n", g[0].lines, places(g), g[0].kind, strings.Join(names, " / "))
		for _, dir := range at {
			fmt.Printf("        %s\n", filepath.ToSlash(dir))
		}
	}
	fmt.Println()
}

var name = regexp.MustCompile(`^[A-Za-z_]\w*$`)

// renamed gives numbers to what the text itself names: parameters, variables and what a
// loop or a list goes over.
func renamed(words []string) []string {
	own := map[string]string{}
	for i, w := range words {
		if !name.MatchString(w) || kept[w] {
			continue
		}
		after, before := "", ""
		if i+1 < len(words) {
			after = words[i+1]
		}
		if i > 0 {
			before = words[i-1]
		}
		if after == ":" || after == "=" || before == "for" {
			if own[w] == "" {
				own[w] = fmt.Sprintf("$%d", len(own))
			}
		}
	}
	out := make([]string, len(words))
	for i, w := range words {
		first, rest, _ := strings.Cut(w, ".")
		if to := own[first]; to != "" {
			if out[i] = to; rest != "" {
				out[i] += "." + rest
			}
			continue
		}
		out[i] = w
	}
	return out
}
