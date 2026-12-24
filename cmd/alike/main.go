// Command alike lists functions and definitions of a library that say nearly
// the same, so that one of them can go.
//
//	go run ./cmd/alike std [std/hash/crc32]
//
// With a second directory it lists only what has a part in there.
package main

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
)

const (
	enough = 0.75 // of the longer one's runs of words that the other has too
	run    = 5    // words in a run
	short  = 24   // words that are too few to say anything of their own
)

type item struct {
	name, dir string
	lines     int
	words     []string
	runs      map[string]int
}

var (
	starts = regexp.MustCompile(`^(?:private )?(?:proof fn|fn|def|spec|law) ([\w.]+)`)
	word   = regexp.MustCompile(`"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|[A-Za-z_]\w*(?:\.\w+)*|0x[0-9a-fA-F_]+|\d+|[^\s\w]`)
	kept   = map[string]bool{}
)

func init() {
	for _, w := range strings.Fields(`proof fn def spec law if else for in while return match and or not all any assert ghost let mut
		requires ensures invariant decreases check require len range result old take view int bool bytes list i64 u8 u16 u32 u64 float`) {
		kept[w] = true
	}
}

func read(root string) (items []*item) {
	err := filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || filepath.Ext(path) != ".spec" && filepath.Ext(path) != ".impl" {
			return err
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		var at *item
		for i, line := range strings.Split(string(text), "\n") {
			if m := starts.FindStringSubmatch(line); m != nil {
				at = &item{name: fmt.Sprintf("%s:%d %s", path, i+1, m[1]), dir: filepath.Dir(path)}
				items = append(items, at)
				line = strings.Replace(line, m[1], "", 1)
			} else if line != "" && !strings.ContainsAny(line[:1], " \t{}#") {
				at = nil
			}
			if at == nil || strings.HasPrefix(strings.TrimSpace(line), "#") || strings.TrimSpace(line) == "" {
				continue
			}
			at.lines++
			at.words = append(at.words, word.FindAllString(line, -1)...)
		}
		return nil
	})
	if err != nil {
		fmt.Fprintln(os.Stderr, "alike:", err)
		os.Exit(2)
	}
	return items
}

// measure takes the runs of words of an item, in which names and numbers count
// as such only.
func (it *item) measure() {
	it.runs = map[string]int{}
	words := make([]string, len(it.words))
	for i, w := range it.words {
		switch {
		case kept[w] || !(w[0] == '_' || w[0] >= '0' && w[0] <= '9' || w[0] >= 'A' && w[0] <= 'Z' || w[0] >= 'a' && w[0] <= 'z'):
			words[i] = w
		case w[0] >= '0' && w[0] <= '9':
			words[i] = "0"
		default:
			words[i] = "x"
		}
	}
	for i := 0; i+run <= len(words); i++ {
		it.runs[strings.Join(words[i:i+run], " ")]++
	}
}

func alike(a, b *item) float64 {
	both, most := 0, max(len(a.words), len(b.words))-run+1
	for r, n := range a.runs {
		both += min(n, b.runs[r])
	}
	return float64(both) / float64(most)
}

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: alike LIBRARY [DIR]")
		os.Exit(2)
	}
	var items []*item
	for _, it := range read(os.Args[1]) {
		if len(it.words) >= short {
			it.measure()
			items = append(items, it)
		}
	}
	type pair struct {
		a, b *item
		by   float64
	}
	var pairs []pair
	for i, a := range items {
		for _, b := range items[i+1:] {
			if len(os.Args) > 2 && a.dir != filepath.Clean(os.Args[2]) && b.dir != filepath.Clean(os.Args[2]) {
				continue
			}
			if strings.TrimSuffix(a.name, filepath.Ext(a.name)) == b.name || 4*len(a.words) < 3*len(b.words) || 4*len(b.words) < 3*len(a.words) {
				continue
			}
			if by := alike(a, b); by >= enough {
				pairs = append(pairs, pair{a, b, by})
			}
		}
	}
	sort.Slice(pairs, func(i, j int) bool {
		p, q := pairs[i], pairs[j]
		return float64(min(p.a.lines, p.b.lines))*p.by > float64(min(q.a.lines, q.b.lines))*q.by
	})
	for _, p := range pairs {
		where := "within"
		if p.a.dir != p.b.dir {
			where = "ACROSS"
		}
		fmt.Printf("%s %3.0f%% %3d lines  %s  ~  %s\n", where, 100*p.by, min(p.a.lines, p.b.lines), p.a.name, p.b.name)
	}
}
