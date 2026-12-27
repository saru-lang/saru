// Command unicodenames writes the tables of std::internal::unicode.spansOf from Go's
// package unicode: every name that regexp/syntax knows, and its characters.
//
//	go run ./cmd/unicodenames > std/internal/unicode/names.sa
package main

import (
	"fmt"
	"slices"
	"strings"
	"unicode"
)

const page = 512 // words in one function, which keeps the check fast

type span struct{ first, last int }

func canonical(name string) string {
	return strings.ToLower(strings.NewReplacer("_", "", "-", "", " ", "").Replace(name))
}

// merged gives the characters of a table as spans that do not touch.
func merged(t *unicode.RangeTable) []span {
	var all []span
	add := func(lo, hi, stride int) {
		if stride == 1 {
			all = append(all, span{lo, hi})
			return
		}
		for c := lo; c <= hi; c += stride {
			all = append(all, span{c, c})
		}
	}
	for _, r := range t.R16 {
		add(int(r.Lo), int(r.Hi), int(r.Stride))
	}
	for _, r := range t.R32 {
		add(int(r.Lo), int(r.Hi), int(r.Stride))
	}
	slices.SortFunc(all, func(a, b span) int { return a.first - b.first })
	var out []span
	for _, s := range all {
		if n := len(out); n > 0 && s.first <= out[n-1].last+1 {
			out[n-1].last = max(out[n-1].last, s.last)
		} else {
			out = append(out, s)
		}
	}
	return out
}

func without(spans []span) []span {
	var out []span
	next := 0
	for _, s := range spans {
		if next < s.first {
			out = append(out, span{next, s.first - 1})
		}
		next = s.last + 1
	}
	if next <= unicode.MaxRune {
		out = append(out, span{next, unicode.MaxRune})
	}
	return out
}

func main() {
	sets := map[string][]span{}
	// The first that has a name keeps it, as in regexp/syntax.
	add := func(name string, spans []span) {
		if key := canonical(name); sets[key] == nil {
			sets[key] = spans
		}
	}
	add("Any", []span{{0, unicode.MaxRune}})
	add("ASCII", []span{{0, 127}})
	add("Assigned", without(merged(unicode.Cn)))
	sorted := func(m map[string]*unicode.RangeTable) []string {
		var names []string
		for name := range m {
			names = append(names, name)
		}
		slices.Sort(names)
		return names
	}
	for _, name := range sorted(unicode.Categories) {
		add(name, merged(unicode.Categories[name]))
	}
	for _, name := range sorted(unicode.Scripts) {
		add(name, merged(unicode.Scripts[name]))
	}
	var aliases []string
	for name := range unicode.CategoryAliases {
		aliases = append(aliases, name)
	}
	slices.Sort(aliases)
	for _, name := range aliases {
		add(name, merged(unicode.Categories[unicode.CategoryAliases[name]]))
	}

	var keys []string
	for key := range sets {
		keys = append(keys, key)
	}
	slices.Sort(keys)
	var words []uint64
	var entries []uint64
	placed := map[string]uint64{}
	text := "/"
	for _, key := range keys {
		text += key + "/"
		var own []uint64
		before := 0
		for _, s := range sets[key] {
			own = append(own, uint64(s.first-before)<<32|uint64(s.last-s.first))
			before = s.last
		}
		id := fmt.Sprint(own)
		entry, ok := placed[id]
		if !ok {
			entry = uint64(len(words))<<32 | uint64(len(own))
			placed[id] = entry
			words = append(words, own...)
		}
		entries = append(entries, entry)
	}

	fmt.Printf("# The characters of the %d names of scripts and categories, made by\n", len(keys))
	fmt.Printf("# cmd/unicodenames from Go's package unicode (Unicode %s). Make again with:\n", unicode.Version)
	fmt.Println("#   go run ./cmd/unicodenames > std/internal/unicode/names.sa")
	fmt.Println("#")
	fmt.Println("# A word of rangeWords is one span: how far its first character is from the last")
	fmt.Println("# one before it, from 0 at the start of a name (bits 32 and up), and how far its")
	fmt.Println("# last is from its first (bits 0 to 31). An entry of nameEntries says where the")
	fmt.Println("# spans of the name at the same place in nameKeys begin (bits 32 and up) and how")
	fmt.Println("# many they are (bits 0 to 31). The words are in many small functions because")
	fmt.Println("# the check of one large list is slow.")
	fmt.Printf("\nconst rangePage = %d\n", page)

	// The names, in lines that saru fmt leaves as they are.
	fmt.Printf("\nfn nameKeys() -> view bytes:\n    return \"%s\"\n", text)
	printWords("nameEntries", entries)
	count := (len(words) + page - 1) / page
	fmt.Printf("\nfn rangeWords(n: int) -> view List[u64]:\n")
	for i := range count - 1 {
		fmt.Printf("    if n == %d:\n        return rangeWords%d()\n", i, i)
	}
	fmt.Printf("    return rangeWords%d()\n", count-1)
	for i := range count {
		printWords(fmt.Sprintf("rangeWords%d", i), words[i*page:min((i+1)*page, len(words))])
	}
}

func printWords(name string, values []uint64) {
	fmt.Printf("\nfn %s() -> view List[u64]:\n    return [\n", name)
	digits := 1
	for _, v := range values {
		digits = max(digits, len(fmt.Sprintf("%x", v)))
	}
	columns := 16
	for 7+columns*(digits+4) > 100 {
		columns /= 2
	}
	left := len(values)
	for row := range slices.Chunk(values, columns) {
		line := "       "
		for _, v := range row {
			line += fmt.Sprintf(" 0x%0*x,", digits, v)
		}
		if left -= len(row); left == 0 {
			line = strings.TrimSuffix(line, ",")
		}
		fmt.Println(line)
	}
	fmt.Println("    ]")
}
