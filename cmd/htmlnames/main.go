// Command htmlnames writes the table of std/internal/entities from the names
// that Go's package html knows.
//
//	go run ./cmd/htmlnames > std/internal/entities/table.sa
package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"log"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

const (
	buckets = 1024
	slots   = 4096
	mask    = 1<<40 - 1
	page    = 1024 // of the data in one function, which keeps the check fast
)

type name struct {
	text, value string
}

// namesOf reads the two maps in Go's html/entity.go, which are not exported.
func namesOf() []name {
	root, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		log.Fatal(err)
	}
	path := filepath.Join(strings.TrimSpace(string(root)), "src", "html", "entity.go")
	file, err := parser.ParseFile(token.NewFileSet(), path, nil, 0)
	if err != nil {
		log.Fatal(err)
	}
	char := func(e ast.Expr) string {
		r, _, _, err := strconv.UnquoteChar(strings.Trim(e.(*ast.BasicLit).Value, "'"), '\'')
		if err != nil {
			log.Fatal(err)
		}
		return string(r)
	}
	var names []name
	ast.Inspect(file, func(n ast.Node) bool {
		pair, ok := n.(*ast.KeyValueExpr)
		if !ok {
			return true
		}
		text, err := strconv.Unquote(pair.Key.(*ast.BasicLit).Value)
		if err != nil {
			log.Fatal(err)
		}
		value := ""
		if two, ok := pair.Value.(*ast.CompositeLit); ok {
			for _, e := range two.Elts {
				value += char(e)
			}
		} else {
			value = char(pair.Value)
		}
		names = append(names, name{text, value})
		return false
	})
	slices.SortFunc(names, func(a, b name) int { return strings.Compare(a.text, b.text) })
	return names
}

func hashOf(text string, factor uint64) uint64 {
	var h uint64
	for i := range len(text) {
		h = (h*factor + uint64(text[i])) & mask
	}
	return h
}

// place gives each bucket a number that moves all its names to free slots.
func place(names []name, factor uint64) (moves []uint64, taken []int, ok bool) {
	groups := make([][]int, buckets)
	hashes := make([]uint64, len(names))
	for i, n := range names {
		hashes[i] = hashOf(n.text, factor)
		b := hashes[i] % buckets
		groups[b] = append(groups[b], i)
	}
	order := make([]int, buckets)
	for i := range order {
		order[i] = i
	}
	slices.SortStableFunc(order, func(a, b int) int { return len(groups[b]) - len(groups[a]) })
	moves = make([]uint64, buckets)
	taken = make([]int, slots) // the index of the name plus one
	for _, b := range order {
		placed := false
		for move := uint64(0); move < slots && !placed; move++ {
			var used []uint64
			placed = true
			for _, i := range groups[b] {
				at := (hashes[i]>>16 + move) % slots
				if taken[at] != 0 {
					placed = false
					break
				}
				taken[at] = i + 1
				used = append(used, at)
			}
			if placed {
				moves[b] = move
			} else {
				for _, at := range used {
					taken[at] = 0
				}
			}
		}
		if !placed {
			return nil, nil, false
		}
	}
	return moves, taken, true
}

func printWords(fnName, kind string, values []uint64, digits int) {
	fmt.Printf("\nfn %s() -> view List[%s]:\n    return [\n", fnName, kind)
	// As many in a line as saru fmt puts there: the largest power of two that fits.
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

func printText(fnName, text string) {
	var b strings.Builder
	for _, c := range []byte(text) {
		if c >= ' ' && c < 127 && c != '"' && c != '\\' {
			b.WriteByte(c)
		} else {
			fmt.Fprintf(&b, "\\x%02x", c)
		}
	}
	fmt.Printf("\nfn %s() -> view Bytes:\n    return \"%s\"\n", fnName, b.String())
}

// paged holds texts in pages, so that no text goes over the end of one.
type paged []string

// add returns where the text starts, counted over all pages.
func (p *paged) add(text string) int {
	if len(*p) == 0 || len((*p)[len(*p)-1])+len(text) > page {
		*p = append(*p, "")
	}
	last := len(*p) - 1
	at := last*page + len((*p)[last])
	(*p)[last] += text
	return at
}

// printPages prints a function for each page, and one that gives the page asked for.
func printPages(fnName, result string, count int, print func(string, int)) {
	fmt.Printf("\nfn %s(n: int) -> %s:\n", fnName, result)
	for i := range count - 1 {
		fmt.Printf("    if n == %d:\n        return %s%d()\n", i, fnName, i)
	}
	fmt.Printf("    return %s%d()\n", fnName, count-1)
	for i := range count {
		print(fmt.Sprintf("%s%d", fnName, i), i)
	}
}

func main() {
	names := namesOf()
	var factor uint64
	var moves []uint64
	var taken []int
	for factor = 131; ; factor += 2 {
		var ok bool
		if moves, taken, ok = place(names, factor); ok {
			break
		}
		if factor > 4000 {
			log.Fatal("no factor places all names")
		}
	}

	var texts, values paged
	valueAt := map[string]int{}
	entries := make([]uint64, slots)
	nameAt := make([]int, len(names))
	longest, longestBare := 0, 0
	for i, n := range names {
		nameAt[i] = texts.add(n.text)
		if _, ok := valueAt[n.value]; !ok {
			valueAt[n.value] = values.add(n.value)
		}
		longest = max(longest, len(n.text))
		if !strings.HasSuffix(n.text, ";") {
			longestBare = max(longestBare, len(n.text))
		}
		if len(n.value) > 6 {
			log.Fatalf("the value of %s is too long", n.text)
		}
	}
	if longest != 32 || longestBare != 6 || len(texts)*page > 1<<16 || len(values)*page > 1<<16 {
		log.Fatal("the names do not fit what std/internal/entities says")
	}
	for at, i := range taken {
		if i != 0 {
			n := names[i-1]
			entries[at] = uint64(nameAt[i-1]) | uint64(len(n.text))<<16 |
				uint64(valueAt[n.value])<<24 | uint64(len(n.value))<<40
		}
	}

	fmt.Fprintf(os.Stdout, "# The %d names of characters, made by cmd/htmlnames from Go's package html.\n", len(names))
	fmt.Println("# Make again with:")
	fmt.Println("#   go run ./cmd/htmlnames > std/internal/entities/table.sa")
	fmt.Println("#")
	fmt.Println("# The hash of a name chooses one of the moves, which with the hash gives the one")
	fmt.Println("# slot where the name can be. A slot says where the name is in the pages of")
	fmt.Println("# nameText (bits 0 to 15), its length (16 to 23), and where its value is in the")
	fmt.Println("# pages of valueText (24 to 39) and how long that is (40 to 47). The data is in")
	fmt.Println("# many small functions because the check of one large list is slow.")
	fmt.Println()
	fmt.Printf("const hashFactor = %d\n", factor)
	printWords("moveTable", "u16", moves, 4)
	printPages("slotTable", "view List[u64]", slots/page, func(fnName string, i int) {
		printWords(fnName, "u64", entries[i*page:(i+1)*page], 12)
	})
	printPages("nameText", "view Bytes", len(texts), func(fnName string, i int) {
		printText(fnName, texts[i])
	})
	printPages("valueText", "view Bytes", len(values), func(fnName string, i int) {
		printText(fnName, values[i])
	})
}
