// Command unicodetables writes the tables of std/builtin/char from Go's unicode
// package.
//
//	go run ./cmd/unicodetables > std/builtin/char/tables.sa
package main

import (
	"fmt"
	"unicode"
)

const blockSize = 128

// classOf gives the class byte of a character: its properties as one of the
// fourteen kinds that occur, numbered so that the tests are simple comparisons.
func classOf(r rune) uint8 {
	m := 0
	if unicode.IsLetter(r) {
		m |= 1 << 0
	}
	if unicode.IsDigit(r) {
		m |= 1 << 1
	}
	if unicode.IsNumber(r) {
		m |= 1 << 2
	}
	if unicode.IsSpace(r) {
		m |= 1 << 3
	}
	if unicode.IsLower(r) {
		m |= 1 << 4
	}
	if unicode.IsUpper(r) {
		m |= 1 << 5
	}
	if unicode.IsTitle(r) {
		m |= 1 << 6
	}
	if unicode.IsMark(r) {
		m |= 1 << 7
	}
	if unicode.IsPunct(r) {
		m |= 1 << 8
	}
	if unicode.IsSymbol(r) {
		m |= 1 << 9
	}
	if unicode.IsControl(r) {
		m |= 1 << 10
	}
	if unicode.IsPrint(r) {
		m |= 1 << 11
	}
	switch m {
	case 0x0000:
		return 0 // no property
	case 0x0400:
		return 1 // control
	case 0x0008:
		return 2 // space, not printable
	case 0x0408:
		return 3 // control and space
	case 0x0821:
		return 4 // upper letter
	case 0x0811:
		return 5 // lower letter
	case 0x0841:
		return 6 // title letter
	case 0x0801:
		return 7 // other letter
	case 0x0880:
		return 8 // mark
	case 0x0806:
		return 9 // decimal digit
	case 0x0804:
		return 10 // other number
	case 0x0900:
		return 11 // punctuation
	case 0x0a00:
		return 12 // symbol
	case 0x0808:
		return 13 // ASCII space
	}
	panic(fmt.Sprintf("unknown property bits %#x at U+%04X", m, r))
}

// deltasOf gives the differences to the upper, lower and title letters.
func deltasOf(c int) [3]int {
	r := rune(c)
	return [3]int{int(unicode.ToUpper(r)) - c, int(unicode.ToLower(r)) - c, int(unicode.ToTitle(r)) - c}
}

// blocksOf cuts values into blocks of blockSize, and returns the index of the
// block of each position and the distinct blocks, as block numbers.
func blocksOf(values []uint8) ([]uint8, []uint8) {
	index := make([]uint8, (len(values)+blockSize-1)/blockSize)
	var blocks []uint8
	seen := map[string]uint8{}
	for b := range index {
		block := make([]uint8, blockSize)
		copy(block, values[b*blockSize:])
		key := string(block)
		n, ok := seen[key]
		if !ok {
			if len(blocks)/blockSize >= 256 {
				panic("more than 255 blocks")
			}
			n = uint8(len(blocks) / blockSize)
			seen[key] = n
			blocks = append(blocks, block...)
		}
		index[b] = n
	}
	return index, blocks
}

func printList(name string, values []int, last bool) {
	fmt.Printf("fn %s() -> view List[int]:\n", name)
	fmt.Printf("    ensure len(result) == %d\n", len(values))
	fmt.Println("    return [")
	width := func(columns int) int {
		longest := 0
		for i := 0; i < len(values); i += columns {
			end := i + columns
			if end > len(values) {
				end = len(values)
			}
			line := 7
			for k := i; k < end; k++ {
				line += len(fmt.Sprintf(" %d", values[k]))
				if k < len(values)-1 {
					line++
				}
			}
			if line > longest {
				longest = line
			}
		}
		return longest
	}
	columns := 16
	if width(columns) > 100 {
		columns = 8
	}
	for i := 0; i < len(values); i += columns {
		end := i + columns
		if end > len(values) {
			end = len(values)
		}
		line := "       "
		for k := i; k < end; k++ {
			part := fmt.Sprintf(" %d", values[k])
			if k < len(values)-1 {
				part += ","
			}
			line += part
		}
		fmt.Println(line)
	}
	fmt.Println("    ]")
	if !last {
		fmt.Println()
	}
}

// printBytes prints a byte table as words of eight bytes each, the smallest
// place first, so that the table is short to write and quick to read.
func printBytes(name string, values []uint8) {
	fmt.Printf("fn %s() -> view List[u64]:\n", name)
	fmt.Println("    return [")
	const width = 96
	line := "       "
	for i := 0; i < len(values); i += 8 {
		var word uint64
		for k := 0; k < 8 && i+k < len(values); k++ {
			word |= uint64(values[i+k]) << (8 * k)
		}
		part := fmt.Sprintf(" 0x%016x", word)
		if i+8 < len(values) {
			part += ","
		}
		if len(line)+len(part) > width {
			fmt.Println(line)
			line = "       " + part
		} else {
			line += part
		}
	}
	if len(line) > 7 {
		fmt.Println(line)
	}
	fmt.Println("    ]")
	fmt.Println()
}

func main() {
	const maxRune = 0x110000
	classes := make([]uint8, maxRune)
	maxKind := 0
	for c := 0; c < maxRune; c++ {
		classes[c] = classOf(rune(c))
		if classes[c] != 0 {
			maxKind = c
		}
	}
	kindLimit := (maxKind/blockSize + 1) * blockSize
	kindIndex, kindBlocks := blocksOf(classes[:kindLimit])

	deltas := [][3]int{{0, 0, 0}}
	deltaId := map[[3]int]uint8{{0, 0, 0}: 0}
	ids := make([]uint8, maxRune)
	maxCase := 0
	for c := 0; c < maxRune; c++ {
		d := deltasOf(c)
		id, ok := deltaId[d]
		if !ok {
			if len(deltas) >= 256 {
				panic("more than 255 differences")
			}
			id = uint8(len(deltas))
			deltaId[d] = id
			deltas = append(deltas, d)
		}
		ids[c] = id
		if id != 0 {
			maxCase = c
		}
	}
	caseLimit := (maxCase/blockSize + 1) * blockSize
	caseIndex, caseBlocks := blocksOf(ids[:caseLimit])

	var upper, lower, title []int
	for _, d := range deltas {
		upper = append(upper, d[0])
		lower = append(lower, d[1])
		title = append(title, d[2])
	}

	// The characters whose simple folding is not what lower and upper give.
	var foldFrom, foldTo []int
	for c := 0; c < maxRune; c++ {
		r := rune(c)
		want := unicode.ToLower(r)
		if want == r {
			want = unicode.ToUpper(r)
		}
		if c < 128 {
			want = r
			if 'A' <= r && r <= 'Z' {
				want = r + 32
			} else if 'a' <= r && r <= 'z' {
				want = r - 32
			}
		}
		if got := unicode.SimpleFold(r); got != want {
			foldFrom = append(foldFrom, c)
			foldTo = append(foldTo, int(got))
		}
	}

	fmt.Println("# Tables of Unicode properties and letter case, made by cmd/unicodetables")
	fmt.Println("# from Go's package unicode (Unicode " + unicode.Version + "). Make again with:")
	fmt.Println("#   go run ./cmd/unicodetables > std/builtin/char/tables.sa")
	fmt.Println()
	fmt.Printf("const kindLimit = %d\n", kindLimit)
	fmt.Printf("const caseLimit = %d\n", caseLimit)
	fmt.Printf("const deltaCount = %d\n", len(deltas))
	fmt.Println()
	printBytes("kindIndexTable", kindIndex)
	printBytes("kindBlockTable", kindBlocks)
	printBytes("caseIndexTable", caseIndex)
	printBytes("caseBlockTable", caseBlocks)
	printList("upperDeltaTable", upper, false)
	printList("lowerDeltaTable", lower, false)
	printList("titleDeltaTable", title, false)
	printList("foldFromTable", foldFrom, false)
	printList("foldToTable", foldTo, true)
}
