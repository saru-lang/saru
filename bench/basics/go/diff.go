package main

import (
	"slices"
	"strconv"
	"strings"
)

func compare(before, after string) uint64 {
	a := strings.Split(strings.TrimSuffix(before, "\n"), "\n")
	b := strings.Split(strings.TrimSuffix(after, "\n"), "\n")
	gone, added := myers(a, b)
	goneLines, goneSize := count(a, gone)
	newLines, newSize := count(b, added)
	return fold(fold(fold(newLines, goneLines), newSize), goneSize)
}

func count(lines []string, marks []bool) (found, size uint64) {
	for i, line := range lines {
		if marks[i] {
			found++
			size += uint64(len(line)) + 1
		}
	}
	return found, size
}

// myers says which lines of a are gone and which of b are new. A window has the diagonals from
// -(d+1) to d+1 as they were ahead of round d.
func myers(a, b []string) (gone, added []bool) {
	limit := len(a) + len(b)
	middle := limit + 1
	far := make([]int, 2*limit+3)
	var windows [][]int
search:
	for d := 0; ; d++ {
		windows = append(windows, slices.Clone(far[middle-d-1:middle+d+2]))
		for k := -d; k <= d; k += 2 {
			var x int
			if k == -d || k != d && far[middle+k-1] < far[middle+k+1] {
				x = far[middle+k+1]
			} else {
				x = far[middle+k-1] + 1
			}
			y := x - k
			for x < len(a) && y < len(b) && a[x] == b[y] {
				x++
				y++
			}
			far[middle+k] = x
			if x >= len(a) && y >= len(b) {
				break search
			}
		}
	}
	gone, added = make([]bool, len(a)), make([]bool, len(b))
	x, y := len(a), len(b)
	for d := len(windows) - 1; d >= 0; d-- {
		w := windows[d]
		k := x - y
		at := d + 1 + k
		beforeK := k - 1
		if k == -d || k != d && w[at-1] < w[at+1] {
			beforeK = k + 1
		}
		beforeX := w[d+1+beforeK]
		beforeY := beforeX - beforeK
		for x > beforeX && y > beforeY {
			x--
			y--
		}
		if d > 0 {
			if x == beforeX {
				y--
				added[y] = true
			} else {
				x--
				gone[x] = true
			}
		}
	}
	return gone, added
}

func makeLines(n int) (before, after string) {
	var a, b strings.Builder
	for i := range n {
		line := "line " + strconv.Itoa(i)
		a.WriteString(line + "\n")
		b.WriteString(line)
		if i%20 == 0 {
			b.WriteString(" changed")
		}
		b.WriteString("\n")
	}
	b.WriteString("extra tail\n")
	return a.String(), b.String()
}
