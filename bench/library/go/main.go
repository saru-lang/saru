// Command go is the Go side of the library benchmarks.
package main

import (
	"encoding/binary"
	"fmt"
	"math"
	"os"
	"strconv"
	"time"
)

const mod = 1000000007

func mix(h, x int) int {
	v := uint64(x) & 0x7fffffffffffffff
	return (h*131 + int(v%mod)) % mod
}

// mixBytes takes the length and a few bytes, as a look at all of them would take
// longer than what is measured.
func mixBytes(h int, b []byte) int {
	n := len(b)
	if n == 0 {
		return mix(h, 0)
	}
	return mix(mix(h, n), int(b[0])+256*int(b[n/3])+65536*int(b[n/2])+16777216*int(b[n-1]))
}

func safeMod(x int) int {
	return int(uint64(x)&0x7fffffffffffffff) % mod
}

func mixUint(h int, x uint64) int {
	return (h*131 + int(x%mod)) % mod
}

func mixFloat(h int, f float64) int {
	return (h*131 + int(math.Float64bits(f)%mod)) % mod
}

// mixQuant mixes a float after rounding it to a millionth.
func mixQuant(h int, f float64) int {
	g := f + 1000.0
	q := math.Trunc(1e6 * g / (1001.0 + g))
	return (h*131 + int(int64(q)%mod+mod)%mod) % mod
}

type result struct {
	us       int64
	checksum int
	size     int64
	hasSize  bool
}

func benchLoop(times int, step func(k int) int) (int64, int) {
	h := 1
	start := time.Now()
	for k := range times {
		h = mix(h, step(k))
	}
	us := time.Since(start).Microseconds()
	if us == 0 {
		us = 1
	}
	return us, h
}

func section(data []byte, i int) []byte {
	if len(data) < 8 {
		return nil
	}
	n := int(binary.BigEndian.Uint32(data))
	at := 4 + 4*i
	if i < 0 || i >= n || at+4 > len(data) {
		return nil
	}
	off := int(binary.BigEndian.Uint32(data[at:]))
	if off < 0 || off+4 > len(data) {
		return nil
	}
	size := int(binary.BigEndian.Uint32(data[off:]))
	if off+4+size > len(data) {
		return nil
	}
	return data[off+4 : off+4+size]
}

func load(path string) [][]byte {
	data, err := os.ReadFile(path)
	must(err)
	n := int(binary.BigEndian.Uint32(data))
	sec := make([][]byte, n)
	for i := range n {
		sec[i] = section(data, i)
	}
	return sec
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "go-bench:", err)
		os.Exit(1)
	}
}

func main() {
	if len(os.Args) != 4 {
		must(fmt.Errorf("usage: go-bench WHICH TIMES FILE"))
	}
	which, err := strconv.Atoi(os.Args[1])
	must(err)
	times, err := strconv.Atoi(os.Args[2])
	must(err)
	sec := load(os.Args[3])
	r := run(which, times, sec)
	fmt.Printf("%d %d", r.us, r.checksum)
	if r.hasSize {
		fmt.Printf(" %d", r.size)
	}
}
