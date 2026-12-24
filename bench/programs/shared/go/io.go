// Package shared has what the programs in Go share.
package shared

import (
	"fmt"
	"os"
	"strconv"
	"syscall"
)

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
}

// Input is the whole input, mapped rather than read.
func Input() []byte {
	f, err := os.Open(os.Args[1])
	must(err)
	st, err := f.Stat()
	must(err)
	if st.Size() == 0 {
		return nil
	}
	b, err := syscall.Mmap(int(f.Fd()), 0, int(st.Size()), syscall.PROT_READ, syscall.MAP_PRIVATE)
	must(err)
	return b
}

func Output(b []byte) {
	_, err := os.Stdout.Write(b)
	must(err)
}

// Number is the number that the program is given.
func Number() int {
	n, err := strconv.Atoi(os.Args[1])
	must(err)
	return n
}

func Answer(n int64) { Output(append(strconv.AppendInt(nil, n, 10), '\n')) }

// Following gives numbers that follow each other without any order.
func Following(x uint64) uint64 { return x*6364136223846793005 + 1442695040888963407 }
