package x86

import (
	"bytes"
	"strings"
	"testing"
)

// A small loop takes no more lines of the cache than it has to, also where a jump ahead of it turns out to
// be a long one. What is ahead of it is run, so it consists of what does nothing.
func TestLoopsBeginAtAMultiple(t *testing.T) {
	for n := range 70 {
		for _, behind := range []int{0, 90, 200} {
			a := &asm{labels: map[string]place{}}
			a.B("end")
			a.bytes(bytes.Repeat([]byte{0xF4}, n)...)
			a.Loop(12, false)
			a.Label("loop")
			a.bytes(bytes.Repeat([]byte{0xC3}, behind)...)
			a.Label("end")
			code, _, err := a.Finish()
			if err != nil {
				t.Fatal(err)
			}
			at := bytes.LastIndexByte(code[:len(code)-behind], 0xF4) + 1
			room := string(code[max(at, 2) : len(code)-behind])
			if (len(code)-behind)%64 > 4 || len(room) > 63+3 {
				t.Errorf("%d and %d: it begins at %d", n, behind, len(code)-behind)
			}
			for n > 0 && room != "" {
				i := len(idle) - 1
				for ; i >= 0 && !strings.HasPrefix(room, idle[i]); i-- {
				}
				if i < 0 {
					t.Fatalf("%d and %d: % x is run ahead of the loop", n, behind, room)
				}
				room = room[len(idle[i]):]
			}
		}
	}
}

// No jump of a small loop crosses or ends at a multiple of 32 bytes together with the
// compare ahead of it, wherever the loop begins, if there is a place where none does.
func TestJumpsOfLoopsStayInTheirLines(t *testing.T) {
	const compare, jump = 4, 2
	for n := range 70 {
		a := &asm{labels: map[string]place{}}
		a.bytes(bytes.Repeat([]byte{0xF4}, n)...)
		a.Loop(8, false)
		a.Label("loop")
		var jumps []int // how far behind the beginning
		for _, ahead := range []int{11, 13} {
			a.bytes(bytes.Repeat([]byte{0xC3}, ahead+compare)...)
			a.gaps = append(a.gaps, gap{at: len(a.code), form: 'c', cc: 0x4, label: "loop"})
			jumps = append(jumps, len(a.code)-n+jump*len(jumps))
		}
		code, _, err := a.Finish()
		if err != nil {
			t.Fatal(err)
		}
		begin := bytes.IndexByte(code, 0xC3)
		for _, j := range jumps {
			if from, to := begin+j-compare, begin+j+jump; from/32 != to/32 {
				t.Errorf("behind %d bytes a jump is at %d to %d", n, from, to)
			}
		}
	}
}
