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
