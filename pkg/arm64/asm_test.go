package arm64

import (
	"slices"
	"testing"
)

// Two loads or stores of neighbors become one instruction, whose words are those that
// llvm-mc writes. They stay two where one of them would do something else then.
func TestPairs(t *testing.T) {
	for _, c := range []struct {
		name  string
		write func(a *asm)
		want  []uint32
	}{
		{"ldp x1, x2, [x0, #16]", func(a *asm) { a.Ldr(1, 0, 2); a.Ldr(2, 0, 3) }, []uint32{0xA9410801}},
		{"ldp x2, x1, [x0]", func(a *asm) { a.Ldr(1, 0, 1); a.Ldr(2, 0, 0) }, []uint32{0xA9400402}},
		{"stp x1, x1, [sp, #504]", func(a *asm) { a.Str(1, sp, 63); a.Str(1, sp, 64) }, []uint32{0xA91F87E1}},
		{"ldp x3, x0, [x0]", func(a *asm) { a.Ldr(3, 0, 0); a.Ldr(0, 0, 1) }, []uint32{0xA9400003}},
		{"stp d1, d2, [x3]", func(a *asm) { a.Str(vector+1, 3, 0); a.Str(vector+2, 3, 1) }, []uint32{0x6D000861}},
		{"ldp q1, q2, [x3, #32]", func(a *asm) { a.imm12(0x3DC00000, 1, 3, 2); a.imm12(0x3DC00000, 2, 3, 3) }, []uint32{0xAD410861}},
		{"ldp w1, w2, [x3, #4]", func(a *asm) { a.imm12(0xB9400000, 1, 3, 1); a.imm12(0xB9400000, 2, 3, 2) }, []uint32{0x29408861}},
		{"the first takes the address away", func(a *asm) { a.Ldr(0, 0, 0); a.Ldr(1, 0, 1) }, []uint32{0xF9400000, 0xF9400401}},
		{"both to one register", func(a *asm) { a.Ldr(1, 0, 0); a.Ldr(1, 0, 1) }, []uint32{0xF9400001, 0xF9400401}},
		{"too far away", func(a *asm) { a.Ldr(1, 0, 64); a.Ldr(2, 0, 65) }, []uint32{0xF9410001, 0xF9410402}},
		{"no neighbors", func(a *asm) { a.Ldr(1, 0, 0); a.Ldr(2, 0, 2) }, []uint32{0xF9400001, 0xF9400802}},
		{"other addresses", func(a *asm) { a.Ldr(1, 0, 0); a.Ldr(2, 3, 1) }, []uint32{0xF9400001, 0xF9400462}},
		{"a load and a store", func(a *asm) { a.Ldr(1, 0, 0); a.Str(2, 0, 1) }, []uint32{0xF9400001, 0xF9000402}},
		{"a jump may come between", func(a *asm) { a.Ldr(1, 0, 0); a.Label("here"); a.Ldr(2, 0, 1) }, []uint32{0xF9400001, 0xF9400402}},
		{"three", func(a *asm) { a.Ldr(1, 0, 0); a.Ldr(2, 0, 1); a.Ldr(3, 0, 2) }, []uint32{0xA9400801, 0xF9400803}},
	} {
		a := &asm{labels: map[string]int{}}
		c.write(a)
		if !slices.Equal(a.code, c.want) {
			t.Errorf("%s: got %08X, not %08X", c.name, a.code, c.want)
		}
	}
}

// A loop as long as a line of the cache begins with one, wherever the program does, and what is
// ahead of it does nothing.
// A loop that begins again and again gets only filling that needs no jump.
func TestLoopsWithinOthersGetNoJump(t *testing.T) {
	for n := range 16 {
		a := &asm{labels: map[string]int{}}
		for range n {
			a.Ret()
		}
		a.Loop(16, true)
		want := (16 - n) % 16
		if want > 4 {
			want = 0
		}
		if got := len(a.code) - n; got != want {
			t.Errorf("behind %d instructions it gets %d, not %d", n, got, want)
		}
	}
}

func TestLoopsBeginAtAMultiple(t *testing.T) {
	for _, linux := range []bool{false, true} {
		for n := range 20 {
			a := &asm{labels: map[string]int{}, linux: linux}
			for range n {
				a.Ret()
			}
			a.Loop(16, false)
			if at := a.begins() + len(a.code); at%16 != 0 || len(a.code) > n+15 {
				t.Errorf("behind %d instructions it begins %d further", n, len(a.code)-n)
			}
			for i, w := range a.code[n:] {
				if w != 0xD503201F && (i > 0 || w != 0x14000000|uint32(len(a.code)-n)) {
					t.Errorf("%08x is no nop, and no jump to the loop", w)
				}
			}
		}
	}
}
