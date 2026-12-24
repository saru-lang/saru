package native

import (
	"encoding/binary"
	"strings"
)

// Ramp gives n bytes that begin with from and grow by step.
func Ramp(from, step, n int) string {
	var b strings.Builder
	for i := range n {
		b.WriteByte(byte(from + i*step))
	}
	return b.String()
}

// Repunits are the numbers 0, 1, 11, 111 and so on.
var Repunits = func() string {
	var b []byte
	n := uint64(0)
	for range 17 {
		b = binary.LittleEndian.AppendUint64(b, n)
		n = n*10 + 1
	}
	return string(b)
}()

// What a number of up to sixteen digits needs, which ends where its bytes do.
// With n of them, the sixteen bytes from n on either keep the last n of a
// register or say how to move its first n to its end.
var (
	LastOnes = Ramp(0, 0, 16) + Ramp(255, 0, 16)
	MovedUp  = Ramp(128, 0, 16) + Ramp(0, 1, 16)
)

// The same from the other side: sixteen bytes from 16-n on keep the first n of a
// register, or say how to move its last n to its start.
var (
	FirstOnes = Ramp(255, 0, 16) + Ramp(0, 0, 16)
	MovedDown = Ramp(0, 1, 16) + Ramp(128, 0, 16)
)
