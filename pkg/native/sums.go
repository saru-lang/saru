package native

import "encoding/binary"

// Folding has the numbers by which products of polynomials shorten data without
// a change of what a division by poly leaves, which has the lowest bit for the
// highest power, as the data has. The first two move 16 bytes 64 bytes further,
// the next two 16 bytes, and one moves 4 bytes 8 further. The last two are for
// the division of the 8 bytes that remain: poly with its highest power, and what
// a division of a power of X by it gives.
func Folding(poly uint32) [7]uint64 {
	power := func(n int) uint64 { // of X, after the division
		r := uint32(1 << 31)
		for range n {
			r = r>>1 ^ poly*(r&1)
		}
		return uint64(r) << 1
	}
	var quotient uint64
	r := uint32(0)
	for i := range 65 { // the bits of X**64
		in := uint32(0)
		if i == 0 {
			in = 1
		}
		out := r & 1
		r = r>>1 ^ poly*out
		r ^= in << 31
		if i >= 32 {
			quotient |= uint64(out) << (i - 32)
		}
	}
	return [7]uint64{power(4*128 + 32), power(4*128 - 32), power(128 + 32), power(128 - 32), power(64), uint64(poly)<<1 | 1, quotient}
}

// Foldings are such numbers as the code of a processor reads them, 16 bytes
// each, for the polynomial of gzip and 128 bytes behind it for that of iSCSI,
// whose bit 3 is set. The fourth number is there twice, as each of a pair and
// alone, and the last 16 bytes choose the first 4 of each 8.
func Foldings() string {
	var b []byte
	for _, poly := range []uint32{0xedb88320, 0x82f63b78} {
		k := Folding(poly)
		for _, n := range []uint64{k[0], k[1], k[2], k[3], k[3], 0, k[4], 0, k[5], 0, k[6], 0, 0xFFFFFFFF, 0xFFFFFFFF, 0, 0} {
			b = binary.LittleEndian.AppendUint64(b, n)
		}
	}
	return string(b)
}
