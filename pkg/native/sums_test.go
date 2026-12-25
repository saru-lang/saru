package native

import "testing"

// The numbers that others use for the polynomial of gzip.
func TestFolding(t *testing.T) {
	want := [7]uint64{0x154442bd4, 0x1c6e41596, 0x1751997d0, 0x0ccaa009e, 0x163cd6124, 0x1db710641, 0x1f7011641}
	if got := Folding(0xedb88320); got != want {
		t.Errorf("got %x, which should be %x", got, want)
	}
}
