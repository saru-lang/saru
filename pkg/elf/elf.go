// Package elf writes Linux executables without a system linker.
package elf

import (
	"bytes"
	"encoding/binary"
)

const (
	base   = 0x400000
	page   = 0x10000 // the largest that Linux has on any processor
	header = 64 + 2*56
)

// Machine is the number of a processor.
type Machine uint16

const (
	X86   Machine = 62
	ARM64 Machine = 183
)

// Address says where in memory the code of a program begins.
func Address(machine Machine) uint64 { return base + uint64(start(machine)) }

func start(machine Machine) int {
	if machine == X86 {
		return (header + 31) &^ 31 // the code has places that are multiples of 32
	}
	return header
}

// Executable wraps position-independent code that begins at its entry.
func Executable(code []byte, machine Machine) []byte {
	start := start(machine)
	var b bytes.Buffer
	put := func(vs ...any) {
		for _, v := range vs {
			_ = binary.Write(&b, binary.LittleEndian, v)
		}
	}
	size := uint64(start + len(code))
	b.WriteString("\x7fELF\x02\x01\x01")
	b.Write(make([]byte, 9))
	// An executable: its entry, its program headers, no sections.
	put(uint16(2), uint16(machine), uint32(1), uint64(base+start), uint64(64), uint64(0))
	put(uint32(0), uint16(64), uint16(56), uint16(2), uint16(0), uint16(0), uint16(0))
	// The file itself, to read and to run.
	put(uint32(1), uint32(5), uint64(0), uint64(base), uint64(base), size, size, uint64(page))
	// A stack that holds no code.
	put(uint32(0x6474E551), uint32(6), uint64(0), uint64(0), uint64(0), uint64(0), uint64(0), uint64(16))
	b.Write(make([]byte, start-header))
	b.Write(code)
	return b.Bytes()
}
