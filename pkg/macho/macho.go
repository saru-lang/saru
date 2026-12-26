// Package macho writes signed macOS executables without a system linker.
package macho

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"slices"
)

const (
	page     = 0x4000
	hashPage = 0x1000
	base     = 0x100000000
	ident    = "a.out"
)

type command struct{ bytes.Buffer }

func (c *command) u32(vs ...uint32) {
	for _, v := range vs {
		_ = binary.Write(c, binary.LittleEndian, v)
	}
}

func (c *command) u64(vs ...uint64) {
	for _, v := range vs {
		_ = binary.Write(c, binary.LittleEndian, v)
	}
}

func (c *command) name(s string, size int) {
	b := make([]byte, size)
	copy(b, s)
	c.Write(b)
}

func finish(id uint32, body *command) []byte {
	for body.Len()%8 != 0 {
		body.WriteByte(0)
	}
	var c command
	c.u32(id, uint32(body.Len()+8))
	c.Write(body.Bytes())
	return c.Bytes()
}

func segment(name string, addr, size, off, fsize uint64, prot uint32, sections ...[]byte) []byte {
	var c command
	c.name(name, 16)
	c.u64(addr, size, off, fsize)
	c.u32(prot, prot, uint32(len(sections)), 0)
	for _, s := range sections {
		c.Write(s)
	}
	return finish(0x19, &c)
}

func path(id uint32, fields []uint32, s string) []byte {
	var c command
	c.u32(uint32(12 + 4*len(fields)))
	c.u32(fields...)
	c.WriteString(s + "\x00")
	return finish(id, &c)
}

func words(id uint32, vs ...uint32) []byte {
	var c command
	c.u32(vs...)
	return finish(id, &c)
}

func align(n, to int) int { return (n + to - 1) / to * to }

const codeAt = 0x1000

// Data says how far behind its start a program of size bytes finds the
// addresses of the functions that it needs.
func Data(size int) int { return align(codeAt+size, page) - codeAt }

// Addresses says how many bytes these take. The data of a program follows them.
func Addresses(needs []Need) int { return 8 * len(needs) }

// rebases tells the loader which words of the third segment are addresses, to which
// it adds how far the program is from where it was made for.
func rebases(at []int) []byte {
	var b command
	b.WriteByte(0x11) // as pointers
	for _, n := range at {
		b.WriteByte(0x22) // from the start of segment 2
		b.Write(binary.AppendUvarint(nil, uint64(n)))
		b.WriteByte(0x51)
	}
	b.WriteByte(0)
	b.Write(make([]byte, align(b.Len(), 16)-b.Len()))
	return b.Bytes()
}

// Need is a function of a dynamic library, which is that of the system if it has
// no path.
type Need struct{ Library, Symbol string }

const system = "/usr/lib/libSystem.B.dylib"

func (n Need) library() string {
	if n.Library == "" {
		return system
	}
	return n.Library
}

// libraries lists those that a program loads. Every program loads the system's.
func libraries(needs []Need) []string {
	all := []string{system}
	for _, n := range needs {
		if !slices.Contains(all, n.library()) {
			all = append(all, n.library())
		}
	}
	return all
}

// binds tells the loader to put the addresses of functions in the third segment,
// one after the other.
func binds(needs []Need, from []string) []byte {
	var b command
	b.Write([]byte{0x51, 0x72, 0}) // as pointers, from the start of segment 2
	for _, n := range needs {
		b.WriteByte(0x20) // the number of the library, from 1 on
		b.Write(binary.AppendUvarint(nil, uint64(slices.Index(from, n.library())+1)))
		b.WriteByte(0x40)
		b.WriteString(n.Symbol + "\x00\x90")
	}
	b.WriteByte(0)
	b.Write(make([]byte, align(b.Len(), 16)-b.Len()))
	return b.Bytes()
}

// Executable wraps position-independent code whose first instruction is the
// entry point, with the functions it needs of dynamic libraries. Behind their
// addresses comes data, where the words at places count from its start.
func Executable(code []byte, needs []Need, held []byte, places []int) []byte {
	from := libraries(needs)
	textSize := align(codeAt+len(code), page)
	var data [][]byte
	var linked []byte
	loader := make([]uint32, 10)
	end := textSize
	segmented := make([]byte, Addresses(needs), align(Addresses(needs)+len(held), page))
	if segmented = append(segmented, held...); len(segmented) > 0 {
		size := cap(segmented)
		data = [][]byte{segment("__DATA", uint64(base+textSize), uint64(size), uint64(textSize), uint64(size), 3)}
		end += size
	}
	if len(needs) > 0 {
		linked = binds(needs, from)
		loader[2], loader[3] = uint32(end), uint32(len(linked))
	}
	if len(places) > 0 {
		at := make([]int, len(places))
		for i, n := range places {
			at[i] = Addresses(needs) + n
			word := segmented[at[i]:]
			binary.LittleEndian.PutUint64(word, base+uint64(textSize+Addresses(needs))+binary.LittleEndian.Uint64(word))
		}
		moves := rebases(at)
		loader[0], loader[1] = uint32(end+len(linked)), uint32(len(moves))
		linked = append(linked, moves...)
	}
	signed := end + len(linked)
	slots := align(signed, hashPage) / hashPage
	sigSize := align(20+88+len(ident)+1+32*slots, 16)

	var section command
	section.name("__text", 16)
	section.name("__TEXT", 16)
	section.u64(base+codeAt, uint64(len(code)))
	section.u32(codeAt, 2, 0, 0, 0x80000400, 0, 0, 0)

	id := sha256.Sum256(code)
	id[6], id[8] = id[6]&0x0F|0x50, id[8]&0x3F|0x80
	var uuid, entry command
	uuid.Write(id[:16])
	entry.u64(codeAt, 0)

	cmds := slices.Concat([][]byte{
		segment("__PAGEZERO", 0, base, 0, 0, 0),
		segment("__TEXT", base, uint64(textSize), 0, uint64(textSize), 5, section.Bytes()),
	}, data, [][]byte{
		segment("__LINKEDIT", uint64(base+end), uint64(align(len(linked)+sigSize, page)), uint64(end), uint64(len(linked)+sigSize), 1),
		words(0x80000022, loader...),
		words(0x2, uint32(end), 0, uint32(end), 0),
		words(0xB, make([]uint32, 18)...),
		path(0xE, nil, "/usr/lib/dyld"),
		finish(0x1B, &uuid),
		words(0x32, 1, 11<<16, 11<<16, 0),
		finish(0x80000028, &entry),
	})
	for _, l := range from {
		cmds = append(cmds, path(0xC, []uint32{2, 0x10000, 0x10000}, l))
	}
	cmds = append(cmds, words(0x1D, uint32(signed), uint32(sigSize)))
	size := 0
	for _, c := range cmds {
		size += len(c)
	}
	var out command
	out.u32(0xFEEDFACF, 0x0100000C, 0, 2, uint32(len(cmds)), uint32(size), 0x200085, 0)
	for _, c := range cmds {
		out.Write(c)
	}
	out.Write(make([]byte, codeAt-out.Len()))
	out.Write(code)
	out.Write(make([]byte, textSize-out.Len()))
	out.Write(segmented)
	out.Write(make([]byte, end-out.Len()))
	out.Write(linked)
	return append(out.Bytes(), signature(out.Bytes(), sigSize)...)
}

func signature(file []byte, size int) []byte {
	slots := align(len(file), hashPage) / hashPage
	hashes := 88 + len(ident) + 1
	var b bytes.Buffer
	be := func(vs ...uint32) {
		for _, v := range vs {
			_ = binary.Write(&b, binary.BigEndian, v)
		}
	}
	total := hashes + 32*slots
	be(0xFADE0CC0, uint32(20+total), 1, 0, 20)
	be(0xFADE0C02, uint32(total), 0x20400, 0x20002, uint32(hashes), 88, 0, uint32(slots), uint32(len(file)))
	b.Write([]byte{32, 2, 0, 12})
	be(0, 0, 0, 0, 0, 0)
	_ = binary.Write(&b, binary.BigEndian, []uint64{0, uint64(len(file)), 1})
	b.WriteString(ident + "\x00")
	for at := 0; at < len(file); at += hashPage {
		h := sha256.Sum256(file[at:min(at+hashPage, len(file))])
		b.Write(h[:])
	}
	b.Write(make([]byte, size-b.Len()))
	return b.Bytes()
}
