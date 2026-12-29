package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"maps"
	"slices"
)

func encode(b []byte) uint64 {
	s := hex.EncodeToString(b)
	sum := uint64(len(s))
	for i := 0; i < len(s); i += 97 {
		sum = fold(sum, uint64(s[i]))
	}
	return sum
}

func decode(s string) uint64 {
	b, err := hex.DecodeString(s)
	if err != nil {
		panic(err)
	}
	sum := uint64(len(b))
	for _, c := range b {
		sum += uint64(c)
	}
	return sum
}

func parseJSON(b []byte) uint64 {
	d := json.NewDecoder(bytes.NewReader(b))
	d.UseNumber()
	var v any
	if err := d.Decode(&v); err != nil {
		panic(err)
	}
	return foldJSON(0, v)
}

// foldJSON goes through the members of an object by the order of their names, which is also
// that in the text.
func foldJSON(sum uint64, v any) uint64 {
	switch v := v.(type) {
	case nil:
		return fold(sum, 0x11)
	case bool:
		if v {
			return fold(sum, 0x22)
		}
		return fold(sum, 0x33)
	case json.Number:
		return fold(sum, 0x44+uint64(len(v)))
	case string:
		return fold(sum, 0x55+uint64(len(v)))
	case []any:
		sum = fold(sum, 0x66+uint64(len(v)))
		for _, item := range v {
			sum = foldJSON(sum, item)
		}
	case map[string]any:
		sum = fold(sum, 0x77+uint64(len(v)))
		for _, name := range slices.Sorted(maps.Keys(v)) {
			sum = foldJSON(fold(sum, 0x88+uint64(len(name))), v[name])
		}
	}
	return sum
}

func makeJSON(n int) []byte {
	out := []byte("[")
	for i := range uint64(n) {
		if i > 0 {
			out = append(out, ',')
		}
		out = fmt.Appendf(out, `{"id":%d,"name":"user%d","ok":%t,"v":%d}`,
			mix(i)%1_000_000, mix(i+1)%10_000, mix(i+2)&1 == 0, mix(i+3)%100_000_000)
	}
	return append(out, ']')
}

type record struct {
	tag     byte
	a, b, c uint64
	at      uint32
	size    uint8
}

func wire(records []record, data []byte) uint64 {
	out := make([]byte, 0, 20*len(records))
	for _, r := range records {
		out = append(out, r.tag)
		out = binary.AppendUvarint(out, r.a)
		out = binary.AppendUvarint(out, r.b)
		out = binary.AppendUvarint(out, r.c)
		out = binary.AppendUvarint(out, uint64(r.size))
		out = append(out, data[r.at:r.at+uint32(r.size)]...)
	}
	sum := fold(offset, uint64(len(out)))
	at := 0
	next := func() uint64 {
		x, n := binary.Uvarint(out[at:])
		if n <= 0 {
			panic("no varint")
		}
		at += n
		return x
	}
	for range records {
		tag := uint64(out[at])
		at++
		a, b, c := next(), next(), next()
		size := int(next())
		var ends uint64
		if size > 0 {
			ends = uint64(out[at]) ^ uint64(out[at+size-1])<<8
		}
		at += size
		sum = fold(sum, tag^a^b^c^uint64(size)<<16^ends)
	}
	return fold(sum, uint64(at))
}

func makeBatch(n int) ([]record, []byte) {
	records := make([]record, 0, n)
	var data []byte
	for i := range uint64(n) {
		h0, h1, h2 := mix(3*i), mix(3*i+1), mix(3*i+2)
		size := h0 >> 56 & 15
		records = append(records, record{byte(h0 & 31), skewed(h0), skewed(h1), skewed(h2), uint32(len(data)), uint8(size)})
		for k := range size {
			data = append(data, byte(h2>>(k&7*8)^k))
		}
	}
	return records, data
}

func skewed(h uint64) uint64 {
	switch p := h % 100; {
	case p < 50:
		return h & 0x7f
	case p < 75:
		return 0x80 + h>>8&0x3f7f
	case p < 90:
		return 0x4000 + h>>8&0x0fff_ffff
	}
	return h & 0x00ff_ffff_ffff_ffff
}

func hash(b []byte) uint64 {
	h := sha256.Sum256(b)
	sum := uint64(offset)
	for i := range 4 {
		sum = fold(sum, binary.LittleEndian.Uint64(h[8*i:]))
	}
	return sum
}
