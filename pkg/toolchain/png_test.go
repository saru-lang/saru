package toolchain

import (
	"bytes"
	"compress/zlib"
	"encoding/binary"
	"hash/crc32"
	pixels "image"
	"image/color"
	"image/draw"
	"image/png"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

const pngs = `use std::image::png
use std::encoding::binary

# Each file of the input is read and written again.
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut at = 0
    while at + 4 <= len(s):
        invariant 0 <= at <= len(s)
        decreases len(s) - at
        n = binary.readBig(s, at, 4)
        if n < 0 or n > len(s) - at - 4 or len(s) >= 0x1000000000000:
            return out
        match png.decode(s[at + 4:at + 4 + n], 10000000):
            case Err(_):
                out.append("bad ")
            case Ok(p):
                if p.width <= 0 or p.height <= 0 or p.width >= 5000 or p.height >= 5000:
                    return out
                again = png.encode(p)
                out.append("ok  ")
                out.append(p.pixels)
                out.push(len(again) >> 24 & 255)
                out.push(len(again) >> 16 & 255)
                out.push(len(again) >> 8 & 255)
                out.push(len(again) & 255)
                out.append(again)
        at += 4 + n
    return out
`

// kindsOf gives a picture of each kind that Go writes as another kind of file.
func kindsOf(r *rand.Rand, w, h int) []pixels.Image {
	all := pixels.Rect(0, 0, w, h)
	gray, gray16 := pixels.NewGray(all), pixels.NewGray16(all)
	full, full16 := pixels.NewNRGBA(all), pixels.NewNRGBA64(all)
	solid, solid16 := pixels.NewNRGBA(all), pixels.NewNRGBA64(all)
	out := []pixels.Image{gray, gray16, full, full16, solid, solid16}
	for _, p := range [][]byte{gray.Pix, gray16.Pix, full.Pix, full16.Pix, solid.Pix, solid16.Pix} {
		for i := range p {
			if p[i] = byte(r.Uint32()); i >= 8 && r.IntN(4) > 0 {
				p[i] = p[i-8]
			}
		}
	}
	for i := 3; i < len(solid.Pix); i += 4 {
		solid.Pix[i] = 255
	}
	for i := 6; i < len(solid16.Pix); i += 8 {
		solid16.Pix[i], solid16.Pix[i+1] = 255, 255
	}
	for _, n := range []int{2, 4, 16, 256} { // 1, 2, 4 and 8 bits
		colors := color.Palette{color.NRGBA{1, 2, 3, 0}, color.NRGBA{4, 5, 6, 77}}
		for len(colors) < n {
			colors = append(colors, color.NRGBA{uint8(r.Uint32()), uint8(r.Uint32()), uint8(r.Uint32()), 255})
		}
		p := pixels.NewPaletted(all, colors)
		for i := range p.Pix {
			p.Pix[i] = uint8(r.IntN(n))
		}
		out = append(out, p)
	}
	return out
}

// plain gives the 8 bits of each part, the upper ones where there are 16.
func plain(p pixels.Image) []byte {
	if p, ok := p.(*pixels.NRGBA64); ok {
		out := make([]byte, 0, len(p.Pix)/2)
		for i := 0; i < len(p.Pix); i += 2 {
			out = append(out, p.Pix[i])
		}
		return out
	}
	if p, ok := p.(*pixels.NRGBA); ok {
		return p.Pix
	}
	if p, ok := p.(*pixels.Paletted); ok {
		var out []byte
		for _, i := range p.Pix {
			c := p.Palette[i].(color.NRGBA)
			out = append(out, c.R, c.G, c.B, c.A)
		}
		return out
	}
	out := pixels.NewNRGBA(p.Bounds())
	draw.Draw(out, p.Bounds(), p, pixels.Point{}, draw.Src)
	return out.Pix
}

// laced writes a picture so that a rough one comes first, which Go only reads.
func laced(p *pixels.NRGBA) []byte {
	var raw, out bytes.Buffer
	w, h := p.Rect.Dx(), p.Rect.Dy()
	for _, k := range [][4]int{{0, 0, 8, 8}, {4, 0, 8, 8}, {0, 4, 4, 8}, {2, 0, 4, 4}, {0, 2, 2, 4}, {1, 0, 2, 2}, {0, 1, 1, 2}} {
		for y := k[1]; y < h && k[0] < w; y += k[3] {
			raw.WriteByte(0)
			for x := k[0]; x < w; x += k[2] {
				raw.Write(p.Pix[p.PixOffset(x, y):][:4])
			}
		}
	}
	part := func(name string, data []byte) {
		all := append([]byte(name), data...)
		out.Write(binary.BigEndian.AppendUint32(nil, uint32(len(data))))
		out.Write(binary.BigEndian.AppendUint32(all, crc32.ChecksumIEEE(all)))
	}
	out.WriteString("\x89PNG\r\n\x1a\n")
	head := binary.BigEndian.AppendUint32(binary.BigEndian.AppendUint32(nil, uint32(w)), uint32(h))
	part("IHDR", append(head, 8, 6, 0, 0, 1))
	var packed bytes.Buffer
	z := zlib.NewWriter(&packed)
	z.Write(raw.Bytes())
	z.Close()
	part("IDAT", packed.Bytes())
	part("IEND", nil)
	return out.Bytes()
}

// Pictures from Go are read as they are, and it reads what is written.
func TestPicturesAsFiles(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(11, 12))
	var data []byte
	var wants [][]byte
	add := func(file, want []byte) {
		data = append(binary.BigEndian.AppendUint32(data, uint32(len(file))), file...)
		wants = append(wants, want)
	}
	for k := range 24 {
		for _, p := range kindsOf(r, 1+r.IntN(50), 1+r.IntN(40)) {
			var b bytes.Buffer
			levels := []png.CompressionLevel{png.DefaultCompression, png.NoCompression, png.BestSpeed, png.BestCompression}
			if err := (&png.Encoder{CompressionLevel: levels[k%4]}).Encode(&b, p); err != nil {
				t.Fatal(err)
			}
			add(b.Bytes(), plain(p))
			if p, ok := p.(*pixels.NRGBA); ok {
				if seen, err := png.Decode(bytes.NewReader(laced(p))); err != nil || !bytes.Equal(plain(seen), p.Pix) {
					t.Fatalf("the test writes a wrong picture: %v", err)
				}
				add(laced(p), p.Pix)
			}
			if k == 0 {
				broken := bytes.Clone(b.Bytes())
				broken[len(broken)-20] ^= 1
				add(broken, nil)
				add(b.Bytes()[:b.Len()-13], nil)
			}
		}
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, data, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(program(t, pngs, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file).Output()
	if err != nil {
		t.Fatal(err)
	}
	for k, want := range wants {
		head := "ok  "
		if want == nil {
			head = "bad "
		}
		if !bytes.HasPrefix(out, append([]byte(head), want...)) {
			t.Fatalf("picture %d is read as another one", k)
		}
		if out = out[4+len(want):]; want == nil {
			continue
		}
		n := binary.BigEndian.Uint32(out)
		again, err := png.Decode(bytes.NewReader(out[4 : 4+n]))
		if err != nil {
			t.Fatalf("Go cannot read picture %d: %v", k, err)
		}
		got := pixels.NewNRGBA(again.Bounds())
		if p, ok := again.(*pixels.NRGBA); ok {
			got = p
		} else {
			draw.Draw(got, got.Rect, again, pixels.Point{}, draw.Src)
		}
		if !bytes.Equal(got.Pix, want) {
			t.Fatalf("picture %d is written as another one", k)
		}
		out = out[4+n:]
	}
	if len(out) > 0 {
		t.Fatalf("%d bytes too many", len(out))
	}
}
