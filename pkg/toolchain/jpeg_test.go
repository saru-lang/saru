package toolchain

import (
	"bytes"
	"encoding/binary"
	pixels "image"
	"image/color"
	"image/draw"
	"image/jpeg"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

const jpegs = `use std::encoding::binary
use std::image
use std::image::jpeg

# Each file of the input is read, and what it shows is written again.
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut at = 0
    while at + 4 <= len(s):
        invariant 0 <= at <= len(s)
        decreases len(s) - at
        n = binary.readBig(s, at, 4)
        if n < 0 or n > len(s) - at - 4:
            return out
        match jpeg.decode(s[at + 4:at + 4 + n], 10000000):
            case Err(_):
                out.append("bad")
            case Ok(p):
                out.append("ok ")
                out.append(p.pixels)
                if 0 < p.width and p.width < 65536 and 0 < p.height and p.height < 65536:
                    again = jpeg.encode(p, 90)
                    out.append(binary.toBig64(len(again), 4))
                    out.append(again)
        at += 4 + n
    return out
`

// apart gives how far the colors of two pictures are from each other, at most
// and on average.
func apart(a, b *pixels.NRGBA) (most int, mean float64) {
	for i := range a.Pix {
		d := int(math.Abs(float64(a.Pix[i]) - float64(b.Pix[i])))
		most, mean = max(most, d), mean+float64(d)
	}
	return most, mean / float64(len(a.Pix))
}

// Photographs look as they do in Go, and Go reads those that are written, which
// are as near to the picture as its own.
func TestPhotographs(t *testing.T) {
	t.Parallel()
	flat := func(p pixels.Image) *pixels.NRGBA {
		out := pixels.NewNRGBA(p.Bounds())
		draw.Draw(out, out.Rect, p, p.Bounds().Min, draw.Src)
		return out
	}
	var data []byte
	var files [][]byte
	for _, size := range [][2]int{{1, 1}, {17, 9}, {64, 48}, {203, 101}} {
		colors, grays := pixels.NewNRGBA(pixels.Rect(0, 0, size[0], size[1])), pixels.NewGray(pixels.Rect(0, 0, size[0], size[1]))
		for y := range size[1] {
			for x := range size[0] {
				wave := 127 + 120*math.Sin(float64(x)/9)*math.Cos(float64(y)/7)
				colors.Set(x, y, color.NRGBA{uint8(wave), uint8(x * 255 / size[0]), uint8(y * 255 / size[1]), 255})
				grays.Set(x, y, color.Gray{uint8(wave)})
			}
		}
		for _, p := range []pixels.Image{colors, grays} {
			for _, quality := range []int{1, 50, 95, 100} {
				var b bytes.Buffer
				if err := jpeg.Encode(&b, p, &jpeg.Options{Quality: quality}); err != nil {
					t.Fatal(err)
				}
				files = append(files, b.Bytes())
				data = append(binary.BigEndian.AppendUint32(data, uint32(b.Len())), b.Bytes()...)
			}
		}
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, data, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(program(t, jpegs, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file).Output()
	if err != nil {
		t.Fatal(err)
	}
	for k, f := range files {
		p, err := jpeg.Decode(bytes.NewReader(f))
		if err != nil {
			t.Fatal(err)
		}
		want := flat(p)
		if !bytes.HasPrefix(out, []byte("ok ")) || len(out) < 7+len(want.Pix) {
			t.Fatalf("file %d is not read", k)
		}
		got := pixels.NewNRGBA(want.Rect)
		copy(got.Pix, out[3:])
		if most, mean := apart(got, want); most > 3 || mean > 0.1 {
			t.Errorf("file %d: %d apart, %f on average", k, most, mean)
		}
		out = out[3+len(want.Pix):]
		n := binary.BigEndian.Uint32(out)
		mine, err := jpeg.Decode(bytes.NewReader(out[4 : 4+n]))
		if err != nil {
			t.Fatalf("Go cannot read file %d: %v", k, err)
		}
		out = out[4+n:]
		var b bytes.Buffer
		if err := jpeg.Encode(&b, got, &jpeg.Options{Quality: 90}); err != nil {
			t.Fatal(err)
		}
		theirs, err := jpeg.Decode(&b)
		if err != nil {
			t.Fatal(err)
		}
		_, a := apart(flat(mine), got)
		if _, b := apart(flat(theirs), got); a > 1.1*b+0.05 {
			t.Errorf("file %d: what is written is %f off on average, and what Go writes %f", k, a, b)
		}
	}
}
