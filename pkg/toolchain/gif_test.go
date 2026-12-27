package toolchain

import (
	"bytes"
	"encoding/binary"
	pixels "image"
	"image/color"
	"image/draw"
	"image/gif"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

const gifs = `use std::image
use std::image::gif
use std::encoding::binary
use std::time

# Each file of the input is read and written again: first all pictures as they
# are, with their times, and then the new file.
impl f(s: bytes) -> bytes:
    mut out: bytes = []
    mut at = 0
    while at + 4 <= len(s):
        invariant 0 <= at <= len(s)
        decreases len(s) - at
        n = binary.readBig(s, at, 4)
        if n < 0 or n > len(s) - at - 4:
            return out
        match gif.decode(s[at + 4:at + 4 + n], 10000000):
            case Err(_):
                out.append("bad")
            case Ok(film):
                out.append("ok ")
                out.push(film.repeats & 255)
                out.push(len(film.frames) & 255)
                for i in range(len(film.frames)):
                    out.push(film.frames[i].duration // (10 * time.millisecond) & 255)
                    out.append(film.frames[i].picture.pixels)
                if film.isValid():
                    again = film.encode()
                    out.push(len(again) >> 24 & 255)
                    out.push(len(again) >> 16 & 255)
                    out.push(len(again) >> 8 & 255)
                    out.push(len(again) & 255)
                    out.append(again)
        at += 4 + n
    return out
`

// seenOf gives what a film shows, one whole picture after the other.
func seenOf(g *gif.GIF) (out []*pixels.NRGBA) {
	all := pixels.Rect(0, 0, g.Config.Width, g.Config.Height)
	now := pixels.NewNRGBA(all)
	for i, p := range g.Image {
		before := pixels.NewNRGBA(all)
		copy(before.Pix, now.Pix)
		draw.Draw(now, p.Rect, p, p.Rect.Min, draw.Over)
		shown := pixels.NewNRGBA(all)
		copy(shown.Pix, now.Pix)
		out = append(out, shown)
		switch g.Disposal[i] {
		case gif.DisposalBackground:
			draw.Draw(now, p.Rect, pixels.Transparent, pixels.Point{}, draw.Src)
		case gif.DisposalPrevious:
			now = before
		}
	}
	return out
}

// Films from Go are seen as Go sees them, and it reads what is written.
func TestFilms(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(9, 10))
	var data []byte
	var films []*gif.GIF
	for k := range 60 {
		w, h := 1+r.IntN(40), 1+r.IntN(30)
		g := &gif.GIF{Config: pixels.Config{Width: w, Height: h}, LoopCount: k%4 - 1}
		colors := color.Palette{color.NRGBA{}}
		for range 1 + r.IntN(255) {
			colors = append(colors, color.NRGBA{uint8(r.Uint32()), uint8(r.Uint32()), uint8(r.Uint32()), 255})
		}
		for range 1 + r.IntN(4) {
			x, y := r.IntN(w), r.IntN(h)
			p := pixels.NewPaletted(pixels.Rect(x, y, x+1+r.IntN(w-x), y+1+r.IntN(h-y)), colors)
			for i := range p.Pix {
				if p.Pix[i] = uint8(r.IntN(len(colors))); k%3 == 0 && i > 0 && r.IntN(8) > 0 {
					p.Pix[i] = p.Pix[i-1]
				}
			}
			g.Image, g.Delay, g.Disposal = append(g.Image, p), append(g.Delay, r.IntN(256)), append(g.Disposal, byte(1+r.IntN(3)))
		}
		if len(g.Image) == 1 {
			g.LoopCount = -1 // Go writes how often it is played only if there are more
		}
		var b bytes.Buffer
		if err := gif.EncodeAll(&b, g); err != nil {
			t.Fatal(err)
		}
		films = append(films, g)
		data = append(binary.BigEndian.AppendUint32(data, uint32(b.Len())), b.Bytes()...)
	}
	file := filepath.Join(t.TempDir(), "in")
	if err := os.WriteFile(file, data, 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(program(t, gifs, "fn f(s: bytes) -> bytes:\n    ensure true\n", "f"), file).Output()
	if err != nil {
		t.Fatal(err)
	}
	for k, g := range films {
		want := seenOf(g)
		rounds := map[int]byte{-1: 1, 0: 0, 1: 2, 2: 3}[g.LoopCount]
		if head := []byte{'o', 'k', ' ', rounds, byte(len(want))}; !bytes.HasPrefix(out, head) {
			t.Fatalf("film %d begins with %q, not %q", k, out[:min(5, len(out))], head)
		}
		out = out[5:]
		for i, p := range want {
			if out[0] != byte(g.Delay[i]) || !bytes.Equal(out[1:1+len(p.Pix)], p.Pix) {
				t.Fatalf("picture %d of film %d is another one", i, k)
			}
			out = out[1+len(p.Pix):]
		}
		n := binary.BigEndian.Uint32(out)
		again, err := gif.DecodeAll(bytes.NewReader(out[4 : 4+n]))
		if err != nil {
			t.Fatalf("Go cannot read film %d: %v", k, err)
		}
		if again.LoopCount != g.LoopCount || len(again.Image) != len(want) {
			t.Fatalf("film %d: played %d times, %d pictures", k, again.LoopCount, len(again.Image))
		}
		for i, p := range seenOf(again) {
			if again.Delay[i] != g.Delay[i] || !bytes.Equal(p.Pix, want[i].Pix) {
				t.Fatalf("picture %d of film %d is written as another one", i, k)
			}
		}
		out = out[4+n:]
	}
}
